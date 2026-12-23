-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RefusalCarryingDispatch

/-!
# The declassification and audit calls on the register file

WS-ZA ZA5.13.  The two declassifications (`.declassify`, `.declassifySignal`)
and the audit pair (`.auditRead`, `.auditDrain`) are routed on the register file
as the entry's `audited` arm (`Architecture.RegisterDecode.routedAudited`),
behind the shared operand check (`dispatchOperandCheckedR`), equal to
`dispatchSyscallChecked` (`dispatchAuditedCheckedR_eq`).

Each call has an **admitted** form and a general one, as seL4 splits an
invocation into its decode and its perform.  The
admission is every check the specification makes, read from the state before
anything is written; when it holds, the call writes in place — a downgrade's
event over the audit ring's next slot (`DeclassificationEvent.overwrite`,
`AuditRing.recordEvent`), the snapshot words read off the actor as scalars
(`withTaintWordsAt`); an audit read's word computed by walking the ring's live
window, never building the trail (`AuditRing.toList`) or its visible view —
and is proven to be what the specification does.  Otherwise the call takes the
specification's arm (`auditedArmSpec`), whose refusals all precede its writes,
so every refusal carries the state the call was handed.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open Architecture.RegisterDecode (routedAudited)

/-! ## The specification's arm, read from the register file -/

/-- The decode record a routed declassification or audit call stands for, as
far as its arm reads it: the syscall, the operand address and the layout's
message registers read from the caller's file (`dispatchWithCapChecked_eq_auditedArmSpec`). -/
@[inline] def auditedDecoded (sid : SyscallId) (capAddr : SeLe4n.CPtr) (regs : SeLe4n.RegisterFile) :
    SyscallDecodeResult :=
  { capAddr, msgInfo := ⟨routedLength regs, 0, 0, 0⟩, syscallId := sid,
    msgRegs := SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs),
    inlineCount := SeLe4n.arm64DefaultLayout.msgRegs.size,
    canReply := Syscall.wordCanReply (readRegWord regs SeLe4n.arm64DefaultLayout.syscallNumReg),
    replyCPtr := SeLe4n.CPtr.ofWord (readRegWord regs SeLe4n.arm64DefaultLayout.replyReg)}

/-- The gate a routed declassification or audit call's arm reads: only its
required right (`dispatchWithCapChecked_eq_auditedArmSpec`). -/
@[inline] def auditedGate (tid : SeLe4n.ThreadId) (capAddr : SeLe4n.CPtr) (sid : SyscallId) : SyscallGate :=
  { callerId := tid, cspaceRootCap := none, capAddr,
    requiredRight := syscallRequiredRight sid }

/-- **The general form**: `dispatchWithCapChecked`'s arm for a routed
declassification or audit call, on the record and gate it reads
(`dispatchWithCapChecked_eq_auditedArmSpec`).  Built only on a call the
admitted form does not take.  It matches on the syscall and runs that call's
arm alone, and inlined at a caller naming the syscall the match folds, so each
call's compiled path carries no other syscall's arm; an identifier
`routedAudited` refuses never reaches the last branch. -/
noncomputable def auditedArmSpec (ctx : LabelingContext) (sid : SyscallId) (capAddr : SeLe4n.CPtr)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (xc : Nat) (cap : Capability) : Kernel Unit :=
  match sid with
  | .declassify =>
    match cap.target with
    | .auditTrail _ =>
        fun st =>
          match resolveDeclassifyTarget tid xc st with
          | .error e => .error e
          | .ok (_, targetId) =>
            declassifyObjectFromCore (liftLegacyContext ctx) ctx.declassificationPolicy
              executingCore targetId st
    | _ => fun _ => .error (.invalidCapability 0)
  | .declassifySignal =>
    match cap.target with
    | .auditTrail _ =>
      fun st =>
        match resolveDeclassifySignalTarget tid xc st with
        | .error e => .error e
        | .ok (ntfnCap, notifId) =>
          match notificationSignalDeclassifiedCrossCoreDispatch (liftLegacyContext ctx)
                  ctx.declassificationPolicy notifId ntfnCap.signalBadge executingCore st with
          | (st', .ok _) =>
              .ok ((), st')
          | (_, .error e) => .error e
    | _ => fun _ => .error (.invalidCapability 0)
  | .auditRead =>
    fun st =>
      match extractAuditAuthority cap with
      | .error e => .error e
      | .ok () =>
        if cap.admitsRight (auditedGate tid capAddr .auditRead).requiredRight then
          match Architecture.SyscallArgDecode.decodeAuditReadArgs
              (auditedDecoded .auditRead capAddr regs) with
          | .error e => .error e
          | .ok args =>
              match decodeAuditReadOp args.opcode args.index args.chunk with
              | none => .error .invalidSyscallArgument
              | some op =>
                  match auditReadFromCore (liftLegacyContext ctx)
                      (validatedAuditMonitorClearance ctx)
                      executingCore op st with
                  | .error e => .error e
                  | .ok (w, st') =>
                      .ok ((), Architecture.writeCallReturnWord st' tid w.toUInt64)
        else .error .illegalAuthority
  | .auditDrain =>
    fun st =>
      match extractAuditAuthority cap with
      | .error e => .error e
      | .ok () =>
        if cap.admitsRight (auditedGate tid capAddr .auditDrain).requiredRight then
          match Architecture.SyscallArgDecode.decodeAuditDrainArgs
              (auditedDecoded .auditDrain capAddr regs) with
          | .error e => .error e
          | .ok args =>
              match auditDrainVisiblePrefix (liftLegacyContext ctx)
                  (validatedAuditMonitorClearance ctx)
                  executingCore args.count st with
              | .error e => .error e
              | .ok (n, st') =>
                  .ok ((), Architecture.writeCallReturnWord st' tid n.toUInt64)
        else .error .illegalAuthority
  | _ => fun _ => .error .illegalState

/-- An audit call's arm reads no extra capability: its specification is the
same at every extra-capability count. -/
theorem auditedArmSpec_audit_xc (ctx : LabelingContext) (sid : SyscallId) (capAddr : SeLe4n.CPtr)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (xc : Nat) (cap : Capability) (hSid : sid = .auditRead ∨ sid = .auditDrain) :
    auditedArmSpec ctx sid capAddr regs tid executingCore xc cap =
      auditedArmSpec ctx sid capAddr regs tid executingCore 0 cap := by
  rcases hSid with rfl | rfl <;> rfl

/-- A routed declassification or audit call's arm reads its decode only through
the syscall, the message registers and its extra-capability count, and its gate
only through the right. -/
theorem dispatchWithCapChecked_eq_auditedArmSpec (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (h : routedAudited decoded.syscallId = true)
    (hRegs : Architecture.SyscallArgDecode.MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : decoded.msgInfo.length = routedLength regs)
    (hRight : gate.requiredRight = syscallRequiredRight decoded.syscallId) :
    dispatchWithCapChecked ctx decoded tid executingCore gate cap =
      auditedArmSpec ctx decoded.syscallId decoded.capAddr regs tid executingCore
        decoded.msgInfo.extraCaps cap := by
  rcases decoded with ⟨capAddr, msgInfo, sid, msgRegs, inlineCount, overflowCount⟩
  have hR : ∀ i, i < 4 → Architecture.SyscallArgDecode.requireMsgReg msgRegs i =
      Architecture.SyscallArgDecode.requireMsgReg
        (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) i := hRegs
  simp only at h hRight hLen
  unfold auditedArmSpec
  cases sid <;> simp only [routedAudited, Bool.false_eq_true] at h <;>
    simp (disch := decide) only [dispatchWithCapChecked, dispatchCapabilityOnly, auditedDecoded,
      auditedGate, hR, hLen, Architecture.SyscallArgDecode.requireMessageLength,
      hRight,
      Architecture.SyscallArgDecode.decodeAuditReadArgs,
      Architecture.SyscallArgDecode.decodeAuditDrainArgs] <;>
    rfl

/-! ## `.declassify` -/

/-- Whether a `.declassify` of `targetId` by the subject `actorTid` is admitted:
the checks `declassifyObjectFromCore` makes, in its order — the target is
present, the base lattice denies the flow (`legacyLattice_canFlow_embed`: the
embedded legacy relation is `securityFlowsTo`), the declassification policy
permits it, and the trail has room. -/
@[inline] def declassifyAdmitted (ctx : LabelingContext) (st : SystemState)
    (actorTid : SeLe4n.ThreadId) (targetId : SeLe4n.ObjId) : Bool :=
  (st.getObjectType? targetId).isSome &&
    !securityFlowsTo (ctx.threadLabelOf actorTid) (ctx.objectLabelOf targetId) &&
    ctx.declassifiesLabels (ctx.threadLabelOf actorTid) (ctx.objectLabelOf targetId) &&
    st.declassificationAudit.hasRoom

/-- **A downgrade's event written over the audit ring's next slot**
(`AuditRing.recordEvent`, `DeclassificationEvent.overwrite`), stamped `ts` and
carrying the actor's taint words handed in as scalars.  Out of line, so the
stamp and the words are read before the state is handed over
(`recordEventInPlace_eq`). -/
@[noinline] def recordEventInPlace (c : Concurrency.CoreId) (actorTid : SeLe4n.ThreadId)
    (actorDomain dstDomain : SecurityDomain) (targetId : SeLe4n.ObjId) (ts : UInt64) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) (ac : UInt64) (as : Bool)
    (st : SystemState) : SystemState :=
  { st with
    declassificationAudit := st.declassificationAudit.recordEvent actorDomain dstDomain targetId
      ts c actorTid actorDomain a0 a1 a2 a3 a4 a5 a6 a7 ac as }

/-- The next event's stamp, added up in words, is the specification's position. -/
theorem epochWord_add_length (r : AuditRing) :
    UInt64.ofNat (r.epoch + r.length) = r.epochWord + r.lengthWord := by
  rw [UInt64.ofNat_add, AuditRing.epoch, AuditRing.length, UInt64.ofNat_toNat, UInt64.ofNat_toNat]

/-- The in-place record is the ring's record of the event the state stamps. -/
theorem recordEventInPlace_eq (c : Concurrency.CoreId) (actorTid : SeLe4n.ThreadId)
    (actorDomain dstDomain : SecurityDomain) (targetId : SeLe4n.ObjId) (w : TaintWords)
    (st : SystemState) :
    recordEventInPlace c actorTid actorDomain dstDomain targetId
        (st.declassificationAudit.epochWord + st.declassificationAudit.lengthWord)
        w.tag0 w.tag1 w.tag2 w.tag3 w.tag4 w.tag5 w.tag6 w.tag7 w.count w.saturated st =
      { st with
        declassificationAudit := st.declassificationAudit.append
          (declassifyStoreEventWithTags c { subject := actorTid, domain := actorDomain }
            actorDomain dstDomain targetId w st) } := by
  unfold recordEventInPlace
  rw [AuditRing.recordEvent_eq, ← epochWord_add_length st.declassificationAudit]
  rfl

/-- **An admitted downgrade's writes**: its event over the ring's next slot
(`recordEventInPlace`), then its taint step (`declassifyTaintStep`), over the
stamp, the words and the bypass bit read before the state is handed over
(`declassifyPerform_eq`). -/
@[noinline] def declassifyPerform (c : Concurrency.CoreId) (actorTid : SeLe4n.ThreadId)
    (actorDomain dstDomain : SecurityDomain) (targetId : SeLe4n.ObjId) (nrB : Bool)
    (epoch : UInt64) (len : UInt64) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) (ac : UInt64) (as : Bool) (st : SystemState) : SystemState :=
  declassifyTaintStep nrB targetId epoch len
    (recordEventInPlace c actorTid actorDomain dstDomain targetId (epoch + len) a0 a1 a2 a3 a4 a5 a6 a7 ac as st)

/-- The admitted downgrade's writes are the specification's record of the event
the pre-state stamps, then the taint step. -/
theorem declassifyPerform_eq (c : Concurrency.CoreId) (actorTid : SeLe4n.ThreadId)
    (actorDomain dstDomain : SecurityDomain) (targetId : SeLe4n.ObjId) (nrB : Bool)
    (st : SystemState) :
    declassifyPerform c actorTid actorDomain dstDomain targetId nrB
        st.declassificationAudit.epochWord st.declassificationAudit.lengthWord
        (st.taintWordsAt actorTid.toObjId).tag0 (st.taintWordsAt actorTid.toObjId).tag1
        (st.taintWordsAt actorTid.toObjId).tag2 (st.taintWordsAt actorTid.toObjId).tag3
        (st.taintWordsAt actorTid.toObjId).tag4 (st.taintWordsAt actorTid.toObjId).tag5
        (st.taintWordsAt actorTid.toObjId).tag6 (st.taintWordsAt actorTid.toObjId).tag7
        (st.taintWordsAt actorTid.toObjId).count (st.taintWordsAt actorTid.toObjId).saturated
        st =
      declassifyTaintStep nrB targetId st.declassificationAudit.epochWord
        st.declassificationAudit.lengthWord
        { st with
          declassificationAudit := st.declassificationAudit.append
            (declassifyStoreEvent c { subject := actorTid, domain := actorDomain } actorDomain
              dstDomain targetId st) } := by
  unfold declassifyPerform
  rw [recordEventInPlace_eq]

/-- **WS-SX SX6.7: `.declassify`'s arm on the capability it releases into**,
extra capability 0's: the downgrade into the object that capability names
(`auditedArmSpec_declassify_trail`). -/
@[inline] def declassifyTargetSpec (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (cap : Capability) : Kernel Unit :=
  match cap.target with
  | .object targetId =>
      fun st =>
        declassifyObjectFromCore (liftLegacyContext ctx) ctx.declassificationPolicy
          executingCore targetId st
  | _ => fun _ => .error (.invalidCapability 0)

/-- A `.declassify` invoked on the audit-trail capability is its object's
resolution, then the arm on the capability it resolved to. -/
theorem auditedArmSpec_declassify_trail (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (xc : Nat) (cap : Capability) (st : SystemState) (code : UInt64)
    (hT : cap.target = .auditTrail code) :
    auditedArmSpec ctx .declassify capAddr regs tid executingCore xc cap st =
      match resolveDeclassifyTarget tid xc st with
      | .error e => .error e
      | .ok (tcap, _) => declassifyTargetSpec ctx executingCore tcap st := by
  simp only [auditedArmSpec, hT]
  cases hR : resolveDeclassifyTarget tid xc st with
  | error e => rfl
  | ok r =>
    obtain ⟨tcap, oid⟩ := r
    obtain ⟨_, _, _, hTg, _⟩ := resolveDeclassifyTarget_ok tid xc st tcap oid hR
    simp only [declassifyTargetSpec, hTg]

/-- An admitted `.declassify` is the specification's record of its event. -/
theorem auditedArmSpec_declassify_admitted (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState) (targetId : SeLe4n.ObjId) (actorTid : SeLe4n.ThreadId)
    (hT : cap.target = .object targetId)
    (hCur : st.scheduler.currentOnCore executingCore = some actorTid)
    (hA : declassifyAdmitted ctx st actorTid targetId = true) :
    declassifyTargetSpec ctx executingCore cap st =
      .ok ((), { st with
        declassificationAudit := st.declassificationAudit.append
          (declassifyStoreEvent executingCore
            { subject := actorTid, domain := embedLegacyLabel (ctx.threadLabelOf actorTid) }
            (embedLegacyLabel (ctx.threadLabelOf actorTid))
            (embedLegacyLabel (ctx.objectLabelOf targetId)) targetId st) }) := by
  simp only [declassifyAdmitted, AuditRing.hasRoom_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨hPresent, hFlow⟩, hDecl⟩, hRoom⟩ := hA
  obtain ⟨ty, hTy⟩ := Option.isSome_iff_exists.mp hPresent
  simp only [declassifyTargetSpec, hT,
    declassifyObjectFromCore, hCur, hTy, authorizeDeclassificationOnCore,
    declassificationDecision, liftLegacyContext, legacyLattice_canFlow_embed,
      LabelingContext.declassificationPolicy_embed, hFlow, hDecl,
    Bool.false_eq_true, ↓reduceIte, recordDeclassificationChecked, hRoom,
    declassificationActorOf]

/-- **Why a `.declassify` that `declassifyAdmitted` refuses is refused**, in
`declassifyObjectFromCore`'s order: the target absent (`.objectNotFound`), the
base lattice already permitting the flow (`.flowDenied`), the declassification
policy denying it (`.declassificationDenied`), and otherwise the trail full
(`.auditLogCapacityExceeded`).  A scalar, read before anything is written
(`auditedArmSpec_declassify_refused`). -/
@[inline] def declassifyRefusal (ctx : LabelingContext) (st : SystemState)
    (actorTid : SeLe4n.ThreadId) (targetId : SeLe4n.ObjId) : KernelError :=
  if (st.getObjectType? targetId).isNone then .objectNotFound
  else if securityFlowsTo (ctx.threadLabelOf actorTid) (ctx.objectLabelOf targetId) then
    .flowDenied
  else if !ctx.declassifiesLabels (ctx.threadLabelOf actorTid) (ctx.objectLabelOf targetId) then .declassificationDenied
  else .auditLogCapacityExceeded

/-- A `.declassify` the admission refuses is the specification's refusal, with
the error `declassifyRefusal` reads. -/
theorem auditedArmSpec_declassify_refused (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState) (targetId : SeLe4n.ObjId) (actorTid : SeLe4n.ThreadId)
    (hT : cap.target = .object targetId)
    (hCur : st.scheduler.currentOnCore executingCore = some actorTid)
    (hA : declassifyAdmitted ctx st actorTid targetId = false) :
    declassifyTargetSpec ctx executingCore cap st =
      .error (declassifyRefusal ctx st actorTid targetId) := by
  unfold declassifyAdmitted at hA
  unfold declassifyRefusal
  cases hTy : st.getObjectType? targetId with
  | none =>
    simp only [declassifyTargetSpec, hT,
      declassifyObjectFromCore, hCur, hTy, Option.isNone_none, ↓reduceIte]
  | some ty =>
    simp only [hTy, Option.isSome_some, Bool.true_and] at hA
    by_cases hFlow : securityFlowsTo (ctx.threadLabelOf actorTid) (ctx.objectLabelOf targetId) = true
    · simp only [declassifyTargetSpec, hT,
        declassifyObjectFromCore, hCur, hTy, authorizeDeclassificationOnCore,
        declassificationDecision, liftLegacyContext, legacyLattice_canFlow_embed,
      hFlow,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hFlow
      by_cases hDecl : ctx.declassifiesLabels (ctx.threadLabelOf actorTid)
          (ctx.objectLabelOf targetId) = true
      · have hRoom : ¬ st.declassificationAudit.length < maxDeclassificationAuditEntries := by
          intro h; simp [hFlow, hDecl, h, AuditRing.hasRoom_eq] at hA
        simp only [declassifyTargetSpec,
          hT, declassifyObjectFromCore, hCur, hTy, authorizeDeclassificationOnCore,
          declassificationDecision, liftLegacyContext, legacyLattice_canFlow_embed,
      LabelingContext.declassificationPolicy_embed, hFlow, hDecl,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte, recordDeclassificationChecked, hRoom,
          Bool.not_true]
      · simp only [Bool.not_eq_true] at hDecl
        simp only [declassifyTargetSpec,
          hT, declassifyObjectFromCore, hCur, hTy, authorizeDeclassificationOnCore,
          declassificationDecision, liftLegacyContext, legacyLattice_canFlow_embed,
      LabelingContext.declassificationPolicy_embed, hFlow, hDecl,
          Option.isNone_some, Bool.false_eq_true, ↓reduceIte, 
          Bool.not_false]

/-- `.declassify`'s general form on the capability it releases into: the
specification's arm, then its fused taint step over the pre-state's bypass bit
and trail position (`declassifyTaintStep_eq`), every refusal carrying the state
it was handed. -/
noncomputable def declassifyGeneralR (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match declassifyTargetSpec ctx executingCore cap st with
    | .error e => .error (e, st)
    | .ok ((), post) =>
        .ok ((), declassifyTaintStep (declassifyBypassB st (some cap)) (capObjectId cap)
          st.declassificationAudit.epochWord st.declassificationAudit.lengthWord post)

/-- **`.declassify` on the capability it releases into**: the admitted form —
the event written over the ring's next slot in place — or its refusal, read
before any write (`declassifyRefusal`), or the general one
(`declassifyTargetArmR_eq`). -/
@[inline] def declassifyTargetArmR (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match cap.target, st.scheduler.currentOnCore executingCore with
    | .object targetId, some actorTid =>
      if declassifyAdmitted ctx st actorTid targetId then
        withTaintWordsAt st actorTid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
          .ok ((), declassifyPerform executingCore actorTid
            (embedLegacyLabel (ctx.threadLabelOf actorTid))
            (embedLegacyLabel (ctx.objectLabelOf targetId)) targetId
            (!declassifyTargetHoldsContent st targetId) st.declassificationAudit.epochWord
            st.declassificationAudit.lengthWord a0 a1 a2 a3 a4 a5 a6 a7 ac as st)
      else .error (declassifyRefusal ctx st actorTid targetId, st)
    | .object _, none => .error (.illegalState, st)
    | _, _ => .error (.invalidCapability 0, st)

theorem declassifyTargetArmR_eq (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState) :
    declassifyTargetArmR ctx executingCore cap st = declassifyGeneralR ctx executingCore cap st := by
  unfold declassifyTargetArmR
  split
  · next targetId actorTid hT hCur =>
    split
    · next hA =>
      unfold declassifyGeneralR
      rw [auditedArmSpec_declassify_admitted ctx executingCore cap st targetId actorTid hT hCur hA,
        withTaintWordsAt_eq, declassifyPerform_eq]
      simp only [declassifyBypassB, capObjectId, hT]
    · next hA =>
      unfold declassifyGeneralR
      rw [auditedArmSpec_declassify_refused ctx executingCore cap st targetId actorTid hT hCur
        (by simpa using hA)]
  · next hTgt hCur =>
    unfold declassifyGeneralR declassifyTargetSpec
    simp only [hTgt, declassifyObjectFromCore, hCur]
  · next hNo1 hNo2 =>
    unfold declassifyGeneralR declassifyTargetSpec
    cases hTgt : cap.target with
    | object targetId =>
      cases hCur : st.scheduler.currentOnCore executingCore with
      | none => exact absurd hCur (hNo2 targetId hTgt)
      | some a => exact absurd hCur (hNo1 targetId a hTgt)
    | _ => rfl

/-- A capability the declassifications' type gate admits is the audit trail's. -/
theorem auditTrail_of_declassifyAccepted {sid : SyscallId} {st : SystemState} {cap : Capability}
    (hSid : sid = .declassify ∨ sid = .declassifySignal)
    (h : syscallTargetAccepted sid st cap = true) : ∃ code, cap.target = .auditTrail code := by
  cases hT : cap.target with
  | auditTrail code => exact ⟨code, rfl⟩
  | _ =>
    rcases hSid with rfl | rfl <;>
      simp [syscallTargetAccepted, syscallObjectKind?, hT] at h

/-- **`.declassify` behind its operand check**: the idle-object check, the
audit-trail type and the trail's right of the classic lookup, then the object
it releases into, extra capability 0, resolved allocation-free
(`resolveDeclassifyTargetK`), then the arm on it (`declassifyTargetArmR`;
`declassifyOperandArmR_eq`). -/
@[inline] def declassifyOperandArmR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
      if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
      else if !syscallTargetAccepted .declassify st cap then .error (.invalidCapability 0, st)
      else if cap.admitsRight (syscallRequiredRight .declassify) then
        resolveDeclassifyTargetK tid xc st (fun e => .error (e, st))
          (fun tcap _ => declassifyTargetArmR ctx executingCore tcap st)
      else .error (syscallMissingRightError .declassify, st)

/-- A declassification's plan operand, once its invoked capability resolves,
is extra capability 0's capability. -/
theorem declassifyPlanOperand?_of_resolved (st : SystemState) (tid : SeLe4n.ThreadId)
    (capAddr : SeLe4n.CPtr) (xc : Nat) (tcb : TCB) (ref : CSpaceAddr)
    (hTcb : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRef : lookupSlot tcb capAddr st = .ok ref) :
    declassifyPlanOperand? st tid capAddr xc =
      match SystemState.lookupSlotCap st ref with
      | none => none
      | some _ =>
        match callerExtraCapAddr? st tid xc 0 with
        | some addr => syscallOperandCap? st tid addr
        | none => none := by
  unfold declassifyPlanOperand?
  rw [syscallOperandCap?_of_resolved st tid capAddr tcb ref hTcb hRef]
  cases SystemState.lookupSlotCap st ref <;> rfl

/-- `.declassify` behind its operand check is the specification's arm and taint
step, on every capability the operand resolves to. -/
theorem declassifyOperandArmR_eq (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.syscallId = .declassify)
    (hRegs : Architecture.SyscallArgDecode.MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : decoded.msgInfo.length = routedLength regs)
    (st : SystemState) (tcb : TCB) (ref : CSpaceAddr)
    (hTcb : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRef : lookupSlot tcb decoded.capAddr st = .ok ref) :
    declassifyOperandArmR ctx tid executingCore decoded.msgInfo.extraCaps
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
        (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
        st.declassificationAudit.length st.declassificationTaint) st := by
  rw [show st.declassificationAuditEpoch = st.declassificationAudit.epochWord.toNat from rfl,
    show st.declassificationAudit.length = st.declassificationAudit.lengthWord.toNat from rfl]
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hSid]; decide), RefusalCarrying.ofKernel, hSid,
    syscallInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef,
    declassifyTaintStep_eq st tid decoded hSid,
    declassifyPlanOperand?_of_resolved st tid decoded.capAddr decoded.msgInfo.extraCaps tcb ref hTcb hRef]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [declassifyOperandArmR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    by_cases hType : syscallTargetAccepted .declassify st cap = false
    · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    replace hType : syscallTargetAccepted .declassify st cap = true := by simpa using hType
    by_cases hRight : cap.admitsRight (syscallRequiredRight .declassify) = true
    · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]
      have hSpec := dispatchWithCapChecked_eq_auditedArmSpec ctx decoded regs tid executingCore
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } cap
        (by rw [hSid]; rfl) hRegs hLen rfl
      rw [hSid] at hSpec
      rw [hSpec]
      obtain ⟨code, hTc⟩ := auditTrail_of_declassifyAccepted (.inl rfl) hType
      rw [auditedArmSpec_declassify_trail ctx decoded.capAddr regs tid executingCore _ cap st code hTc,
        resolveDeclassifyTargetK_eq]
      cases hR : resolveDeclassifyTarget tid decoded.msgInfo.extraCaps st with
      | error e => rfl
      | ok r =>
        obtain ⟨tcap, oid⟩ := r
        obtain ⟨addr, hA, hO, -, -⟩ := resolveDeclassifyTarget_ok tid _ st tcap oid hR
        simp only [hA, hO]
        rw [declassifyTargetArmR_eq]
        unfold declassifyGeneralR
        rcases declassifyTargetSpec ctx executingCore tcap st with _ | ⟨⟨⟩, post⟩ <;> rfl
    · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-! ## Walking the ring's live window -/

/-- `auditEntryVisibleTo` at the embedded legacy context (`liftLegacyContext`),
read without building it (`auditEntryVisibleLegacy_eq`). -/
@[inline] def auditEntryVisibleLegacy (ctx : LabelingContext) (reader : SecurityDomain)
    (e : DeclassificationEvent) : Bool :=
  DomainFlowPolicy.legacyLattice.canFlow e.srcDomain reader &&
    DomainFlowPolicy.legacyLattice.canFlow e.dstDomain reader &&
    DomainFlowPolicy.legacyLattice.canFlow e.actor.domain reader &&
    DomainFlowPolicy.legacyLattice.canFlow (embedLegacyLabel (ctx.objectLabelOf e.targetObject))
      reader

theorem auditEntryVisibleLegacy_eq (ctx : LabelingContext) (reader : SecurityDomain) :
    auditEntryVisibleLegacy ctx reader = auditEntryVisibleTo (liftLegacyContext ctx) reader := rfl

@[simp] theorem liftLegacyContext_policy (ctx : LabelingContext) :
    (liftLegacyContext ctx).policy = .legacyLattice := rfl

@[simp] theorem liftLegacyContext_threadDomainOf (ctx : LabelingContext) (t : SeLe4n.ThreadId) :
    (liftLegacyContext ctx).threadDomainOf t = embedLegacyLabel (ctx.threadLabelOf t) := rfl

@[simp] theorem liftLegacyContext_objectDomainOf (ctx : LabelingContext) (o : SeLe4n.ObjId) :
    (liftLegacyContext ctx).objectDomainOf o = embedLegacyLabel (ctx.objectLabelOf o) := rfl

/-- The trail is the ring's window from position `0`. -/
theorem AuditRing.toList_eq_window (r : AuditRing) : r.toList = r.window 0 r.length := by
  simp [AuditRing.toList, AuditRing.window]

/-- Whether every entry of the `n` from position `i` is visible to `reader`,
walked in place (`auditWindowAllVisible_eq`). -/
def auditWindowAllVisible (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing)
    (i n : UInt64) : Bool :=
  if h : n = 0 then true
  else auditEntryVisibleLegacy ctx reader (r.entryAt i) &&
    auditWindowAllVisible ctx reader r (i + 1) (n - 1)
  termination_by n.toNat
  decreasing_by
    have := wordCount_pred h
    omega

theorem auditWindowAllVisible_eq (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (i n : UInt64) (hB : i.toNat + n.toNat < 2 ^ 64) :
      auditWindowAllVisible ctx reader r i n =
        (r.window i.toNat n.toNat).all (auditEntryVisibleLegacy ctx reader) := by
  unfold auditWindowAllVisible
  by_cases h : n = 0
  · rw [dif_pos h, AuditRing.window_words_zero r h]
    rfl
  · rw [dif_neg h, AuditRing.window_words r h hB, List.all_cons,
      auditWindowAllVisible_eq ctx reader r (i + 1) (n - 1) (wordWindow_rest h hB)]
  termination_by n.toNat
  decreasing_by
    have := wordCount_pred h
    omega

/-- Whether every entry of the trail is visible is the walk from position `0`. -/
theorem auditWindowAllVisible_trail (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) :
    auditWindowAllVisible ctx reader r 0 r.lengthWord =
      r.toList.all (auditEntryVisibleLegacy ctx reader) := by
  rw [auditWindowAllVisible_eq _ _ _ _ _ (by simpa using r.lengthWord.toNat_lt),
    AuditRing.toList_eq_window]
  rfl

/-- How many of the `n` entries from position `i` are visible to `reader`, added
to `acc`, walked in place (`auditWindowVisibleCount_eq`). -/
noncomputable def auditWindowVisibleCount (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing) :
    Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | i, n + 1, acc => auditWindowVisibleCount ctx reader r (i + 1) n
      (if auditEntryVisibleLegacy ctx reader (r.entry i) then acc + 1 else acc)

theorem auditWindowVisibleCount_eq (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) : ∀ (n i acc : Nat),
      auditWindowVisibleCount ctx reader r i n acc =
        acc + ((r.window i n).filter (auditEntryVisibleLegacy ctx reader)).length
  | 0, _, acc => by simp [auditWindowVisibleCount]
  | n + 1, i, acc => by
      rw [AuditRing.window_succ, List.filter_cons]
      unfold auditWindowVisibleCount
      rw [auditWindowVisibleCount_eq ctx reader r n (i + 1)]
      split <;> simp only [List.length_cons] <;> omega

/-- Where the `k`th entry visible to `reader` among the `n` from position `i`
stands, as a code: `0` when there is none, `j + 1` when it is the entry at
position `j` (`auditWindowFindVisible_eq`). -/
noncomputable def auditWindowFindVisible (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing) :
    Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | i, n + 1, k =>
    if auditEntryVisibleLegacy ctx reader (r.entry i) then
      (if k = 0 then i + 1 else auditWindowFindVisible ctx reader r (i + 1) n (k - 1))
    else auditWindowFindVisible ctx reader r (i + 1) n k

theorem auditWindowFindVisible_eq (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) : ∀ (n i k : Nat),
      ((r.window i n).filter (auditEntryVisibleLegacy ctx reader))[k]? =
        match auditWindowFindVisible ctx reader r i n k with
        | 0 => none
        | j + 1 => some (r.entry j)
  | 0, _, _ => by simp [auditWindowFindVisible]
  | n + 1, i, k => by
      rw [AuditRing.window_succ, List.filter_cons]
      unfold auditWindowFindVisible
      split
      · next hV =>
        cases k with
        | zero => simp
        | succ k =>
          simp only [List.getElem?_cons_succ, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel]
          exact auditWindowFindVisible_eq ctx reader r n (i + 1) k
      · exact auditWindowFindVisible_eq ctx reader r n (i + 1) k

/-! ## `.auditDrain` -/

/-- Message register `i`'s word, read from the caller's file through the
hardware layout. -/
@[inline] def auditedArgWord (regs : SeLe4n.RegisterFile) (i : Nat) : UInt64 :=
  if h : i < SeLe4n.arm64DefaultLayout.msgRegs.size then
    readRegWord regs SeLe4n.arm64DefaultLayout.msgRegs[i]
  else 0

theorem auditedDecoded_msgReg (regs : SeLe4n.RegisterFile) (i : Nat) (hi : i < 4) :
    Architecture.SyscallArgDecode.requireMsgReg
        (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) i =
      .ok ⟨auditedArgWord regs i⟩ := by
  have hs : SeLe4n.arm64DefaultLayout.msgRegs.size = 4 := by decide
  simp only [Architecture.SyscallArgDecode.requireMsgReg_map_readReg,
    Architecture.SyscallArgDecode.msgRegOfFile, auditedArgWord, hs, hi, ↓reduceDIte, Except.map]

/-- `validatedAuditMonitorClearance` at a configured clearance, read without
building its `some`: whether the clearance dominates every legacy subject
label (`validatedAuditMonitorClearance_eq_some`). -/
@[inline] def auditClearanceDominates (m : SecurityDomain) : Bool :=
  DomainFlowPolicy.legacyLattice.canFlow ⟨0⟩ m && DomainFlowPolicy.legacyLattice.canFlow ⟨1⟩ m &&
    DomainFlowPolicy.legacyLattice.canFlow ⟨2⟩ m && DomainFlowPolicy.legacyLattice.canFlow ⟨3⟩ m

theorem validatedAuditMonitorClearance_eq_some (ctx : LabelingContext) (m : SecurityDomain)
    (hM : ctx.auditMonitorClearance = some m) (hD : auditClearanceDominates m = true) :
    validatedAuditMonitorClearance ctx = some m := by
  simp only [auditClearanceDominates, Bool.and_eq_true] at hD
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hD
  simp only [validatedAuditMonitorClearance, hM, legacySubjectLabels, List.all_cons, List.all_nil,
    embedLegacyLabel, h0, h1, h2, h3, Bool.and_true, ↓reduceIte]

/-- Whether an audit call through `cap` is refused `.truncatedMessage`: the
target is the trail and the capability carries the call's right, the checks
its arm makes first, and the frame's message is shorter than the call's
arguments (`truncationMinimum`), read off the message-info word
(`routedLength`). -/
@[inline] def auditTruncated (sid : SyscallId) (regs : SeLe4n.RegisterFile) (cap : Capability) :
    Bool :=
  match cap.target with
  | .auditTrail _ =>
    cap.admitsRight (syscallRequiredRight sid) &&
      decide (routedLength regs < Architecture.SyscallArgDecode.truncationMinimum sid)
  | _ => false

/-- A call `auditTruncated` does not refuse, on the trail with its right, is
long enough. -/
theorem auditTruncated_false_le {sid : SyscallId} {regs : SeLe4n.RegisterFile} {cap : Capability}
    {code : UInt64} (hTr : auditTruncated sid regs cap = false) (hT : cap.target = .auditTrail code)
    (hRight : cap.admitsRight (syscallRequiredRight sid) = true) :
    Architecture.SyscallArgDecode.truncationMinimum sid ≤ routedLength regs := by
  unfold auditTruncated at hTr
  rw [hT] at hTr
  simp only [hRight, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt] at hTr
  exact hTr

/-- **A truncated audit call is the specification's refusal**: its target and
right checked, its decode refuses `.truncatedMessage` before any argument. -/
theorem auditedArmSpec_audit_truncated (ctx : LabelingContext) (sid : SyscallId)
    (capAddr : SeLe4n.CPtr) (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) (st : SystemState)
    (hSid : sid = .auditRead ∨ sid = .auditDrain) (hTr : auditTruncated sid regs cap = true) :
    auditedArmSpec ctx sid capAddr regs tid executingCore 0 cap st = .error .truncatedMessage := by
  unfold auditTruncated at hTr
  split at hTr
  · next code hT =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hTr
    obtain ⟨hRight, hLt⟩ := hTr
    rcases hSid with rfl | rfl <;>
      simp only [auditedArmSpec, auditedDecoded,
        hT, extractAuditAuthority, auditedGate, hRight, ↓reduceIte,
        Architecture.SyscallArgDecode.decodeAuditReadArgs,
        Architecture.SyscallArgDecode.decodeAuditDrainArgs,
        Architecture.SyscallArgDecode.requireMessageLength, hLt, bind, Except.bind]
  · cases hTr

/-- Whether an `.auditDrain` through `cap` is admitted: the target is the trail,
the capability carries the drain's right, the configured clearance validates,
the core runs a subject the clearance dominates, and that subject sees every
entry of the trail (`auditDrainViewComplete`, walked in place). -/
@[inline] def auditDrainAdmitted (ctx : LabelingContext) (st : SystemState)
    (executingCore : Concurrency.CoreId) (cap : Capability) : Bool :=
  match cap.target, ctx.auditMonitorClearance, st.scheduler.currentOnCore executingCore with
  | .auditTrail _, some m, some reader =>
      cap.admitsRight (syscallRequiredRight .auditDrain) && auditClearanceDominates m &&
        DomainFlowPolicy.legacyLattice.canFlow m (embedLegacyLabel (ctx.threadLabelOf reader)) &&
        auditWindowAllVisible ctx (embedLegacyLabel (ctx.threadLabelOf reader))
          st.declassificationAudit 0 st.declassificationAudit.lengthWord
  | _, _, _ => false

/-- How many entries a drain asked for `w` removes: `w`, or the whole trail
when it holds fewer (`auditDrainRemoved_toNat`). -/
@[inline] def auditDrainRemoved (w : UInt64) (r : AuditRing) : UInt64 :=
  if w ≤ r.lengthWord then w else r.lengthWord

theorem auditDrainRemoved_toNat (w : UInt64) (r : AuditRing) :
    (auditDrainRemoved w r).toNat = min w.toNat r.length := by
  unfold auditDrainRemoved AuditRing.length
  by_cases h : w ≤ r.lengthWord
  · rw [if_pos h, Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · rw [if_neg h, Nat.min_eq_right (by have := mt UInt64.le_iff_toNat_le.mpr h; omega)]

theorem auditDrainRemoved_le (w : UInt64) (r : AuditRing) :
    (auditDrainRemoved w r).toNat ≤ r.length := by
  rw [auditDrainRemoved_toNat]
  exact Nat.min_le_right _ _

/-- **An admitted drain's writes**: the trail's first `removed` entries drained
(`AuditRing.dropFrontW`) and the new length staged into the caller's return
registers when it trapped with `Call`, nothing otherwise
(`Architecture.writeCallReturnWord`). -/
@[noinline] def auditDrainPerform (tid : SeLe4n.ThreadId) (removed : UInt64) (st : SystemState) :
    SystemState :=
  let w := st.declassificationAudit.lengthWord - removed
  ({ st with declassificationAudit := st.declassificationAudit.dropFrontW removed }).updateTcb tid
    (TCB.withCallReturnWord · w)

/-- The drain's writes are the specification's: the trail without its first
entries, and the length left. -/
theorem auditDrainPerform_eq (tid : SeLe4n.ThreadId) (w : UInt64) (st : SystemState) :
    auditDrainPerform tid (auditDrainRemoved w st.declassificationAudit) st =
      ({ st with
          declassificationAudit := st.declassificationAudit.dropFront
            (min w.toNat st.declassificationAudit.length) }).updateTcb tid
        (TCB.withCallReturnWord · (st.declassificationAudit.length -
          min w.toNat st.declassificationAudit.length).toUInt64) := by
  have hLe := auditDrainRemoved_le w st.declassificationAudit
  have hW : st.declassificationAudit.lengthWord - auditDrainRemoved w st.declassificationAudit =
      (st.declassificationAudit.length -
        min w.toNat st.declassificationAudit.length).toUInt64 := by
    rw [← auditDrainRemoved_toNat, AuditRing.length,
      ← UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLe)]
    exact (UInt64.ofNat_toNat).symm
  unfold auditDrainPerform
  rw [AuditRing.dropFrontW_eq _ _ hLe, hW, auditDrainRemoved_toNat]

/-- A configured clearance validates exactly when it dominates every subject
label (`auditClearanceDominates`). -/
theorem validatedAuditMonitorClearance_eq (ctx : LabelingContext) (m : SecurityDomain)
    (hM : ctx.auditMonitorClearance = some m) :
    validatedAuditMonitorClearance ctx = if auditClearanceDominates m then some m else none := by
  by_cases hD : auditClearanceDominates m = true
  · rw [validatedAuditMonitorClearance_eq_some ctx m hM hD, if_pos hD]
  · rw [if_neg hD]
    simp only [auditClearanceDominates, Bool.and_eq_true, not_and] at hD
    simp only [validatedAuditMonitorClearance, hM, legacySubjectLabels, List.all_cons, List.all_nil,
      embedLegacyLabel, Bool.and_true, Bool.and_eq_true]
    split
    · next hAll =>
      exact absurd hAll.2.2.2 (hD ⟨⟨hAll.1, hAll.2.1⟩, hAll.2.2.1⟩)
    · rfl

/-- An admitted drain is the specification's: its writes when the epoch's word has
room for it, else `resourceExhausted`. -/
theorem auditedArmSpec_auditDrain_admitted (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState)
    (hTr : auditTruncated .auditDrain regs cap = false)
    (hA : auditDrainAdmitted ctx st executingCore cap = true) :
    auditedArmSpec ctx .auditDrain capAddr regs tid executingCore 0 cap st =
      if st.declassificationAudit.drainAdmittedW
          (auditDrainRemoved (auditedArgWord regs 0) st.declassificationAudit) then
        .ok ((), auditDrainPerform tid
          (auditDrainRemoved (auditedArgWord regs 0) st.declassificationAudit) st)
      else .error .resourceExhausted := by
  rw [AuditRing.drainAdmittedW_eq _ _ (auditDrainRemoved_le _ _), auditDrainRemoved_toNat,
    auditDrainPerform_eq]
  unfold auditDrainAdmitted at hA
  split at hA
  · next m reader hT hM hCur =>
    simp only [Bool.and_eq_true] at hA
    obtain ⟨⟨⟨hRight, hDom⟩, hMon⟩, hAll⟩ := hA
    have hL := Nat.not_lt.mpr (auditTruncated_false_le hTr hT hRight)
    have hV := validatedAuditMonitorClearance_eq_some ctx m hM hDom
    rw [auditWindowAllVisible_trail, List.all_eq_true] at hAll
    have hComplete : auditLogVisibleTo (liftLegacyContext ctx)
        (embedLegacyLabel (ctx.threadLabelOf reader)) st.declassificationAuditLog =
          st.declassificationAuditLog := by
      unfold auditLogVisibleTo
      rw [List.filter_eq_self]
      intro a ha
      rw [← auditEntryVisibleLegacy_eq]
      exact hAll a ha
    simp only [auditedArmSpec, auditedDecoded, hT,
      extractAuditAuthority, auditedGate, hRight, ↓reduceIte,
      Architecture.SyscallArgDecode.decodeAuditDrainArgs,
      Architecture.SyscallArgDecode.requireMessageLength, hL,
      auditedDecoded_msgReg regs 0 (by decide), bind, Except.bind, pure,
      Except.pure, hV, auditDrainVisiblePrefix, auditMonitorGate, auditReaderDomain, hCur,
      Option.map_some, auditMonitorAuthorized, auditDrainViewComplete, liftLegacyContext_policy,
      liftLegacyContext_threadDomainOf, hComplete, hMon, decide_true, Bool.and_true]
    change _ = if st.declassificationAudit.drainAdmitted
        (min (SeLe4n.RegValue.val ⟨auditedArgWord regs 0⟩) st.declassificationAudit.length) then
          _ else _
    by_cases hR : st.declassificationAudit.drainAdmitted
        (min (SeLe4n.RegValue.val ⟨auditedArgWord regs 0⟩) st.declassificationAudit.length) = true
    · simp only [hR, ↓reduceIte]
      rw [Architecture.writeCallReturnWord]
      rfl
    · simp only [hR, Bool.false_eq_true, ↓reduceIte]
  · cases hA

/-- **A drain the trail does not admit is refused `illegalAuthority`**, the
specification's answer whichever check fails: the drain's right, the
clearance, its domination, the running subject, the flow, or a trail entry the
subject does not see (`auditDrainVisiblePrefix`). -/
theorem auditedArmSpec_auditDrain_refused (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState) (code : UInt64) (hT : cap.target = .auditTrail code)
    (hTr : auditTruncated .auditDrain regs cap = false)
    (hA : auditDrainAdmitted ctx st executingCore cap = false) :
    auditedArmSpec ctx .auditDrain capAddr regs tid executingCore 0 cap st =
      .error .illegalAuthority := by
  by_cases hRight : cap.admitsRight (syscallRequiredRight .auditDrain) = true
  · have hL := Nat.not_lt.mpr (auditTruncated_false_le hTr hT hRight)
    have hNot : (auditMonitorGate (liftLegacyContext ctx) (validatedAuditMonitorClearance ctx) st
        executingCore && auditDrainViewComplete (liftLegacyContext ctx) st executingCore) = false := by
      unfold auditDrainAdmitted at hA
      rw [hT] at hA
      cases hM : ctx.auditMonitorClearance with
      | none =>
        simp only [validatedAuditMonitorClearance, hM, auditMonitorGate]
        split <;> simp [auditMonitorAuthorized]
      | some m =>
        rw [validatedAuditMonitorClearance_eq ctx m hM]
        cases hCur : st.scheduler.currentOnCore executingCore with
        | none => simp [auditMonitorGate, auditReaderDomain, hCur]
        | some reader =>
          rw [hM, hCur] at hA
          simp only [hRight, Bool.true_and, Bool.and_eq_false_iff] at hA
          by_cases hDom : auditClearanceDominates m = true
          · simp only [hDom, ↓reduceIte, auditMonitorGate, auditReaderDomain, hCur, Option.map_some,
              auditMonitorAuthorized, liftLegacyContext_policy, liftLegacyContext_threadDomainOf,
              auditDrainViewComplete, Bool.and_eq_false_iff]
            rcases hA with (hD | hF) | hV
            · simp [hDom] at hD
            · exact .inl hF
            · right
              rw [auditWindowAllVisible_trail] at hV
              simp only [decide_eq_false_iff_not]
              intro hEq
              have hAll : st.declassificationAuditLog.all
                  (auditEntryVisibleLegacy ctx (embedLegacyLabel (ctx.threadLabelOf reader))) = true := by
                rw [List.all_eq_true]
                intro a ha
                rw [auditEntryVisibleLegacy_eq]
                rw [← hEq] at ha
                unfold auditLogVisibleTo at ha
                exact (List.mem_filter.mp ha).2
              exact absurd hAll (by simpa [SystemState.declassificationAuditLog] using hV)
          · simp only [hDom, Bool.false_eq_true, ↓reduceIte, auditMonitorGate]
            split <;> simp [auditMonitorAuthorized]
    simp only [auditedArmSpec, auditedDecoded, hT,
      extractAuditAuthority, auditedGate, hRight, ↓reduceIte,
      Architecture.SyscallArgDecode.decodeAuditDrainArgs,
      Architecture.SyscallArgDecode.requireMessageLength, hL,
      auditedDecoded_msgReg regs 0 (by decide), bind, Except.bind, pure,
      Except.pure, auditDrainVisiblePrefix, hNot, Bool.false_eq_true]
  · simp only [auditedArmSpec, hT, extractAuditAuthority, auditedGate,
      Bool.eq_false_iff.mpr hRight, Bool.false_eq_true, ↓reduceIte]

/-- An audit call's general form: the specification's arm, whose taint step is
the identity (`auditTaintStep_eq`), every refusal carrying the state it was
handed.  Inlined, so a caller naming the syscall runs that call's arm alone. -/
noncomputable def auditGeneralR (ctx : LabelingContext) (sid : SyscallId) (regs : SeLe4n.RegisterFile)
    (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match auditedArmSpec ctx sid capAddr regs tid executingCore 0 cap st with
    | .error e => .error (e, st)
    | .ok r => .ok r

/-- An audit call on a capability that does not target the audit trail is
refused `.invalidCapability` before anything else is read
(`extractAuditAuthority`, the target checked first). -/
theorem auditedArmSpec_audit_not_trail (ctx : LabelingContext) (sid : SyscallId)
    (capAddr : SeLe4n.CPtr) (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) (st : SystemState)
    (hSid : sid = .auditRead ∨ sid = .auditDrain)
    (hT : ∀ code, cap.target ≠ .auditTrail code) :
    auditedArmSpec ctx sid capAddr regs tid executingCore 0 cap st = .error (.invalidCapability 0) := by
  have hA : extractAuditAuthority cap = .error (.invalidCapability 0) := by
    unfold extractAuditAuthority
    cases h : cap.target <;> first | rfl | exact absurd h (hT _)
  rcases hSid with rfl | rfl <;>
    simp only [auditedArmSpec,
      hA]

/-- **`.auditDrain` behind its operand check**: the idle-object check (the
target is checked before the right, as the gate checks it), then the admitted form — the drain and the staged
length written in place — or the general one (`auditDrainOperandArmR_eq`). -/
@[inline] def auditDrainOperandArmR (ctx : LabelingContext) (regs : SeLe4n.RegisterFile)
    (_capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
      if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
      else if auditTruncated .auditDrain regs cap then .error (.truncatedMessage, st)
      else if auditDrainAdmitted ctx st executingCore cap then
        let removed := auditDrainRemoved (auditedArgWord regs 0) st.declassificationAudit
        if st.declassificationAudit.drainAdmittedW removed then
          .ok ((), auditDrainPerform tid removed st)
        else .error (.resourceExhausted, st)
      else match cap.target with
        | .auditTrail _ => .error (.illegalAuthority, st)
        | _ => .error (.invalidCapability 0, st)

/-- What an audit call's operand check leaves to its arm: the specification's
arm and taint step, through the typed gate, is the arm alone on a capability
that resolves (`auditTaintStep_eq`): the arm checks the type and the right in
the gate's order. -/
theorem auditOperand_spec (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.syscallId = .auditRead ∨ decoded.syscallId = .auditDrain)
    (hRegs : Architecture.SyscallArgDecode.MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : decoded.msgInfo.length = routedLength regs)
    (st : SystemState) (tcb : TCB) (ref : CSpaceAddr)
    (hRef : lookupSlot tcb decoded.capAddr st = .ok ref) :
    RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
        (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
        st.declassificationAudit.length st.declassificationTaint) st =
      match SystemState.lookupSlotCap st ref with
      | none => .error (.invalidCapability 0, st)
      | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else auditGeneralR ctx decoded.syscallId regs decoded.capAddr tid executingCore cap st := by
  have hR : routedAudited decoded.syscallId = true := by
    rcases hSid with h | h <;> rw [h] <;> rfl
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded)
      (by rcases hSid with h | h <;> rw [h] <;> decide), RefusalCarrying.ofKernel,
    syscallInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef, auditTaintStep_eq st tid decoded hSid]
  rcases SystemState.lookupSlotCap st ref with _ | cap
  · rfl
  · simp only
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · simp only [hIdle, Bool.false_eq_true, ↓reduceIte, auditGeneralR]
      rw [dispatchWithCapChecked_eq_auditedArmSpec ctx decoded regs tid executingCore _ cap hR
        hRegs hLen rfl, auditedArmSpec_audit_xc ctx _ _ regs tid executingCore _ cap hSid]
      -- The gate's type and right restate the arm's own target-first checks.
      by_cases hT : ∃ code, cap.target = .auditTrail code
      · obtain ⟨code, hTc⟩ := hT
        have hAcc : syscallTargetAccepted decoded.syscallId st cap = true := by
          rcases hSid with h | h <;> simp [syscallTargetAccepted, h, hTc]
        by_cases hRt : cap.admitsRight (syscallRequiredRight decoded.syscallId) = true
        · simp only [hAcc, hRt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases auditedArmSpec ctx decoded.syscallId decoded.capAddr regs tid executingCore 0 cap
            st with _ | ⟨⟨⟩, post⟩ <;> rfl
        · have hNo := dispatchWithCapChecked_audit_insufficient_right_denied ctx
            (auditedDecoded decoded.syscallId decoded.capAddr regs) tid executingCore
            (auditedGate tid decoded.capAddr decoded.syscallId) cap st hSid hTc
            (by simpa [auditedGate] using hRt)
          have hNo' : auditedArmSpec ctx decoded.syscallId decoded.capAddr regs tid executingCore 0
              cap st = .error .illegalAuthority :=
            (congrFun (dispatchWithCapChecked_eq_auditedArmSpec ctx
              (auditedDecoded decoded.syscallId decoded.capAddr regs) regs tid executingCore
              (auditedGate tid decoded.capAddr decoded.syscallId) cap hR (fun _ _ => rfl) rfl
              rfl) st).symm.trans hNo
          simp only [hAcc, hRt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNo']
          rcases hSid with h | h <;> simp [h, syscallMissingRightError]
      · have hNA : syscallTargetAccepted decoded.syscallId st cap = false := by
          rcases hSid with h | h <;> cases hTc : cap.target <;>
            simp_all [syscallTargetAccepted, syscallObjectKind?]
        rw [auditedArmSpec_audit_not_trail ctx decoded.syscallId decoded.capAddr regs tid
          executingCore cap st hSid (fun code h => hT ⟨code, h⟩)]
        simp [hNA]

/-- `.auditDrain` behind its operand check is the specification's arm and taint
step, on every capability the operand resolves to. -/
theorem auditDrainOperandArmR_eq (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.syscallId = .auditDrain)
    (hRegs : Architecture.SyscallArgDecode.MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : decoded.msgInfo.length = routedLength regs)
    (st : SystemState) (tcb : TCB) (ref : CSpaceAddr)
    (hRef : lookupSlot tcb decoded.capAddr st = .ok ref) :
    auditDrainOperandArmR ctx regs decoded.capAddr tid executingCore
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
        (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
        st.declassificationAudit.length st.declassificationTaint) st := by
  rw [auditOperand_spec ctx decoded regs tid executingCore (.inr hSid) hRegs hLen st tcb ref hRef,
    hSid]
  rcases SystemState.lookupSlotCap st ref with _ | cap
  · rfl
  · simp only [auditDrainOperandArmR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    by_cases hTr : auditTruncated .auditDrain regs cap = true
    · simp only [hIdle, hTr, Bool.false_eq_true, ↓reduceIte, auditGeneralR,
        auditedArmSpec_audit_truncated ctx .auditDrain decoded.capAddr regs tid executingCore cap
          st (.inr rfl) hTr]
    · simp only [hIdle, hTr, Bool.false_eq_true, ↓reduceIte]
      split
      · next hA =>
        simp only [auditGeneralR, auditedArmSpec_auditDrain_admitted ctx decoded.capAddr regs tid
          executingCore cap st (Bool.eq_false_iff.mpr hTr) hA]
        split <;> rfl
      · next hA =>
        cases hT : cap.target with
        | auditTrail code =>
          simp only [auditGeneralR, auditedArmSpec_auditDrain_refused ctx decoded.capAddr regs tid
            executingCore cap st code hT (Bool.eq_false_iff.mpr hTr) (Bool.eq_false_iff.mpr hA)]
        | _ =>
          simp only [auditGeneralR, auditedArmSpec_audit_not_trail ctx .auditDrain decoded.capAddr
            regs tid executingCore cap st (.inr rfl) (fun c h => by rw [hT] at h; cases h)]

/-! ## `.auditRead` -/

/-- A number below `2 ^ 64` as its word: the word reads back the number. -/
theorem toNat_toUInt64_of_lt (v : Nat) (h : v < 18446744073709551616) :
    v.toUInt64.toNat = v := by
  simp only [Nat.toUInt64_eq]
  exact Nat.mod_eq_of_lt h

/-- `auditFieldChunkCount?` by repeated division (`auditChunkCountN_eq_div`). -/
noncomputable def auditChunkCountDiv (v : Nat) : Nat :=
  if v < auditFieldChunkModulus then 1
  else if v / auditFieldChunkModulus < auditFieldChunkModulus then 2
  else if v / auditFieldChunkModulus / auditFieldChunkModulus < auditFieldChunkModulus then 3
  else if v / auditFieldChunkModulus / auditFieldChunkModulus / auditFieldChunkModulus <
      auditFieldChunkModulus then 4
  else 0

/-- `auditFieldChunkCount?` as a code: `0` for `none`, else the count.  A
number below `2 ^ 64` (every value a field holds) is compared as its word, so
a number past `2 ^ 63`, which the runtime holds as a big number, is never
divided (`auditChunkCountN_eq_div`). -/
noncomputable def auditChunkCountN (v : Nat) : Nat :=
  if v < 18446744073709551616 then (if v.toUInt64 < 4294967296 then 1 else 2)
  else auditChunkCountDiv v

theorem auditChunkCountN_eq_div (v : Nat) : auditChunkCountN v = auditChunkCountDiv v := by
  unfold auditChunkCountN auditChunkCountDiv
  split
  · next h =>
    have hu := toNat_toUInt64_of_lt v h
    have hlt : (v.toUInt64 < 4294967296) ↔ v < 4294967296 := by
      rw [UInt64.lt_iff_toNat_lt, hu]; rfl
    show _ = if v < 4294967296 then 1 else if v / 4294967296 < 4294967296 then 2 else _
    by_cases h1 : v < 4294967296
    · simp only [hlt.mpr h1, ↓reduceIte, h1]
    · have h2 : v / 4294967296 < 4294967296 := by omega
      have h1' : ¬ (v.toUInt64 < 4294967296) := fun h' => h1 (hlt.mp h')
      simp only [h1', ↓reduceIte, h1, h2]
  · rfl

theorem auditFieldChunkCount?_eq_code (v : Nat) :
    auditFieldChunkCount? v =
      if auditChunkCountN v = 0 then none else some (auditChunkCountN v) := by
  rw [auditChunkCountN_eq_div]
  unfold auditFieldChunkCount? auditChunkCountDiv
  simp only [maxAuditFieldChunks, auditChunkCountUpTo]
  by_cases h1 : v < auditFieldChunkModulus
  · simp [h1]
  by_cases h2 : v / auditFieldChunkModulus < auditFieldChunkModulus
  · simp [h1, h2]
  by_cases h3 : v / auditFieldChunkModulus / auditFieldChunkModulus < auditFieldChunkModulus
  · simp [h1, h2, h3]
  by_cases h4 : v / auditFieldChunkModulus / auditFieldChunkModulus / auditFieldChunkModulus <
      auditFieldChunkModulus
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3, h4]

/-- A monitor's exported field, as its word: every field an entry records is one. -/
@[inline] def auditExportedWord (e : DeclassificationEvent) (f : AuditReadField) : UInt64 :=
  match f with
  | .srcDomain => e.srcDomain.word
  | .dstDomain => e.dstDomain.word
  | .targetObject => e.targetObject.word
  | .timestamp => e.stamp
  | .actorSubject => e.actor.subject.word
  | .actorDomain => e.actor.domain.word

theorem auditExportedFieldValue_eq_word (index : Nat) (e : DeclassificationEvent)
    (f : AuditReadField) :
    auditExportedFieldValue true index e f = (auditExportedWord e f).toNat := by
  cases f <;> rfl

/-- `auditChunkCountN` of a monitor's exported field, on the field's word
(`auditExportedChunkCount_eq`): a word never needs more than two chunks. -/
noncomputable def auditExportedChunkCount (e : DeclassificationEvent) (f : AuditReadField) : Nat :=
  if auditExportedWord e f < 4294967296 then 1 else 2

theorem auditExportedChunkCount_eq (index : Nat) (e : DeclassificationEvent) (f : AuditReadField) :
    auditExportedChunkCount e f = auditChunkCountN (auditExportedFieldValue true index e f) := by
  rw [auditExportedFieldValue_eq_word]
  unfold auditExportedChunkCount auditChunkCountN
  rw [if_pos (auditExportedWord e f).toNat_lt]
  simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A field's chunk count, read off the `index`th visible entry, as a code:
`0` when the entry or the count is missing, `n + 1` for count `n`. -/
noncomputable def auditFieldCountCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : Nat) (f : AuditReadField) : Nat :=
  match auditWindowFindVisible ctx reader r 0 r.length index with
  | 0 => 0
  | j + 1 =>
    let n := auditExportedChunkCount (r.entry j) f
    if n = 0 then 0 else n + 1

/-- Chunk `i` of `v` in base `K` by repeated division: the four chunks a field
exports never form the power `K ^ i`, a number past a word for `i ≥ 2`
(`divChunk_eq`). -/
noncomputable def divChunk (K v i : Nat) : Nat :=
  match i with
  | 0 => v % K
  | 1 => v / K % K
  | 2 => v / K / K % K
  | 3 => v / K / K / K % K
  | _ => v / K ^ i % K

theorem divChunk_eq (K v i : Nat) : divChunk K v i = v / K ^ i % K := by
  unfold divChunk
  split
  · rw [Nat.pow_zero, Nat.div_one]
  · rw [Nat.pow_one]
  · rw [Nat.div_div_eq_div_mul, ← Nat.pow_two]
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_two, Nat.mul_comm,
      ← Nat.pow_succ]
  · rfl

/-- `auditFieldChunk` without forming a power: a number below `2 ^ 64` read as
its word's halves, so a number past `2 ^ 63` is never divided, and any other by
repeated division (`auditFieldChunkCode_eq`). -/
noncomputable def auditFieldChunkCode (v i : Nat) : Nat :=
  if v < 18446744073709551616 then
    if i = 0 then (v.toUInt64 &&& 0xffffffff).toNat
    else if i = 1 then (v.toUInt64 >>> 32).toNat
    else if i < 4 then 0
    else divChunk auditFieldChunkModulus v i
  else divChunk auditFieldChunkModulus v i
theorem auditFieldChunkCode_eq (v i : Nat) : auditFieldChunkCode v i = auditFieldChunk v i := by
  rw [show auditFieldChunk v i = divChunk auditFieldChunkModulus v i from
    (divChunk_eq _ v i).symm]
  unfold auditFieldChunkCode
  split
  · next h =>
    have hu := toNat_toUInt64_of_lt v h
    split
    · next h0 =>
      subst h0
      rw [UInt64.toNat_and, hu]
      show v &&& (2 ^ 32 - 1) = v % 2 ^ 32
      exact Nat.and_two_pow_sub_one_eq_mod v 32
    split
    · next h1 =>
      subst h1
      rw [UInt64.toNat_shiftRight, hu]
      show v >>> (32 % 64) = v / 4294967296 % 4294967296
      rw [Nat.shiftRight_eq_div_pow]
      have : v / 2 ^ 32 < 2 ^ 32 := by omega
      exact (Nat.mod_eq_of_lt this).symm
    split
    · next h4 =>
      have h0 : v / 4294967296 / 4294967296 = 0 := by omega
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · show 0 = v / 4294967296 / 4294967296 % 4294967296
        rw [h0]
      · show 0 = v / 4294967296 / 4294967296 / 4294967296 % 4294967296
        rw [h0]
    · rfl
  · rfl

/-- `auditFieldChunkCode` of a monitor's exported field, on the field's word
(`auditExportedChunk_eq`). -/
noncomputable def auditExportedChunk (e : DeclassificationEvent) (f : AuditReadField)
    (i : Nat) : Nat :=
  if i = 0 then (auditExportedWord e f &&& 0xffffffff).toNat
  else if i = 1 then (auditExportedWord e f >>> 32).toNat
  else 0

theorem auditExportedChunk_eq (index : Nat) (e : DeclassificationEvent) (f : AuditReadField)
    (i : Nat) :
    auditExportedChunk e f i =
      auditFieldChunkCode (auditExportedFieldValue true index e f) i := by
  rw [auditExportedFieldValue_eq_word]
  have h1 : (auditExportedWord e f).toNat < 18446744073709551616 :=
    (auditExportedWord e f).toNat_lt
  unfold auditExportedChunk auditFieldChunkCode
  simp only [h1, ↓reduceIte, Nat.toUInt64_eq, UInt64.ofNat_toNat]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · next h4 =>
    rw [divChunk_eq, Nat.div_eq_of_lt]
    · rfl
    · exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (by decide : _ ≤ auditFieldChunkModulus ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A field's chunk, read off the `index`th visible entry, as a code: `0` when
the entry is missing or the chunk is out of range, `w + 1` for word `w`. -/
noncomputable def auditFieldWordCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index chunk : Nat) (f : AuditReadField) : Nat :=
  match auditWindowFindVisible ctx reader r 0 r.length index with
  | 0 => 0
  | j + 1 =>
    let n := auditExportedChunkCount (r.entry j) f
    if n ≠ 0 ∧ chunk < n then auditExportedChunk (r.entry j) f chunk + 1 else 0

/-- `ByteArray.toList`'s loop is the array's list after the bytes it has
consed. -/
theorem auditBytes_toList_loop (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro i r hk
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp only [this, ↓reduceIte]
    have hd : bs.data.toList.drop i = [] := by
      simp only [List.drop_eq_nil_iff, Array.length_toList]; exact Nat.le_of_not_lt this
    rw [hd, List.append_nil]
  | succ k ih =>
    intro i r hk
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i+1) _ (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    have hl : i < bs.data.toList.length := by simpa using hi
    rw [List.drop_eq_getElem_cons hl]
    simp [ByteArray.get!, hi]

theorem auditBytes_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [auditBytes_toList_loop bs _ 0 [] rfl]; simp

/-- Byte `i` of a string's UTF-8 encoding, `0` past its end, read in place. -/
noncomputable def auditBasisByteAt (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then (s.getUTF8Byte ⟨i⟩ h).toNat else 0

theorem auditBasisBytes_getD (e : DeclassificationEvent) (i : Nat) :
    ((auditBasisBytes e).getD i 0).toNat = auditBasisByteAt e.authorizationBasis.render i := by
  unfold auditBasisBytes
  generalize e.authorizationBasis.render = s
  rw [String.toUTF8_eq_toByteArray, auditBytes_toList]
  unfold auditBasisByteAt
  split
  · next h =>
    have h' : i < s.toByteArray.data.toList.length := by rw [Array.length_toList]; exact h
    simp [String.getUTF8Byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h',
      ByteArray.getElem_eq_getElem_data]
  · next h =>
    have h' : s.toByteArray.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_not_lt h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h']

theorem auditBasisBytes_length (e : DeclassificationEvent) :
    (auditBasisBytes e).length = e.authorizationBasis.render.utf8ByteSize := by
  unfold auditBasisBytes
  rw [String.toUTF8_eq_toByteArray, auditBytes_toList]
  simp only [Array.length_toList, String.utf8ByteSize, ByteArray.size]

/-- `auditBasisChunkValue` of an entry's designation, read in place. -/
noncomputable def auditBasisChunkCode (s : String) (i : Nat) : Nat :=
  auditBasisByteAt s (4 * i) + 256 * auditBasisByteAt s (4 * i + 1)
    + 65536 * auditBasisByteAt s (4 * i + 2) + 16777216 * auditBasisByteAt s (4 * i + 3)

theorem auditBasisChunkCode_eq (e : DeclassificationEvent) (i : Nat) :
    auditBasisChunkCode e.authorizationBasis.render i =
      auditBasisChunkValue (auditBasisBytes e) i := by
  unfold auditBasisChunkCode auditBasisChunkValue
  simp only [auditBasisBytes_getD]

/-- An entry's designation byte count, as a code. -/
noncomputable def auditBasisCountCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : Nat) : Nat :=
  match auditWindowFindVisible ctx reader r 0 r.length index with
  | 0 => 0
  | j + 1 =>
    let n := (r.entry j).authorizationBasis.render.utf8ByteSize
    if n ≤ maxAuditDesignationBytes then n + 1 else 0

/-- An entry's designation chunk, as a code. -/
noncomputable def auditBasisWordCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index chunk : Nat) : Nat :=
  match auditWindowFindVisible ctx reader r 0 r.length index with
  | 0 => 0
  | j + 1 =>
    let s := (r.entry j).authorizationBasis.render
    let n := s.utf8ByteSize
    if n ≤ maxAuditDesignationBytes then
      (if chunk < auditBasisChunkCount n then auditBasisChunkCode s chunk + 1 else 0)
    else 0

/-- A refusal-ledger slot's code: `0` for a slot out of range or empty, else
`f` of its refusal, read off the slot's words: `f` is applied to a refusal
literal on each side of the receiver flag, so inlined it reads the slot's fields
and no record is built, nor carried to a join of the two sides. -/
noncomputable def refusalSlotCode (rl : RefusalLedger) (slot : Nat)
    (f : DeclassificationRefusal → Nat) : Nat :=
  if h : slot < refusalRingSize then
    let s := rl.slots.get ⟨slot, h⟩
    if s.occupied then
      if s.receiverNamed then f (s.toRefusalWith (some s.receiver)) else f (s.toRefusalWith none)
    else 0
  else 0

/-- A refusal-ledger slot's code for a reader of its scalar fields alone (every
field but the receiver): `f` of the slot's refusal with no receiver, a literal
`f` inlined reads straight off the slot's words, so the read builds no record
(`refusalScalarSlotCode_some`). -/
noncomputable def refusalScalarSlotCode (rl : RefusalLedger) (slot : Nat)
    (f : DeclassificationRefusal → Nat) : Nat :=
  if h : slot < refusalRingSize then
    let s := rl.slots.get ⟨slot, h⟩
    if s.occupied then f (s.toRefusalWith none) else 0
  else 0

/-- A word's chunk count: a word never needs more than two chunks. -/
noncomputable def wordChunkCount (w : UInt64) : Nat := if w < 4294967296 then 1 else 2

theorem auditChunkCountN_toNat (w : UInt64) : auditChunkCountN w.toNat = wordChunkCount w := by
  unfold auditChunkCountN wordChunkCount
  rw [if_pos w.toNat_lt]
  simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A word's chunk `i`, read off its halves. -/
noncomputable def wordChunk (w : UInt64) (i : Nat) : Nat :=
  if i = 0 then (w &&& 0xffffffff).toNat
  else if i = 1 then (w >>> 32).toNat
  else if i < 4 then 0
  else divChunk auditFieldChunkModulus w.toNat i

theorem auditFieldChunkCode_toNat (w : UInt64) (i : Nat) :
    auditFieldChunkCode w.toNat i = wordChunk w i := by
  unfold auditFieldChunkCode wordChunk
  rw [if_pos w.toNat_lt]
  simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]

/-- A refusal field's chunk count: the requested target read off its word, so an
address past `2 ^ 63` builds no number (`refusalFieldCount_eq`). -/
noncomputable def refusalFieldCount (r : DeclassificationRefusal) (f : RefusalReadField) : Nat :=
  match f with
  | .requestedTarget => wordChunkCount r.requestedTarget.word
  | _ => auditChunkCountN (refusalExportedFieldValue r f)

theorem refusalFieldCount_eq (r : DeclassificationRefusal) (f : RefusalReadField) :
    refusalFieldCount r f = auditChunkCountN (refusalExportedFieldValue r f) := by
  cases f
  · rfl
  · rfl
  · exact (auditChunkCountN_toNat _).symm

/-- A refusal field's chunk, the requested target read off its word
(`refusalFieldChunk_eq`). -/
noncomputable def refusalFieldChunk (r : DeclassificationRefusal) (f : RefusalReadField)
    (chunk : Nat) : Nat :=
  match f with
  | .requestedTarget => wordChunk r.requestedTarget.word chunk
  | _ => auditFieldChunkCode (refusalExportedFieldValue r f) chunk

theorem refusalFieldChunk_eq (r : DeclassificationRefusal) (f : RefusalReadField) (chunk : Nat) :
    refusalFieldChunk r f chunk = auditFieldChunkCode (refusalExportedFieldValue r f) chunk := by
  cases f
  · rfl
  · rfl
  · exact (auditFieldChunkCode_toNat _ _).symm

/-- A refusal's field chunk count, as a code. -/
noncomputable def refusalFieldCountCode (r : DeclassificationRefusal) (f : RefusalReadField) : Nat :=
  let n := refusalFieldCount r f
  if n = 0 then 0 else n + 1

/-- A refusal's field chunk, as a code. -/
noncomputable def refusalFieldWordCode (r : DeclassificationRefusal) (f : RefusalReadField)
    (chunk : Nat) : Nat :=
  let n := refusalFieldCount r f
  if n ≠ 0 ∧ chunk < n then refusalFieldChunk r f chunk + 1 else 0

/-- A refusal-ledger slot's tag word, as a code: `refusalTagsWord` of the
slot's refusal, the reason's discriminant read off the slot's code
(`KernelError.toDiscriminant_ofPayloadWords`), so the error its words spell is
never rebuilt (`refusalTagsSlotCode_eq`). -/
noncomputable def refusalTagsSlotCode (rl : RefusalLedger) (slot : Nat) : Nat :=
  if h : slot < refusalRingSize then
    let s := rl.slots.get ⟨slot, h⟩
    if s.occupied then
      s.originatingCore.val + refusalTagSlots * (s.syscall.toNat +
        refusalTagSlots * KernelError.discriminantOfCode s.reasonCode) + 1
    else 0
  else 0

theorem refusalTagsSlotCode_eq (rl : RefusalLedger) (slot : Nat) :
    refusalTagsSlotCode rl slot =
      refusalScalarSlotCode rl slot (fun x => refusalTagsWord x + 1) := by
  unfold refusalTagsSlotCode refusalScalarSlotCode
  split
  · dsimp only
    split
    · simp only [refusalTagsWord, RefusalSlot.toRefusalWith, RefusalSlot.reason,
        KernelError.toDiscriminant_ofPayloadWords]
    · rfl
  · rfl

/-- A refusal's receiver chunk count, as a code (`1` for no receiver: count 0). -/
noncomputable def refusalReceiverCountCode (r : DeclassificationRefusal) : Nat :=
  match r.refusedReceiver with
  | none => 1
  | some receiver =>
    let n := auditChunkCountN receiver.val
    if n = 0 then 0 else n + 1

/-- A refusal's receiver chunk, as a code. -/
noncomputable def refusalReceiverWordCode (r : DeclassificationRefusal) (chunk : Nat) : Nat :=
  match r.refusedReceiver with
  | none => 0
  | some receiver =>
    let n := auditChunkCountN receiver.val
    if n ≠ 0 ∧ chunk < n then auditFieldChunkCode receiver.val chunk + 1 else 0

/-- **Whether a later event names an earlier one**, read off the later event's
snapshot words (`declassificationEventNames_eq_code`). -/
noncomputable def auditEventNamesCode (later earlier : DeclassificationEvent) : Bool :=
  later.predecessorWords.containsCode earlier.timestamp

theorem declassificationEventNames_eq_code (later earlier : DeclassificationEvent) :
    declassificationEventNames later earlier = auditEventNamesCode later earlier :=
  TaintWords.decode_contains_eq _ _

/-- A causality verdict over two visible entries, as a code. -/
noncomputable def auditChainCode (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing)
    (later earlier : Nat) : Nat :=
  match auditWindowFindVisible ctx reader r 0 r.length later,
      auditWindowFindVisible ctx reader r 0 r.length earlier with
  | j + 1, i + 1 => (if auditEventNamesCode (r.entry j) (r.entry i) then 1 else 0) + 1
  | _, _ => 0

/-- **A monitor's audit read, walked in place**, as a code: `w + 1` for the word
`w` the specification returns (`auditReadFastCode_spec`), `0` for a read the
specification refuses.  Every opcode is read off the trail's live window and the
refusal ledger's slots, so no view, designation, number or tag list is built. -/
noncomputable def auditReadFastCode (ctx : LabelingContext) (reader : SecurityDomain) (st : SystemState)
    (opcode index chunk : Nat) : Nat :=
  let r := st.declassificationAudit
  let rl := st.declassificationRefusals
  match opcode with
  | 0 => auditStatusWord (auditWindowVisibleCount ctx reader r 0 r.length 0) r.epoch + 1
  | 1 => auditFieldCountCode ctx reader r index .srcDomain
  | 2 => auditFieldCountCode ctx reader r index .dstDomain
  | 3 => auditFieldCountCode ctx reader r index .targetObject
  | 4 => auditFieldCountCode ctx reader r index .timestamp
  | 5 => auditFieldWordCode ctx reader r index chunk .srcDomain
  | 6 => auditFieldWordCode ctx reader r index chunk .dstDomain
  | 7 => auditFieldWordCode ctx reader r index chunk .targetObject
  | 8 => auditFieldWordCode ctx reader r index chunk .timestamp
  | 9 =>
    match auditWindowFindVisible ctx reader r 0 r.length index with
    | 0 => 0
    | j + 1 => auditCoreAndTrustWord (r.entry j) + 1
  | 10 => auditBasisCountCode ctx reader r index
  | 11 => auditBasisWordCode ctx reader r index chunk
  | 12 => refusalStatusWord rl.nextSlot.val rl.version + 1
  | 13 => refusalCountersWord rl.attemptCount.val rl.droppedCount.val + 1
  | 14 => refusalTagsSlotCode rl index
  | 15 => refusalScalarSlotCode rl index fun x => refusalFieldCountCode x .subject
  | 16 => refusalScalarSlotCode rl index fun x => refusalFieldCountCode x .subjectDomain
  | 17 => refusalScalarSlotCode rl index fun x => refusalFieldCountCode x .requestedTarget
  | 18 => refusalScalarSlotCode rl index fun x => refusalFieldWordCode x .subject chunk
  | 19 => refusalScalarSlotCode rl index fun x => refusalFieldWordCode x .subjectDomain chunk
  | 20 => refusalScalarSlotCode rl index fun x => refusalFieldWordCode x .requestedTarget chunk
  | 21 => auditFieldCountCode ctx reader r index .actorSubject
  | 22 => auditFieldCountCode ctx reader r index .actorDomain
  | 23 => auditFieldWordCode ctx reader r index chunk .actorSubject
  | 24 => auditFieldWordCode ctx reader r index chunk .actorDomain
  | 25 => refusalSlotCode rl index refusalReceiverCountCode
  | 26 => refusalSlotCode rl index fun x => refusalReceiverWordCode x chunk
  | 27 => if index = 0 then 0 else auditChainCode ctx reader r index (index - 1)
  | 28 => if chunk < index then auditChainCode ctx reader r index chunk else 0
  | 29 =>
    if chunk < r.epoch then
      match auditWindowFindVisible ctx reader r 0 r.length index with
      | 0 => 0
      | j + 1 => (if (r.entry j).predecessorWords.containsCode chunk then 1 else 0) + 1
    else 0
  | _ => 0

/-- The visible view's entries, found in place. -/
theorem auditLogVisibleTo_getElem? (ctx : LabelingContext) (reader : SecurityDomain)
    (st : SystemState) (k : Nat) :
    (auditLogVisibleTo (liftLegacyContext ctx) reader st.declassificationAuditLog)[k]? =
      match auditWindowFindVisible ctx reader st.declassificationAudit 0
          st.declassificationAudit.length k with
      | 0 => none
      | j + 1 => some (st.declassificationAudit.entry j) := by
  unfold auditLogVisibleTo
  rw [← auditEntryVisibleLegacy_eq, show st.declassificationAuditLog =
    st.declassificationAudit.toList from rfl, AuditRing.toList_eq_window, auditWindowFindVisible_eq]

/-- The visible view's length, counted in place. -/
theorem auditLogVisibleTo_length (ctx : LabelingContext) (reader : SecurityDomain)
    (st : SystemState) :
    (auditLogVisibleTo (liftLegacyContext ctx) reader st.declassificationAuditLog).length =
      auditWindowVisibleCount ctx reader st.declassificationAudit 0
        st.declassificationAudit.length 0 := by
  unfold auditLogVisibleTo
  rw [← auditEntryVisibleLegacy_eq, show st.declassificationAuditLog =
    st.declassificationAudit.toList from rfl, AuditRing.toList_eq_window,
    auditWindowVisibleCount_eq, Nat.zero_add]

/-- A field-count code is the specification's chunk count, for a monitor. -/
theorem auditFieldCountCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index w : Nat) (f : AuditReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : auditFieldCountCode ctx reader st.declassificationAudit index f = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.fieldChunkCount index f) =
      .ok w := by
  unfold auditFieldCountCode at h
  simp only [auditExportedChunkCount_eq index] at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?, hIs, auditFieldChunkCount?_eq_code]
  split at h
  · cases h
  · next j hF =>
    by_cases hn : auditChunkCountN (auditExportedFieldValue true index
      (st.declassificationAudit.entry j) f) = 0
    · simp only [hn, ↓reduceIte] at h; cases h
    · simp only [hn, ↓reduceIte, Nat.add_right_cancel_iff] at h ⊢
      rw [h]

/-- A field-chunk code is the specification's chunk, for a monitor. -/
theorem auditFieldWordCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index chunk w : Nat) (f : AuditReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : auditFieldWordCode ctx reader st.declassificationAudit index chunk f = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.field index f chunk) =
      .ok w := by
  unfold auditFieldWordCode at h
  simp only [auditExportedChunkCount_eq index, auditExportedChunk_eq index] at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?, hIs, auditFieldChunkCount?_eq_code]
  split at h
  · cases h
  · next j hF =>
    by_cases hc : auditChunkCountN (auditExportedFieldValue true index
        (st.declassificationAudit.entry j) f) ≠ 0 ∧
      chunk < auditChunkCountN (auditExportedFieldValue true index
        (st.declassificationAudit.entry j) f)
    · obtain ⟨hn, hlt⟩ := hc
      simp only [ne_eq, hn, not_false_eq_true, hlt, and_self, ↓reduceIte,
        Nat.add_right_cancel_iff, auditFieldChunkCode_eq] at h ⊢
      rw [h]
    · simp only [hc, ↓reduceIte] at h; cases h

/-- A designation byte-count code is the specification's count. -/
theorem auditBasisCountCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index w : Nat)
    (h : auditBasisCountCode ctx reader st.declassificationAudit index = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.basisByteCount index) =
      .ok w := by
  unfold auditBasisCountCode at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?]
  split at h
  · cases h
  · next j hF =>
    simp only [auditBasisBytes_length]
    by_cases hn : (st.declassificationAudit.entry j).authorizationBasis.render.utf8ByteSize ≤
        maxAuditDesignationBytes
    · simp only [hn, ↓reduceIte, Nat.add_right_cancel_iff] at h ⊢
      rw [h]
    · simp only [hn, ↓reduceIte] at h; cases h

/-- A designation chunk code is the specification's chunk. -/
theorem auditBasisWordCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index chunk w : Nat)
    (h : auditBasisWordCode ctx reader st.declassificationAudit index chunk = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.basisChunk index chunk) =
      .ok w := by
  unfold auditBasisWordCode at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?]
  split at h
  · cases h
  · next j hF =>
    simp only [auditBasisBytes_length]
    by_cases hn : (st.declassificationAudit.entry j).authorizationBasis.render.utf8ByteSize ≤
        maxAuditDesignationBytes
    · by_cases hc : chunk < auditBasisChunkCount
          (st.declassificationAudit.entry j).authorizationBasis.render.utf8ByteSize
      · simp only [hn, hc, ↓reduceIte, Nat.add_right_cancel_iff] at h ⊢
        rw [← auditBasisChunkCode_eq, h]
      · simp only [hn, hc, ↓reduceIte] at h; cases h
    · simp only [hn, ↓reduceIte] at h; cases h

/-- A refusal slot's code is nonzero only on a present slot. -/
theorem refusalSlotCode_some {rl : RefusalLedger} {slot w : Nat}
    {f : DeclassificationRefusal → Nat} (h : refusalSlotCode rl slot f = w + 1) :
    ∃ (hs : slot < refusalRingSize) (r : DeclassificationRefusal),
      rl.recent.get ⟨slot, hs⟩ = some r ∧ f r = w + 1 := by
  unfold refusalSlotCode at h
  split at h
  · next hs =>
    dsimp only at h
    split at h
    · next hOcc =>
      split at h
      · next hN =>
        exact ⟨hs, _, by simp only [RefusalLedger.recent_get, RefusalSlot.view, hOcc,
          RefusalSlot.toRefusal, RefusalSlot.receiver?, hN, ↓reduceIte], h⟩
      · next hN =>
        exact ⟨hs, _, by simp only [RefusalLedger.recent_get, RefusalSlot.view, hOcc,
          RefusalSlot.toRefusal, RefusalSlot.receiver?, hN, ↓reduceIte, Bool.false_eq_true], h⟩
    · cases h
  · cases h

/-- A scalar slot's code is nonzero only on a present slot, for a reader `f` the
receiver does not move. -/
theorem refusalScalarSlotCode_some {rl : RefusalLedger} {slot w : Nat}
    {f : DeclassificationRefusal → Nat}
    (hScalar : ∀ r : DeclassificationRefusal, f { r with refusedReceiver := none } = f r)
    (h : refusalScalarSlotCode rl slot f = w + 1) :
    ∃ (hs : slot < refusalRingSize) (r : DeclassificationRefusal),
      rl.recent.get ⟨slot, hs⟩ = some r ∧ f r = w + 1 := by
  unfold refusalScalarSlotCode at h
  split at h
  · next hs =>
    dsimp only at h
    split at h
    · next hOcc =>
      refine ⟨hs, (rl.slots.get ⟨slot, hs⟩).toRefusal, ?_, ?_⟩
      · simp only [RefusalLedger.recent_get, RefusalSlot.view, hOcc, ↓reduceIte]
      · exact (hScalar _).symm.trans h
    · cases h
  · cases h

/-- A refusal-ledger opcode's code is the specification's word, for a monitor. -/
theorem refusalFieldCountCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot w : Nat) (f : RefusalReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalScalarSlotCode st.declassificationRefusals slot
      (fun x => refusalFieldCountCode x f) = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalSlotFieldChunkCount slot f) =
      .ok w := by
  obtain ⟨hs, r, hr, hf⟩ := refusalScalarSlotCode_some (fun _ => rfl) h
  simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr, auditFieldChunkCount?_eq_code]
  unfold refusalFieldCountCode at hf
  rw [refusalFieldCount_eq] at hf
  by_cases hn : auditChunkCountN (refusalExportedFieldValue r f) = 0
  · simp only [hn, ↓reduceIte] at hf; cases hf
  · simp only [hn, ↓reduceIte, Nat.add_right_cancel_iff] at hf ⊢
    rw [hf]

theorem refusalFieldWordCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot chunk w : Nat) (f : RefusalReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalScalarSlotCode st.declassificationRefusals slot
      (fun x => refusalFieldWordCode x f chunk) = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalSlotField slot f chunk) =
      .ok w := by
  obtain ⟨hs, r, hr, hf⟩ := refusalScalarSlotCode_some (fun _ => rfl) h
  simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr, auditFieldChunkCount?_eq_code]
  unfold refusalFieldWordCode at hf
  rw [refusalFieldCount_eq, refusalFieldChunk_eq] at hf
  by_cases hc : auditChunkCountN (refusalExportedFieldValue r f) ≠ 0 ∧
      chunk < auditChunkCountN (refusalExportedFieldValue r f)
  · obtain ⟨hn, hlt⟩ := hc
    simp only [ne_eq, hn, not_false_eq_true, hlt, and_self, ↓reduceIte,
      Nat.add_right_cancel_iff, auditFieldChunkCode_eq] at hf ⊢
    rw [hf]
  · simp only [hc, ↓reduceIte] at hf; cases hf

theorem refusalReceiverCountCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot w : Nat)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalSlotCode st.declassificationRefusals slot refusalReceiverCountCode = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalReceiverChunkCount slot) =
      .ok w := by
  obtain ⟨hs, r, hr, hf⟩ := refusalSlotCode_some h
  simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr, auditFieldChunkCount?_eq_code]
  unfold refusalReceiverCountCode at hf
  split at hf
  · next hN =>
    simp only [hN] at hf ⊢
    obtain rfl : w = 0 := by omega
    rfl
  · next rc hN =>
    simp only [hN]
    by_cases hn : auditChunkCountN rc.val = 0
    · simp only [hn, ↓reduceIte] at hf; cases hf
    · simp only [hn, ↓reduceIte, Nat.add_right_cancel_iff] at hf ⊢
      rw [hf]

theorem refusalReceiverWordCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot chunk w : Nat)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalSlotCode st.declassificationRefusals slot
      (fun x => refusalReceiverWordCode x chunk) = w + 1) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalReceiverChunk slot chunk) =
      .ok w := by
  obtain ⟨hs, r, hr, hf⟩ := refusalSlotCode_some h
  simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr, auditFieldChunkCount?_eq_code]
  unfold refusalReceiverWordCode at hf
  split at hf
  · cases hf
  · next rc hN =>
    simp only [hN]
    by_cases hc : auditChunkCountN rc.val ≠ 0 ∧ chunk < auditChunkCountN rc.val
    · obtain ⟨hn, hlt⟩ := hc
      simp only [ne_eq, hn, not_false_eq_true, hlt, and_self, ↓reduceIte,
        Nat.add_right_cancel_iff, auditFieldChunkCode_eq] at hf ⊢
      rw [hf]
    · simp only [hc, ↓reduceIte] at hf; cases hf

/-- A causality code is the specification's verdict over two visible entries. -/
theorem auditChainCode_some {ctx : LabelingContext} {reader : SecurityDomain} {st : SystemState}
    {later earlier w : Nat}
    (h : auditChainCode ctx reader st.declassificationAudit later earlier = w + 1) :
    ∃ j i, auditWindowFindVisible ctx reader st.declassificationAudit 0
        st.declassificationAudit.length later = j + 1 ∧
      auditWindowFindVisible ctx reader st.declassificationAudit 0
        st.declassificationAudit.length earlier = i + 1 ∧
      (if declassificationEventNames (st.declassificationAudit.entry j)
          (st.declassificationAudit.entry i) then 1 else 0) = w := by
  unfold auditChainCode at h
  split at h
  · next j i hF1 hF2 =>
    refine ⟨j, i, hF1, hF2, ?_⟩
    rw [declassificationEventNames_eq_code]
    omega
  · cases h

/-- **A read's code is the specification's word**, for a reader the clearance
dominates. -/
theorem auditReadFastCode_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (opcode index chunk w : Nat)
    (hMon : DomainFlowPolicy.legacyLattice.canFlow m reader = true)
    (h : auditReadFastCode ctx reader st opcode index chunk = w + 1) :
    (match decodeAuditReadOp opcode index chunk with
     | none => (.error .invalidSyscallArgument : Except KernelError Nat)
     | some op => auditReadWord (liftLegacyContext ctx) (some m) reader st op) = .ok w := by
  have hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true := hMon
  unfold auditReadFastCode at h
  dsimp only at h
  match opcode, h with
  | 0, h =>
    simp only [decodeAuditReadOp, auditReadWord, hIs, ↓reduceIte, auditLogVisibleTo_length]
    simp only [Nat.add_right_cancel_iff] at h
    rw [h]
  | 1, h => exact auditFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 2, h => exact auditFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 3, h => exact auditFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 4, h => exact auditFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 5, h => exact auditFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 6, h => exact auditFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 7, h => exact auditFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 8, h => exact auditFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 9, h =>
    simp only [decodeAuditReadOp, auditReadWord, auditLogVisibleTo_getElem?]
    generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
      st.declassificationAudit.length index = v at h ⊢
    cases v with
    | zero => cases h
    | succ j =>
      simp only [Nat.add_right_cancel_iff] at h
      subst h; rfl
  | 10, h => exact auditBasisCountCode_spec ctx m reader st _ _ h
  | 11, h => exact auditBasisWordCode_spec ctx m reader st _ _ _ h
  | 12, h =>
    simp only [decodeAuditReadOp, auditReadWord, hIs, ↓reduceIte]
    simp only [Nat.add_right_cancel_iff] at h
    rw [h]
  | 13, h =>
    simp only [decodeAuditReadOp, auditReadWord, hIs, ↓reduceIte]
    simp only [Nat.add_right_cancel_iff] at h
    rw [h]
  | 14, h =>
    rw [refusalTagsSlotCode_eq] at h
    obtain ⟨hs, r, hr, hf⟩ := refusalScalarSlotCode_some (fun _ => rfl) h
    simp only [decodeAuditReadOp, auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr]
    simp only [Nat.add_right_cancel_iff] at hf
    rw [hf]
  | 15, h => exact refusalFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 16, h => exact refusalFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 17, h => exact refusalFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 18, h => exact refusalFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 19, h => exact refusalFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 20, h => exact refusalFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 21, h => exact auditFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 22, h => exact auditFieldCountCode_spec ctx m reader st _ _ _ hIs h
  | 23, h => exact auditFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 24, h => exact auditFieldWordCode_spec ctx m reader st _ _ _ _ hIs h
  | 25, h => exact refusalReceiverCountCode_spec ctx m reader st _ _ hIs h
  | 26, h => exact refusalReceiverWordCode_spec ctx m reader st _ _ _ hIs h
  | 27, h =>
    by_cases hi : index = 0
    · simp only [hi, ↓reduceIte] at h; cases h
    · simp only [hi, ↓reduceIte] at h
      obtain ⟨j, i, hF1, hF2, hw⟩ := auditChainCode_some h
      simp only [decodeAuditReadOp, auditReadWord, auditLogVisibleTo_getElem?, hF1, hF2, hi,
        ↓reduceIte, hw]
  | 28, h =>
    by_cases hc : chunk < index
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨j, i, hF1, hF2, hw⟩ := auditChainCode_some h
      simp only [decodeAuditReadOp, auditReadWord, auditLogVisibleTo_getElem?, hF1, hF2, hc,
        ↓reduceIte, hw]
    · simp only [hc, ↓reduceIte] at h; cases h
  | 29, h =>
    by_cases hc : chunk < st.declassificationAudit.epoch
    · simp only [hc, ↓reduceIte] at h
      split at h
      · cases h
      · next j hF =>
        simp only [decodeAuditReadOp, auditReadWord, hIs, ↓reduceIte,
          SystemState.declassificationAuditEpoch, hc, auditLogVisibleTo_getElem?, hF,
          TaintWords.decode_contains_eq]
        simp only [Nat.add_right_cancel_iff] at h
        rw [h]
    · simp only [hc, ↓reduceIte] at h; cases h
  | _ + 30, h => cases h

/-- Every opcode below 30 names a read. -/
theorem decodeAuditReadOp_isSome {n : Nat} (h : n < 30) (index chunk : Nat) :
    (decodeAuditReadOp n index chunk).isSome = true := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _
  | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ => rfl
  | _ + 30, h => exact absurd h (by omega)

/-- No opcode from 30 names a read. -/
theorem decodeAuditReadOp_none {n : Nat} (h : 30 ≤ n) (index chunk : Nat) :
    decodeAuditReadOp n index chunk = none := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 30 := ⟨n - 30, by omega⟩
  rfl

/-! ### A refused read, found in place

The refusal the specification answers a monitor's read with when its code is
`0` (`auditReadFastRefusal_spec`): each one a closed constant, found by the
walks the code takes, so a refused read builds nothing either. -/

/-- The refusal of a read naming visible entry `index`: `invalidArgument` of
the index word when the caller's view holds none, else `k` of the entry's
position in the ring. -/
noncomputable def auditEntryRefusal (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : Nat) (k : Nat → KernelError) : KernelError :=
  match auditWindowFindVisible ctx reader r 0 r.length index with
  | 0 => .invalidArgument auditReadIndexWord
  | j + 1 => k j

/-- A chunk read's refusal once its value is found, given the value's chunk
count: none (`0`, a value too wide to export) or a chunk past the last. -/
noncomputable def auditChunkRefusal (n : Nat) : KernelError :=
  if n = 0 then .auditFieldTooLarge else .invalidArgument auditReadChunkWord

/-- The refusal of a read naming refusal-ledger slot `slot`: `invalidArgument`
of the index word for a slot out of range or empty, else `k` of its refusal,
read off the slot's words as `refusalSlotCode` reads them. -/
noncomputable def refusalSlotRefusal (rl : RefusalLedger) (slot : Nat)
    (k : DeclassificationRefusal → KernelError) : KernelError :=
  if h : slot < refusalRingSize then
    let s := rl.slots.get ⟨slot, h⟩
    if s.occupied then
      if s.receiverNamed then k (s.toRefusalWith (some s.receiver)) else k (s.toRefusalWith none)
    else .invalidArgument auditReadIndexWord
  else .invalidArgument auditReadIndexWord

/-- **A monitor's refused read, found in place**: the error the specification
refuses a read with whose code (`auditReadFastCode`) is `0`
(`auditReadFastRefusal_spec`) — an index the caller's view does not hold or a
ledger slot out of range or empty (`invalidArgument` of the index word), a
chunk past the value's last or an entry pair out of order (`invalidArgument`
of the chunk word), a value too wide to export (`auditFieldTooLarge`), or an
opcode that names no read (`invalidSyscallArgument`).  The opcodes whose code
is never `0` (the status words and the counters) take the last arm. -/
noncomputable def auditReadFastRefusal (ctx : LabelingContext) (reader : SecurityDomain) (st : SystemState)
    (opcode index chunk : Nat) : KernelError :=
  let r := st.declassificationAudit
  let rl := st.declassificationRefusals
  match opcode with
  | 1 | 2 | 3 | 4 | 21 | 22 | 10 => auditEntryRefusal ctx reader r index fun _ => .auditFieldTooLarge
  | 5 => auditEntryRefusal ctx reader r index fun j =>
      auditChunkRefusal (auditExportedChunkCount (r.entry j) .srcDomain)
  | 6 => auditEntryRefusal ctx reader r index fun j =>
      auditChunkRefusal (auditExportedChunkCount (r.entry j) .dstDomain)
  | 7 => auditEntryRefusal ctx reader r index fun j =>
      auditChunkRefusal (auditExportedChunkCount (r.entry j) .targetObject)
  | 8 => auditEntryRefusal ctx reader r index fun j =>
      auditChunkRefusal (auditExportedChunkCount (r.entry j) .timestamp)
  | 23 => auditEntryRefusal ctx reader r index fun j =>
      auditChunkRefusal (auditExportedChunkCount (r.entry j) .actorSubject)
  | 24 => auditEntryRefusal ctx reader r index fun j =>
      auditChunkRefusal (auditExportedChunkCount (r.entry j) .actorDomain)
  | 9 | 14 | 27 => .invalidArgument auditReadIndexWord
  | 11 => auditEntryRefusal ctx reader r index fun j =>
      if (r.entry j).authorizationBasis.render.utf8ByteSize ≤ maxAuditDesignationBytes then
        .invalidArgument auditReadChunkWord
      else .auditFieldTooLarge
  | 15 | 16 | 17 | 25 => refusalSlotRefusal rl index fun _ => .auditFieldTooLarge
  | 18 => refusalSlotRefusal rl index fun x => auditChunkRefusal (refusalFieldCount x .subject)
  | 19 => refusalSlotRefusal rl index fun x =>
      auditChunkRefusal (refusalFieldCount x .subjectDomain)
  | 20 => refusalSlotRefusal rl index fun x =>
      auditChunkRefusal (refusalFieldCount x .requestedTarget)
  | 26 => refusalSlotRefusal rl index fun x =>
      match x.refusedReceiver with
      | none => .invalidArgument auditReadChunkWord
      | some receiver => auditChunkRefusal (auditChunkCountN receiver.val)
  | 28 => if chunk < index then .invalidArgument auditReadIndexWord
      else .invalidArgument auditReadChunkWord
  | 29 => if chunk < r.epoch then .invalidArgument auditReadIndexWord
      else .invalidArgument auditReadChunkWord
  | _ => .invalidSyscallArgument

/-- WS-SX SX53.3 part 2: **a refused read is never an internal code**: every
refusal a read answers is an index, chunk or opcode refusal or a value too wide
to export, whatever the ledger slot it reads holds.  The internal-code
confinement check (`SeLe4n.Testing.InternalCodeConfinement`) stops at this
read on the strength of this theorem: the read decodes a ledger slot's words
into a refusal record (`RefusalSlot.reason`), and no reply it gives is that
record's reason. -/
theorem auditReadFastRefusal_not_internal (ctx : LabelingContext) (reader : SecurityDomain)
    (st : SystemState) (opcode index chunk : Nat) :
    (auditReadFastRefusal ctx reader st opcode index chunk).isInternal = false := by
  have hC : ∀ n, (auditChunkRefusal n).isInternal = false := by
    intro n; unfold auditChunkRefusal; split <;> rfl
  have hE : ∀ k : Nat → KernelError, (∀ j, (k j).isInternal = false) →
      (auditEntryRefusal ctx reader st.declassificationAudit index k).isInternal = false := by
    intro k hk; unfold auditEntryRefusal; split
    · rfl
    · exact hk _
  have hS : ∀ k : DeclassificationRefusal → KernelError, (∀ x, (k x).isInternal = false) →
      (refusalSlotRefusal st.declassificationRefusals index k).isInternal = false := by
    intro k hk; unfold refusalSlotRefusal; split
    · dsimp only; split
      · split <;> exact hk _
      · rfl
    · rfl
  unfold auditReadFastRefusal
  dsimp only
  split
  all_goals first
    | rfl
    | (apply hE; intro j; first | rfl | apply hC | (split <;> rfl))
    | (apply hS; intro x; first | rfl | apply hC | (split <;> first | rfl | apply hC))
    | (split <;> rfl)

/-- An opcode from 30 names no read, and is refused as the decode refuses it. -/
theorem auditReadFastRefusal_of_ge {ctx : LabelingContext} {reader : SecurityDomain}
    {st : SystemState} {opcode : Nat} (h : 30 ≤ opcode) (index chunk : Nat) :
    auditReadFastRefusal ctx reader st opcode index chunk = .invalidSyscallArgument := by
  obtain ⟨k, rfl⟩ : ∃ k, opcode = k + 30 := ⟨opcode - 30, by omega⟩
  rfl

/-- A refused field-count code is the specification's refusal, for a monitor. -/
theorem auditFieldCountCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index : Nat) (f : AuditReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : auditFieldCountCode ctx reader st.declassificationAudit index f = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.fieldChunkCount index f) =
      .error (auditEntryRefusal ctx reader st.declassificationAudit index
        fun _ => .auditFieldTooLarge) := by
  unfold auditFieldCountCode at h
  simp only [auditExportedChunkCount_eq index] at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?, hIs, auditFieldChunkCount?_eq_code,
    auditEntryRefusal]
  generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
    st.declassificationAudit.length index = v at h ⊢
  cases v with
  | zero => rfl
  | succ j =>
    dsimp only at h ⊢
    by_cases hn : auditChunkCountN (auditExportedFieldValue true index
      (st.declassificationAudit.entry j) f) = 0
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte] at h; cases h

/-- A refused field-chunk code is the specification's refusal, for a monitor. -/
theorem auditFieldWordCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index chunk : Nat) (f : AuditReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : auditFieldWordCode ctx reader st.declassificationAudit index chunk f = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.field index f chunk) =
      .error (auditEntryRefusal ctx reader st.declassificationAudit index fun j =>
        auditChunkRefusal
          (auditExportedChunkCount (st.declassificationAudit.entry j) f)) := by
  unfold auditFieldWordCode at h
  simp only [auditExportedChunkCount_eq index, auditExportedChunk_eq index] at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?, hIs, auditFieldChunkCount?_eq_code,
    auditEntryRefusal, auditChunkRefusal, auditExportedChunkCount_eq index]
  generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
    st.declassificationAudit.length index = v at h ⊢
  cases v with
  | zero => rfl
  | succ j =>
    dsimp only at h ⊢
    by_cases hn : auditChunkCountN (auditExportedFieldValue true index
      (st.declassificationAudit.entry j) f) = 0
    · simp only [hn, ↓reduceIte]
    · by_cases hc : chunk < auditChunkCountN (auditExportedFieldValue true index
          (st.declassificationAudit.entry j) f)
      · simp only [ne_eq, hn, not_false_eq_true, hc, and_self, ↓reduceIte] at h; cases h
      · simp only [hn, hc, ↓reduceIte]

/-- A refused designation byte-count code is the specification's refusal. -/
theorem auditBasisCountCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index : Nat)
    (h : auditBasisCountCode ctx reader st.declassificationAudit index = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.basisByteCount index) =
      .error (auditEntryRefusal ctx reader st.declassificationAudit index
        fun _ => .auditFieldTooLarge) := by
  unfold auditBasisCountCode at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?, auditEntryRefusal]
  generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
    st.declassificationAudit.length index = v at h ⊢
  cases v with
  | zero => rfl
  | succ j =>
    dsimp only at h ⊢
    simp only [auditBasisBytes_length]
    by_cases hn : (st.declassificationAudit.entry j).authorizationBasis.render.utf8ByteSize ≤
        maxAuditDesignationBytes
    · simp only [hn, ↓reduceIte] at h; cases h
    · simp only [hn, ↓reduceIte]

/-- A refused designation chunk code is the specification's refusal. -/
theorem auditBasisWordCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (index chunk : Nat)
    (h : auditBasisWordCode ctx reader st.declassificationAudit index chunk = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.basisChunk index chunk) =
      .error (auditEntryRefusal ctx reader st.declassificationAudit index fun j =>
        if (st.declassificationAudit.entry j).authorizationBasis.render.utf8ByteSize ≤
            maxAuditDesignationBytes then .invalidArgument auditReadChunkWord
        else .auditFieldTooLarge) := by
  unfold auditBasisWordCode at h
  simp only [auditReadWord, auditLogVisibleTo_getElem?, auditEntryRefusal]
  generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
    st.declassificationAudit.length index = v at h ⊢
  cases v with
  | zero => rfl
  | succ j =>
    dsimp only at h ⊢
    simp only [auditBasisBytes_length]
    by_cases hn : (st.declassificationAudit.entry j).authorizationBasis.render.utf8ByteSize ≤
        maxAuditDesignationBytes
    · by_cases hc : chunk < auditBasisChunkCount
          (st.declassificationAudit.entry j).authorizationBasis.render.utf8ByteSize
      · simp only [hn, hc, ↓reduceIte] at h; cases h
      · simp only [hn, hc, ↓reduceIte]
    · simp only [hn, ↓reduceIte]

/-- A refusal-ledger slot's code and refusal, read alike: on a present slot,
`f` and `k` of its refusal; otherwise `0` and `invalidArgument` of the index
word. -/
theorem refusalSlot_codeRefusal (rl : RefusalLedger) (slot : Nat)
    (f : DeclassificationRefusal → Nat) (k : DeclassificationRefusal → KernelError) :
    (∃ (hs : slot < refusalRingSize) (r : DeclassificationRefusal),
        rl.recent.get ⟨slot, hs⟩ = some r ∧ refusalSlotCode rl slot f = f r ∧
          refusalSlotRefusal rl slot k = k r) ∨
      ((∀ hs : slot < refusalRingSize, rl.recent.get ⟨slot, hs⟩ = none) ∧
        refusalSlotCode rl slot f = 0 ∧
          refusalSlotRefusal rl slot k = .invalidArgument auditReadIndexWord) := by
  unfold refusalSlotCode refusalSlotRefusal
  by_cases hs : slot < refusalRingSize
  · simp only [dif_pos hs]
    by_cases hOcc : (rl.slots.get ⟨slot, hs⟩).occupied = true
    · refine .inl ⟨hs, (rl.slots.get ⟨slot, hs⟩).toRefusal, ?_, ?_, ?_⟩
      · simp only [RefusalLedger.recent_get, RefusalSlot.view, hOcc, ↓reduceIte]
      · by_cases hN : (rl.slots.get ⟨slot, hs⟩).receiverNamed = true <;>
          simp [hOcc, hN, RefusalSlot.toRefusal, RefusalSlot.receiver?]
      · by_cases hN : (rl.slots.get ⟨slot, hs⟩).receiverNamed = true <;>
          simp [hOcc, hN, RefusalSlot.toRefusal, RefusalSlot.receiver?]
    · refine .inr ⟨fun hs' => ?_, ?_, ?_⟩
      · simp only [RefusalLedger.recent_get, RefusalSlot.view, hOcc, Bool.false_eq_true,
          ↓reduceIte]
      · simp only [hOcc, Bool.false_eq_true, ↓reduceIte]
      · simp only [hOcc, Bool.false_eq_true, ↓reduceIte]
  · exact .inr ⟨fun hs' => absurd hs' hs, by simp only [dif_neg hs],
      by simp only [dif_neg hs]⟩

/-- A scalar slot's code is the slot's code, for a reader `f` the receiver does
not move. -/
theorem refusalScalarSlotCode_eq_slotCode {rl : RefusalLedger} {slot : Nat}
    {f : DeclassificationRefusal → Nat}
    (hScalar : ∀ r : DeclassificationRefusal, f { r with refusedReceiver := none } = f r) :
    refusalScalarSlotCode rl slot f = refusalSlotCode rl slot f := by
  unfold refusalScalarSlotCode refusalSlotCode
  split
  · dsimp only
    split
    · split
      · rename_i hs _ _
        exact hScalar ((rl.slots.get ⟨slot, hs⟩).toRefusalWith
          (some (rl.slots.get ⟨slot, hs⟩).receiver))
      · rfl
    · rfl
  · rfl

/-- A ledger read of an empty or out-of-range slot is refused with
`invalidArgument` of the index word. -/
theorem refusalSlotRead_absent (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot : Nat)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (hNone : ∀ hs : slot < refusalRingSize, st.declassificationRefusals.recent.get ⟨slot, hs⟩ = none)
    (op : AuditReadOp)
    (hOp : op = .refusalSlotTags slot ∨ (∃ f, op = .refusalSlotFieldChunkCount slot f) ∨
      (∃ f chunk, op = .refusalSlotField slot f chunk) ∨ op = .refusalReceiverChunkCount slot ∨
      (∃ chunk, op = .refusalReceiverChunk slot chunk)) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st op =
      .error (.invalidArgument auditReadIndexWord) := by
  by_cases hs : slot < refusalRingSize
  · rcases hOp with rfl | ⟨f, rfl⟩ | ⟨f, chunk, rfl⟩ | rfl | ⟨chunk, rfl⟩ <;>
      simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq,
        hNone hs]
  · rcases hOp with rfl | ⟨f, rfl⟩ | ⟨f, chunk, rfl⟩ | rfl | ⟨chunk, rfl⟩ <;>
      simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_false]

/-- A refused ledger field-count code is the specification's refusal. -/
theorem refusalFieldCountCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot : Nat) (f : RefusalReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalScalarSlotCode st.declassificationRefusals slot
      (fun x => refusalFieldCountCode x f) = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalSlotFieldChunkCount slot f) =
      .error (refusalSlotRefusal st.declassificationRefusals slot fun _ => .auditFieldTooLarge) := by
  rw [refusalScalarSlotCode_eq_slotCode (fun _ => rfl)] at h
  rcases refusalSlot_codeRefusal st.declassificationRefusals slot
      (fun x => refusalFieldCountCode x f) (fun _ => .auditFieldTooLarge) with
    ⟨hs, r, hr, hc, hk⟩ | ⟨hNone, -, hk⟩
  · rw [hk]
    rw [hc] at h
    simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr,
      auditFieldChunkCount?_eq_code]
    unfold refusalFieldCountCode at h
    rw [refusalFieldCount_eq] at h
    by_cases hn : auditChunkCountN (refusalExportedFieldValue r f) = 0
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte] at h; cases h
  · rw [hk]
    exact refusalSlotRead_absent ctx m reader st slot hIs hNone _ (.inr (.inl ⟨f, rfl⟩))

/-- A refused ledger field-chunk code is the specification's refusal. -/
theorem refusalFieldWordCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot chunk : Nat) (f : RefusalReadField)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalScalarSlotCode st.declassificationRefusals slot
      (fun x => refusalFieldWordCode x f chunk) = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalSlotField slot f chunk) =
      .error (refusalSlotRefusal st.declassificationRefusals slot fun x =>
        auditChunkRefusal (refusalFieldCount x f)) := by
  rw [refusalScalarSlotCode_eq_slotCode (fun _ => rfl)] at h
  rcases refusalSlot_codeRefusal st.declassificationRefusals slot
      (fun x => refusalFieldWordCode x f chunk) (fun x => auditChunkRefusal (refusalFieldCount x f))
      with ⟨hs, r, hr, hc, hk⟩ | ⟨hNone, -, hk⟩
  · rw [hk]
    rw [hc] at h
    simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr,
      auditFieldChunkCount?_eq_code, auditChunkRefusal, refusalFieldCount_eq]
    unfold refusalFieldWordCode at h
    rw [refusalFieldCount_eq] at h
    by_cases hn : auditChunkCountN (refusalExportedFieldValue r f) = 0
    · simp only [hn, ↓reduceIte]
    · by_cases hlt : chunk < auditChunkCountN (refusalExportedFieldValue r f)
      · simp only [ne_eq, hn, not_false_eq_true, hlt, and_self, ↓reduceIte] at h; cases h
      · simp only [hn, hlt, ↓reduceIte]
  · rw [hk]
    exact refusalSlotRead_absent ctx m reader st slot hIs hNone _ (.inr (.inr (.inl ⟨f, chunk, rfl⟩)))

/-- A refused receiver chunk-count code is the specification's refusal. -/
theorem refusalReceiverCountCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot : Nat)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalSlotCode st.declassificationRefusals slot refusalReceiverCountCode = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalReceiverChunkCount slot) =
      .error (refusalSlotRefusal st.declassificationRefusals slot fun _ => .auditFieldTooLarge) := by
  rcases refusalSlot_codeRefusal st.declassificationRefusals slot
      refusalReceiverCountCode (fun _ => .auditFieldTooLarge) with
    ⟨hs, r, hr, hc, hk⟩ | ⟨hNone, -, hk⟩
  · rw [hk]
    rw [hc] at h
    simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr,
      auditFieldChunkCount?_eq_code]
    unfold refusalReceiverCountCode at h
    split at h
    · cases h
    · next rc hN =>
      simp only [hN]
      by_cases hn : auditChunkCountN rc.val = 0
      · simp only [hn, ↓reduceIte]
      · simp only [hn, ↓reduceIte] at h; cases h
  · rw [hk]
    exact refusalSlotRead_absent ctx m reader st slot hIs hNone _ (.inr (.inr (.inr (.inl rfl))))

/-- A refused receiver chunk code is the specification's refusal. -/
theorem refusalReceiverWordCode_refused (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (slot chunk : Nat)
    (hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true)
    (h : refusalSlotCode st.declassificationRefusals slot
      (fun x => refusalReceiverWordCode x chunk) = 0) :
    auditReadWord (liftLegacyContext ctx) (some m) reader st (.refusalReceiverChunk slot chunk) =
      .error (refusalSlotRefusal st.declassificationRefusals slot fun x =>
        match x.refusedReceiver with
        | none => .invalidArgument auditReadChunkWord
        | some receiver => auditChunkRefusal (auditChunkCountN receiver.val)) := by
  rcases refusalSlot_codeRefusal st.declassificationRefusals slot
      (fun x => refusalReceiverWordCode x chunk) (fun x =>
        match x.refusedReceiver with
        | none => .invalidArgument auditReadChunkWord
        | some receiver => auditChunkRefusal (auditChunkCountN receiver.val)) with
    ⟨hs, r, hr, hc, hk⟩ | ⟨hNone, -, hk⟩
  · rw [hk]
    rw [hc] at h
    simp only [auditReadWord, hIs, ↓reduceIte, hs, dite_true, RefusalLedger.slotView_eq, hr,
      auditFieldChunkCount?_eq_code]
    unfold refusalReceiverWordCode at h
    split at h
    · next hN => simp only [hN]
    · next rc hN =>
      simp only [hN, auditChunkRefusal]
      by_cases hn : auditChunkCountN rc.val = 0
      · simp only [hn, ↓reduceIte]
      · by_cases hlt : chunk < auditChunkCountN rc.val
        · simp only [ne_eq, hn, not_false_eq_true, hlt, and_self, ↓reduceIte] at h; cases h
        · simp only [hn, hlt, ↓reduceIte]
  · rw [hk]
    exact refusalSlotRead_absent ctx m reader st slot hIs hNone _
      (.inr (.inr (.inr (.inr ⟨chunk, rfl⟩))))

/-- **A refused read's refusal is the specification's**, for a reader the
clearance dominates: a read whose code is `0` is refused with
`auditReadFastRefusal`. -/
theorem auditReadFastRefusal_spec (ctx : LabelingContext) (m reader : SecurityDomain)
    (st : SystemState) (opcode index chunk : Nat)
    (hMon : DomainFlowPolicy.legacyLattice.canFlow m reader = true)
    (h : auditReadFastCode ctx reader st opcode index chunk = 0) :
    (match decodeAuditReadOp opcode index chunk with
     | none => (.error .invalidSyscallArgument : Except KernelError Nat)
     | some op => auditReadWord (liftLegacyContext ctx) (some m) reader st op) =
      .error (auditReadFastRefusal ctx reader st opcode index chunk) := by
  have hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m) reader = true := hMon
  unfold auditReadFastCode at h
  dsimp only at h
  match opcode, h with
  | 0, h => exact absurd h (Nat.succ_ne_zero _)
  | 1, h => exact auditFieldCountCode_refused ctx m reader st _ _ hIs h
  | 2, h => exact auditFieldCountCode_refused ctx m reader st _ _ hIs h
  | 3, h => exact auditFieldCountCode_refused ctx m reader st _ _ hIs h
  | 4, h => exact auditFieldCountCode_refused ctx m reader st _ _ hIs h
  | 5, h => exact auditFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 6, h => exact auditFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 7, h => exact auditFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 8, h => exact auditFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 9, h =>
    simp only [decodeAuditReadOp, auditReadWord, auditLogVisibleTo_getElem?, auditReadFastRefusal]
    generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
      st.declassificationAudit.length index = v at h ⊢
    cases v with
    | zero => rfl
    | succ j => cases h
  | 10, h => exact auditBasisCountCode_refused ctx m reader st _ h
  | 11, h => exact auditBasisWordCode_refused ctx m reader st _ _ h
  | 12, h => exact absurd h (Nat.succ_ne_zero _)
  | 13, h => exact absurd h (Nat.succ_ne_zero _)
  | 14, h =>
    rw [refusalTagsSlotCode_eq, refusalScalarSlotCode_eq_slotCode (fun _ => rfl)] at h
    rcases refusalSlot_codeRefusal st.declassificationRefusals index
        (fun x => refusalTagsWord x + 1) (fun _ => .invalidArgument auditReadIndexWord) with
      ⟨hs, r, hr, hc, hk⟩ | ⟨hNone, hc, hk⟩
    · rw [hc] at h; cases h
    · exact refusalSlotRead_absent ctx m reader st index hIs hNone _ (.inl rfl)
  | 15, h => exact refusalFieldCountCode_refused ctx m reader st _ _ hIs h
  | 16, h => exact refusalFieldCountCode_refused ctx m reader st _ _ hIs h
  | 17, h => exact refusalFieldCountCode_refused ctx m reader st _ _ hIs h
  | 18, h => exact refusalFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 19, h => exact refusalFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 20, h => exact refusalFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 21, h => exact auditFieldCountCode_refused ctx m reader st _ _ hIs h
  | 22, h => exact auditFieldCountCode_refused ctx m reader st _ _ hIs h
  | 23, h => exact auditFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 24, h => exact auditFieldWordCode_refused ctx m reader st _ _ _ hIs h
  | 25, h => exact refusalReceiverCountCode_refused ctx m reader st _ hIs h
  | 26, h => exact refusalReceiverWordCode_refused ctx m reader st _ _ hIs h
  | 27, h =>
    simp only [decodeAuditReadOp, auditReadWord, auditLogVisibleTo_getElem?, auditReadFastRefusal]
    unfold auditChainCode at h
    generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
      st.declassificationAudit.length index = a at h ⊢
    generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
      st.declassificationAudit.length (index - 1) = b at h ⊢
    by_cases hi : index = 0 <;> cases a <;> cases b <;> simp_all
  | 28, h =>
    simp only [decodeAuditReadOp, auditReadWord, auditLogVisibleTo_getElem?, auditReadFastRefusal]
    by_cases hc : chunk < index
    · simp only [hc, ↓reduceIte] at h ⊢
      unfold auditChainCode at h
      generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
        st.declassificationAudit.length index = a at h ⊢
      generalize auditWindowFindVisible ctx reader st.declassificationAudit 0
        st.declassificationAudit.length chunk = b at h ⊢
      cases a <;> cases b <;> simp_all
    · simp only [hc, ↓reduceIte]
  | 29, h =>
    simp only [decodeAuditReadOp, auditReadWord, hIs, ↓reduceIte,
      SystemState.declassificationAuditEpoch, auditLogVisibleTo_getElem?, auditReadFastRefusal]
    by_cases hc : chunk < st.declassificationAudit.epoch
    · simp only [hc, ↓reduceIte] at h ⊢
      split at h
      · next hF => simp only
      · cases h
    · simp only [hc, ↓reduceIte]
  | n + 30, _ =>
    simp only [decodeAuditReadOp_none (Nat.le_add_left 30 n),
      auditReadFastRefusal_of_ge (Nat.le_add_left 30 n)]

/-! ### The read in words

The compiled read: every index, chunk and value is a machine word, so no
number past a word is formed and none is looked at.  Each code below answers
the word's number exactly as the number codes above do, which is how the read
reaches the specification (`auditReadWordCode_eq`, `auditReadWordRefusal_eq`). -/

/-- Where the `k`th entry visible to `reader` among the `n` from position `i`
stands, in words: `0` when there is none, `j + 1` when it is the entry at
position `j` (`auditWindowFindWord_toNat`). -/
def auditWindowFindWord (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing)
    (i n k : UInt64) : UInt64 :=
  if h : n = 0 then 0
  else if auditEntryVisibleLegacy ctx reader (r.entryAt i) then
    (if k = 0 then i + 1 else auditWindowFindWord ctx reader r (i + 1) (n - 1) (k - 1))
  else auditWindowFindWord ctx reader r (i + 1) (n - 1) k
  termination_by n.toNat
  decreasing_by
    all_goals
      have := wordCount_pred h
      omega

theorem auditWindowFindWord_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (i n k : UInt64) (hB : i.toNat + n.toNat < 2 ^ 64) :
    (auditWindowFindWord ctx reader r i n k).toNat =
      auditWindowFindVisible ctx reader r i.toNat n.toNat k.toNat := by
  unfold auditWindowFindWord
  by_cases h : n = 0
  · subst h; rfl
  · rw [dif_neg h, ← wordCount_pred h, AuditRing.entryAt_eq]
    unfold auditWindowFindVisible
    split
    · by_cases hk : k = 0
      · subst hk
        exact wordPosition_succ h hB
      · have hk' : ¬ k.toNat = 0 := fun h' => hk (UInt64.toNat_inj.mp h')
        rw [if_neg hk, if_neg hk',
          auditWindowFindWord_toNat ctx reader r (i + 1) (n - 1) (k - 1) (wordWindow_rest h hB),
          wordPosition_succ h hB, ← wordCount_pred hk, Nat.add_sub_cancel]
    · rw [auditWindowFindWord_toNat ctx reader r (i + 1) (n - 1) k (wordWindow_rest h hB),
        wordPosition_succ h hB]
  termination_by n.toNat
  decreasing_by
    all_goals
      have := wordCount_pred h
      omega

/-- The trail's `k`th visible entry, found in words. -/
@[inline] def auditTrailFindWord (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing)
    (k : UInt64) : UInt64 :=
  auditWindowFindWord ctx reader r 0 r.lengthWord k

/-- The word find answers `0` where the number find does, and otherwise names
the entry one below it. -/
theorem auditTrailFindWord_cases (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (k : UInt64) :
    (auditTrailFindWord ctx reader r k = 0 ∧
      auditWindowFindVisible ctx reader r 0 r.length k.toNat = 0) ∨
    (¬ auditTrailFindWord ctx reader r k = 0 ∧
      auditWindowFindVisible ctx reader r 0 r.length k.toNat =
        (auditTrailFindWord ctx reader r k - 1).toNat + 1) := by
  have hN : (auditTrailFindWord ctx reader r k).toNat =
      auditWindowFindVisible ctx reader r 0 r.length k.toNat :=
    auditWindowFindWord_toNat ctx reader r 0 r.lengthWord k (by simpa using r.lengthWord.toNat_lt)
  by_cases h : auditTrailFindWord ctx reader r k = 0
  · exact .inl ⟨h, by rw [← hN, h]; rfl⟩
  · exact .inr ⟨h, by rw [← hN, wordCount_pred h]⟩

/-- How many of the `n` entries from position `i` are visible to `reader`, added
to `acc`, in words (`auditWindowCountWord_toNat`). -/
def auditWindowCountWord (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing)
    (i n acc : UInt64) : UInt64 :=
  if h : n = 0 then acc
  else auditWindowCountWord ctx reader r (i + 1) (n - 1)
    (if auditEntryVisibleLegacy ctx reader (r.entryAt i) then acc + 1 else acc)
  termination_by n.toNat
  decreasing_by
    have := wordCount_pred h
    omega

theorem auditWindowCountWord_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (i n acc : UInt64) (hB : i.toNat + n.toNat < 2 ^ 64)
    (hA : acc.toNat + n.toNat < 2 ^ 64) :
    (auditWindowCountWord ctx reader r i n acc).toNat =
      auditWindowVisibleCount ctx reader r i.toNat n.toNat acc.toNat := by
  unfold auditWindowCountWord
  by_cases h : n = 0
  · subst h; rfl
  · have hP := wordCount_pred h
    have hS := wordPosition_succ h hA
    rw [dif_neg h, ← wordCount_pred h, AuditRing.entryAt_eq]
    unfold auditWindowVisibleCount
    split
    · rw [auditWindowCountWord_toNat ctx reader r (i + 1) (n - 1) (acc + 1)
        (wordWindow_rest h hB) (wordWindow_rest h hA), wordPosition_succ h hB, hS]
    · rw [auditWindowCountWord_toNat ctx reader r (i + 1) (n - 1) acc
        (wordWindow_rest h hB) (by omega), wordPosition_succ h hB]
  termination_by n.toNat
  decreasing_by
    all_goals
      have := wordCount_pred h
      omega

/-- The count of a walk is at most the walk. -/
theorem auditWindowVisibleCount_le (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (n i acc : Nat) :
    auditWindowVisibleCount ctx reader r i n acc ≤ acc + n := by
  rw [auditWindowVisibleCount_eq]
  have := List.length_filter_le (auditEntryVisibleLegacy ctx reader) (r.window i n)
  simp only [AuditRing.window, List.length_map, List.length_range] at this
  simp only [AuditRing.window]
  omega

/-- A word's chunk count as a code: a word never needs more than two chunks. -/
@[inline] def wordChunkCountCode (v : UInt64) : UInt64 := if v < 4294967296 then 2 else 3

/-- A word's chunk `c` as a code: `0` past the last chunk. -/
@[inline] def wordChunkCode (v c : UInt64) : UInt64 :=
  if c = 0 then (v &&& 0xffffffff) + 1
  else if c = 1 then (if v < 4294967296 then 0 else (v >>> 32) + 1)
  else 0

theorem auditChunkCountN_word (v : UInt64) :
    auditChunkCountN v.toNat = if v < 4294967296 then 1 else 2 := by
  unfold auditChunkCountN
  rw [if_pos v.toNat_lt]
  simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]

theorem wordChunkCountCode_toNat (v : UInt64) :
    (wordChunkCountCode v).toNat = auditChunkCountN v.toNat + 1 := by
  rw [auditChunkCountN_word]
  unfold wordChunkCountCode
  split <;> rfl

/-- The low half of a word is the word's remainder by `2 ^ 32`. -/
theorem wordLowHalf_toNat (v : UInt64) :
    ((v &&& 0xffffffff) + 1).toNat = (v &&& 0xffffffff).toNat + 1 := by
  have h : (v &&& 0xffffffff).toNat ≤ 0xffffffff := by
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem wordHighHalf_toNat (v : UInt64) :
    ((v >>> 32) + 1).toNat = (v >>> 32).toNat + 1 := by
  have h : (v >>> 32).toNat < 4294967296 := by
    rw [UInt64.toNat_shiftRight]
    show v.toNat >>> 32 < _
    rw [Nat.shiftRight_eq_div_pow]
    have := v.toNat_lt
    omega
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem wordChunkCode_toNat (v c : UInt64) :
    (wordChunkCode v c).toNat =
      if auditChunkCountN v.toNat ≠ 0 ∧ c.toNat < auditChunkCountN v.toNat then
        auditFieldChunkCode v.toNat c.toNat + 1 else 0 := by
  rw [auditChunkCountN_word]
  unfold wordChunkCode auditFieldChunkCode
  rw [if_pos v.toNat_lt]
  simp only [Nat.toUInt64_eq, UInt64.ofNat_toNat]
  by_cases h0 : c = 0
  · subst h0
    rw [if_pos rfl, wordLowHalf_toNat]
    split <;> simp
  · have h0' : ¬ c.toNat = 0 := fun h => h0 (UInt64.toNat_inj.mp h)
    rw [if_neg h0]
    by_cases h1 : c = 1
    · subst h1
      rw [if_pos rfl]
      split
      · simp
      · rw [wordHighHalf_toNat]; simp
    · have h1' : ¬ c.toNat = 1 := fun h => h1 (UInt64.toNat_inj.mp h)
      rw [if_neg h1, if_neg]
      · rfl
      · split <;> omega

/-- A field's chunk count off the `index`th visible entry, in words. -/
@[inline] def auditFieldCountWordCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : UInt64) (f : AuditReadField) : UInt64 :=
  let p := auditTrailFindWord ctx reader r index
  if p = 0 then 0 else wordChunkCountCode (auditExportedWord (r.entryAt (p - 1)) f)

theorem auditFieldCountWordCode_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : UInt64) (f : AuditReadField) :
    (auditFieldCountWordCode ctx reader r index f).toNat =
      auditFieldCountCode ctx reader r index.toNat f := by
  unfold auditFieldCountWordCode auditFieldCountCode
  rcases auditTrailFindWord_cases ctx reader r index with ⟨h, hF⟩ | ⟨h, hF⟩
  · simp only [h, hF, ↓reduceIte]; rfl
  · simp only [h, hF, ↓reduceIte, AuditRing.entryAt_eq, wordChunkCountCode_toNat,
      auditExportedChunkCount_eq index.toNat, auditExportedFieldValue_eq_word]
    rw [if_neg]
    rw [auditChunkCountN_word]; split <;> omega

/-- A field's chunk off the `index`th visible entry, in words. -/
@[inline] def auditFieldChunkWordCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index chunk : UInt64) (f : AuditReadField) : UInt64 :=
  let p := auditTrailFindWord ctx reader r index
  if p = 0 then 0 else wordChunkCode (auditExportedWord (r.entryAt (p - 1)) f) chunk

theorem auditFieldChunkWordCode_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index chunk : UInt64) (f : AuditReadField) :
    (auditFieldChunkWordCode ctx reader r index chunk f).toNat =
      auditFieldWordCode ctx reader r index.toNat chunk.toNat f := by
  unfold auditFieldChunkWordCode auditFieldWordCode
  rcases auditTrailFindWord_cases ctx reader r index with ⟨h, hF⟩ | ⟨h, hF⟩
  · simp only [h, hF, ↓reduceIte]; rfl
  · simp only [h, hF, ↓reduceIte, AuditRing.entryAt_eq, wordChunkCode_toNat,
      auditExportedChunkCount_eq index.toNat, auditExportedChunk_eq index.toNat,
      auditExportedFieldValue_eq_word]

/-- An entry's core and trust, packed in words, as a code. -/
@[inline] def auditCoreAndTrustCode (e : DeclassificationEvent) : UInt64 :=
  UInt64.ofNat e.originatingCore.val +
    (if e.authorizationBasis.kernelVerifiable then 4294967296 else 0) + 1

theorem auditCoreAndTrustCode_toNat (e : DeclassificationEvent) :
    (auditCoreAndTrustCode e).toNat = auditCoreAndTrustWord e + 1 := by
  have h := auditCoreAndTrustWord_core_fits e
  unfold auditCoreAndTrustCode auditCoreAndTrustWord
  simp only [show auditFieldChunkModulus = 4294967296 from rfl] at h ⊢
  split <;>
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat] <;> omega

/-- Byte `i` of a string's UTF-8 encoding, `0` past its end, at a word position
below `2 ^ 32` (`auditBasisByteWord_toNat`). -/
@[inline] def auditBasisByteWord (s : String) (i : UInt64) : UInt64 :=
  if h : i.toUInt32.toNat < s.utf8ByteSize then (s.getUTF8Byte ⟨i.toUInt32.toNat⟩ h).toUInt64
  else 0

theorem auditBasisByteWord_toNat (s : String) (i : UInt64) (hi : i.toNat < 4294967296) :
    (auditBasisByteWord s i).toNat = auditBasisByteAt s i.toNat := by
  have h : i.toUInt32.toNat = i.toNat := by
    rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt hi
  unfold auditBasisByteWord auditBasisByteAt
  simp only [h]
  split
  · exact UInt8.toNat_toUInt64 _
  · rfl

theorem auditBasisByteAt_lt (s : String) (i : Nat) : auditBasisByteAt s i < 256 := by
  unfold auditBasisByteAt
  split
  · exact UInt8.toNat_lt_size _
  · decide

/-- A designation's chunk `c`, four bytes little-endian, in words, as a code. -/
@[inline] def auditBasisChunkWordCode (s : String) (c : UInt64) : UInt64 :=
  let p := 4 * c
  auditBasisByteWord s p + 256 * auditBasisByteWord s (p + 1)
    + 65536 * auditBasisByteWord s (p + 2) + 16777216 * auditBasisByteWord s (p + 3) + 1

theorem auditBasisChunkWordCode_toNat (s : String) (c : UInt64) (hc : c.toNat < 64) :
    (auditBasisChunkWordCode s c).toNat = auditBasisChunkCode s c.toNat + 1 := by
  have h0 : (4 * c).toNat = 4 * c.toNat := by
    rw [UInt64.toNat_mul, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h1 : (4 * c + 1).toNat = 4 * c.toNat + 1 := by
    rw [UInt64.toNat_add, h0, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have h2 : (4 * c + 2).toNat = 4 * c.toNat + 2 := by
    rw [UInt64.toNat_add, h0, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h3 : (4 * c + 3).toNat = 4 * c.toNat + 3 := by
    rw [UInt64.toNat_add, h0, show (3 : UInt64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)]
  have b0 := auditBasisByteAt_lt s (4 * c.toNat)
  have b1 := auditBasisByteAt_lt s (4 * c.toNat + 1)
  have b2 := auditBasisByteAt_lt s (4 * c.toNat + 2)
  have b3 := auditBasisByteAt_lt s (4 * c.toNat + 3)
  unfold auditBasisChunkWordCode auditBasisChunkCode
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
  rw [auditBasisByteWord_toNat s _ (by omega), auditBasisByteWord_toNat s _ (by omega),
    auditBasisByteWord_toNat s _ (by omega), auditBasisByteWord_toNat s _ (by omega),
    h0, h1, h2, h3]
  omega

/-- An entry's designation byte count, in words. -/
@[inline] def auditBasisCountWordCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : UInt64) : UInt64 :=
  let p := auditTrailFindWord ctx reader r index
  if p = 0 then 0
  else
    let n := (r.entryAt (p - 1)).authorizationBasis.render.utf8ByteSize
    if n ≤ maxAuditDesignationBytes then UInt64.ofNat n + 1 else 0

theorem auditBasisCountWordCode_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : UInt64) :
    (auditBasisCountWordCode ctx reader r index).toNat =
      auditBasisCountCode ctx reader r index.toNat := by
  unfold auditBasisCountWordCode auditBasisCountCode
  rcases auditTrailFindWord_cases ctx reader r index with ⟨h, hF⟩ | ⟨h, hF⟩
  · simp only [h, hF, ↓reduceIte]; rfl
  · simp only [h, hF, ↓reduceIte, AuditRing.entryAt_eq]
    split
    · next hn =>
      unfold maxAuditDesignationBytes at hn
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
      omega
    · rfl

/-- An entry's designation chunk, in words. -/
@[inline] def auditBasisWordWordCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index chunk : UInt64) : UInt64 :=
  let p := auditTrailFindWord ctx reader r index
  if p = 0 then 0
  else
    let s := (r.entryAt (p - 1)).authorizationBasis.render
    let n := s.utf8ByteSize
    if n ≤ maxAuditDesignationBytes then
      (if chunk < (UInt64.ofNat n + 3) >>> 2 then auditBasisChunkWordCode s chunk else 0)
    else 0

theorem auditBasisWordWordCode_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index chunk : UInt64) :
    (auditBasisWordWordCode ctx reader r index chunk).toNat =
      auditBasisWordCode ctx reader r index.toNat chunk.toNat := by
  unfold auditBasisWordWordCode auditBasisWordCode
  rcases auditTrailFindWord_cases ctx reader r index with ⟨h, hF⟩ | ⟨h, hF⟩
  · simp only [h, hF, ↓reduceIte]; rfl
  · simp only [h, hF, ↓reduceIte, AuditRing.entryAt_eq]
    generalize (r.entry (auditTrailFindWord ctx reader r index - 1).toNat).authorizationBasis.render
      = s
    split
    · next hn =>
      unfold maxAuditDesignationBytes at hn
      have hC : ((UInt64.ofNat s.utf8ByteSize + 3) >>> 2).toNat =
          auditBasisChunkCount s.utf8ByteSize := by
        rw [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_ofNat']
        show ((s.utf8ByteSize % 2 ^ 64 + 3) % 2 ^ 64) >>> 2 = _
        rw [Nat.shiftRight_eq_div_pow]
        unfold auditBasisChunkCount
        omega
      have hC' : auditBasisChunkCount s.utf8ByteSize ≤ 64 := by
        unfold auditBasisChunkCount; omega
      simp only [UInt64.lt_iff_toNat_lt, hC]
      split
      · next hc => exact auditBasisChunkWordCode_toNat s chunk (by omega)
      · rfl
    · rfl

/-- A refusal-ledger slot's code in words: `0` for a slot out of range or empty,
else `f` of the slot's words. -/
@[inline] def refusalSlotWordCode (rl : RefusalLedger) (slot : UInt64)
    (f : RefusalSlot → UInt64) : UInt64 :=
  if h : slot < 32 then
    let s := rl.slots.get ⟨slot.toUInt32.toNat, by
      have := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt64.toNat_toUInt32]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this⟩
    if s.occupied then f s else 0
  else 0

/-- A slot in range read by its word is the slot read by its number. -/
theorem refusalSlot_word (rl : RefusalLedger) {slot : UInt64} (h : slot.toNat < refusalRingSize)
    (h' : slot.toUInt32.toNat < refusalRingSize) :
    rl.slots.get ⟨slot.toUInt32.toNat, h'⟩ = rl.slots.get ⟨slot.toNat, h⟩ := by
  congr 2
  rw [UInt64.toNat_toUInt32]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem refusalSlotWordCode_scalar (rl : RefusalLedger) (slot : UInt64)
    (f : RefusalSlot → UInt64) (g : DeclassificationRefusal → Nat)
    (hfg : ∀ s : RefusalSlot, (f s).toNat = g (s.toRefusalWith none)) :
    (refusalSlotWordCode rl slot f).toNat = refusalScalarSlotCode rl slot.toNat g := by
  unfold refusalSlotWordCode refusalScalarSlotCode
  by_cases h : slot < 32
  · have hN : slot.toNat < refusalRingSize := UInt64.lt_iff_toNat_lt.mp h
    simp only [h, hN, ↓reduceDIte, refusalSlot_word rl hN]
    split
    · exact hfg _
    · rfl
  · have hN : ¬ slot.toNat < refusalRingSize := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h')
    simp only [h, hN, ↓reduceDIte]; rfl

theorem refusalSlotWordCode_toNat (rl : RefusalLedger) (slot : UInt64)
    (f : RefusalSlot → UInt64) (g : DeclassificationRefusal → Nat)
    (hfg : ∀ s : RefusalSlot, (f s).toNat =
      if s.receiverNamed then g (s.toRefusalWith (some s.receiver)) else g (s.toRefusalWith none)) :
    (refusalSlotWordCode rl slot f).toNat = refusalSlotCode rl slot.toNat g := by
  unfold refusalSlotWordCode refusalSlotCode
  by_cases h : slot < 32
  · have hN : slot.toNat < refusalRingSize := UInt64.lt_iff_toNat_lt.mp h
    simp only [h, hN, ↓reduceDIte, refusalSlot_word rl hN]
    split
    · exact hfg _
    · rfl
  · have hN : ¬ slot.toNat < refusalRingSize := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h')
    simp only [h, hN, ↓reduceDIte]; rfl

/-- A refusal field's word. -/
@[inline] def refusalSlotFieldWord (s : RefusalSlot) (f : RefusalReadField) : UInt64 :=
  match f with
  | .subject => s.subject.word
  | .subjectDomain => s.subjectDomain.word
  | .requestedTarget => s.requestedTarget.word

theorem refusalSlotFieldWord_eq (s : RefusalSlot) (rc : Option SeLe4n.ThreadId)
    (f : RefusalReadField) :
    refusalExportedFieldValue (s.toRefusalWith rc) f = (refusalSlotFieldWord s f).toNat := by
  cases f <;> rfl

theorem refusalFieldCountWord_toNat (s : RefusalSlot) (f : RefusalReadField) :
    (wordChunkCountCode (refusalSlotFieldWord s f)).toNat =
      refusalFieldCountCode (s.toRefusalWith none) f := by
  unfold refusalFieldCountCode
  rw [refusalFieldCount_eq, refusalSlotFieldWord_eq, wordChunkCountCode_toNat]
  dsimp only
  rw [if_neg]
  rw [auditChunkCountN_word]; split <;> omega

theorem refusalFieldChunkWord_toNat (s : RefusalSlot) (f : RefusalReadField) (chunk : UInt64) :
    (wordChunkCode (refusalSlotFieldWord s f) chunk).toNat =
      refusalFieldWordCode (s.toRefusalWith none) f chunk.toNat := by
  unfold refusalFieldWordCode
  rw [refusalFieldCount_eq, refusalFieldChunk_eq, refusalSlotFieldWord_eq, wordChunkCode_toNat]

/-- A refusal slot's three tags, packed in words, as a code. -/
@[inline] def refusalTagsWordCode (s : RefusalSlot) : UInt64 :=
  UInt64.ofNat s.originatingCore.val + 256 * (UInt64.ofNat s.syscall.toNat +
    256 * UInt64.ofNat (KernelError.discriminantOfCode s.reasonCode)) + 1

theorem refusalTagsWordCode_toNat (s : RefusalSlot) :
    (refusalTagsWordCode s).toNat = refusalTagsWord (s.toRefusalWith none) + 1 := by
  have hC := refusalTagSlots_bounds_core s.originatingCore
  have hS := refusalTagSlots_bounds_syscall s.syscall
  have hD : KernelError.discriminantOfCode s.reasonCode < 63 := by
    rw [← KernelError.toDiscriminant_ofPayloadWords s.reasonCode 0 0 0 0 0]
    exact KernelError.toDiscriminant_lt _
  unfold refusalTagsWordCode
  simp only [refusalTagsWord, RefusalSlot.toRefusalWith, RefusalSlot.reason,
    KernelError.toDiscriminant_ofPayloadWords]
  unfold refusalTagSlots at *
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]
  omega

/-- A refusal's receiver chunk count, in words. -/
@[inline] def refusalReceiverCountWordCode (s : RefusalSlot) : UInt64 :=
  if s.receiverNamed then wordChunkCountCode s.receiver.word else 1

theorem refusalReceiverCountWordCode_toNat (s : RefusalSlot) :
    (refusalReceiverCountWordCode s).toNat =
      if s.receiverNamed then refusalReceiverCountCode (s.toRefusalWith (some s.receiver))
      else refusalReceiverCountCode (s.toRefusalWith none) := by
  unfold refusalReceiverCountWordCode
  split
  · rw [wordChunkCountCode_toNat]
    show _ = if auditChunkCountN s.receiver.word.toNat = 0 then 0 else _
    rw [if_neg]
    · rfl
    · rw [auditChunkCountN_word]; split <;> omega
  · rfl

/-- A refusal's receiver chunk, in words. -/
@[inline] def refusalReceiverChunkWordCode (s : RefusalSlot) (chunk : UInt64) : UInt64 :=
  if s.receiverNamed then wordChunkCode s.receiver.word chunk else 0

theorem refusalReceiverChunkWordCode_toNat (s : RefusalSlot) (chunk : UInt64) :
    (refusalReceiverChunkWordCode s chunk).toNat =
      if s.receiverNamed then
        refusalReceiverWordCode (s.toRefusalWith (some s.receiver)) chunk.toNat
      else refusalReceiverWordCode (s.toRefusalWith none) chunk.toNat := by
  unfold refusalReceiverChunkWordCode
  split
  · exact wordChunkCode_toNat _ _
  · rfl

/-- Whether the taint the words name carries the number of word `x`, compared
on the word (`taintWordsContainsWord_eq`). -/
@[inline] def taintWordsContainsWord (w : TaintWords) (x : UInt64) : Bool :=
  if w.canonicalCode then
    w.saturated ||
      ((decide (0 < w.count) && w.tag0 == x) ||
      (decide (1 < w.count) && w.tag1 == x) ||
      (decide (2 < w.count) && w.tag2 == x) ||
      (decide (3 < w.count) && w.tag3 == x) ||
      (decide (4 < w.count) && w.tag4 == x) ||
      (decide (5 < w.count) && w.tag5 == x) ||
      (decide (6 < w.count) && w.tag6 == x) ||
      (decide (7 < w.count) && w.tag7 == x))
  else true

theorem taintWordsContainsWord_eq (w : TaintWords) (x : UInt64) :
    taintWordsContainsWord w x = w.containsCode x.toNat := by
  have hN : ∀ y : UInt64, TaintWords.wordNamesNat y x.toNat = (y == x) := fun y => by
    unfold TaintWords.wordNamesNat
    simp only [x.toNat_lt, decide_true, Bool.true_and, UInt64.ofNat_toNat]
  unfold taintWordsContainsWord TaintWords.containsCode TaintWords.memCode
  simp only [hN]

/-- A causality verdict over two visible entries, in words: the later entry's
snapshot words read for the earlier entry's stamp. -/
@[inline] def auditChainWordCode (ctx : LabelingContext) (reader : SecurityDomain) (r : AuditRing)
    (later earlier : UInt64) : UInt64 :=
  let p := auditTrailFindWord ctx reader r later
  if p = 0 then 0
  else
    let q := auditTrailFindWord ctx reader r earlier
    if q = 0 then 0
    else if taintWordsContainsWord (r.entryAt (p - 1)).predecessorWords (r.entryAt (q - 1)).stamp
      then 2 else 1

theorem auditChainWordCode_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (later earlier : UInt64) :
    (auditChainWordCode ctx reader r later earlier).toNat =
      auditChainCode ctx reader r later.toNat earlier.toNat := by
  unfold auditChainWordCode auditChainCode
  rcases auditTrailFindWord_cases ctx reader r later with ⟨h, hF⟩ | ⟨h, hF⟩
  · simp only [h, hF, ↓reduceIte]; rfl
  · rcases auditTrailFindWord_cases ctx reader r earlier with ⟨h', hF'⟩ | ⟨h', hF'⟩
    · simp only [h, h', hF, hF', ↓reduceIte]; rfl
    · simp only [h, h', hF, hF', ↓reduceIte, AuditRing.entryAt_eq, taintWordsContainsWord_eq,
        auditEventNamesCode, DeclassificationEvent.timestamp]
      split <;> rfl

/-- The trail's status word in words, as a code: the visible count beside the
drained count, `0` when the drained count is too wide for its field. -/
@[inline] def auditStatusWordCode (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) : UInt64 :=
  if r.epochWord < 36028797018963968 then
    auditWindowCountWord ctx reader r 0 r.lengthWord 0 + r.epochWord * 512 + 1
  else 0

/-- **A monitor's audit read, in words**, as a code: `w + 1` for the word `w`
the specification returns, `0` for a read it refuses.  The refusal ledger's
status word is computed apart (`refusalStatusWordAt`): it can fill the word, so
it has no code. -/
def auditReadWordCode (ctx : LabelingContext) (reader : SecurityDomain) (st : SystemState)
    (opcode : Nat) (index chunk : UInt64) : UInt64 :=
  let r := st.declassificationAudit
  let rl := st.declassificationRefusals
  match opcode with
  | 0 => auditStatusWordCode ctx reader r
  | 1 => auditFieldCountWordCode ctx reader r index .srcDomain
  | 2 => auditFieldCountWordCode ctx reader r index .dstDomain
  | 3 => auditFieldCountWordCode ctx reader r index .targetObject
  | 4 => auditFieldCountWordCode ctx reader r index .timestamp
  | 5 => auditFieldChunkWordCode ctx reader r index chunk .srcDomain
  | 6 => auditFieldChunkWordCode ctx reader r index chunk .dstDomain
  | 7 => auditFieldChunkWordCode ctx reader r index chunk .targetObject
  | 8 => auditFieldChunkWordCode ctx reader r index chunk .timestamp
  | 9 =>
    let p := auditTrailFindWord ctx reader r index
    if p = 0 then 0 else auditCoreAndTrustCode (r.entryAt (p - 1))
  | 10 => auditBasisCountWordCode ctx reader r index
  | 11 => auditBasisWordWordCode ctx reader r index chunk
  | 13 => UInt64.ofNat rl.attemptCount.val + 65536 * UInt64.ofNat rl.droppedCount.val + 1
  | 14 => refusalSlotWordCode rl index refusalTagsWordCode
  | 15 => refusalSlotWordCode rl index fun s => wordChunkCountCode (refusalSlotFieldWord s .subject)
  | 16 => refusalSlotWordCode rl index fun s =>
      wordChunkCountCode (refusalSlotFieldWord s .subjectDomain)
  | 17 => refusalSlotWordCode rl index fun s =>
      wordChunkCountCode (refusalSlotFieldWord s .requestedTarget)
  | 18 => refusalSlotWordCode rl index fun s =>
      wordChunkCode (refusalSlotFieldWord s .subject) chunk
  | 19 => refusalSlotWordCode rl index fun s =>
      wordChunkCode (refusalSlotFieldWord s .subjectDomain) chunk
  | 20 => refusalSlotWordCode rl index fun s =>
      wordChunkCode (refusalSlotFieldWord s .requestedTarget) chunk
  | 21 => auditFieldCountWordCode ctx reader r index .actorSubject
  | 22 => auditFieldCountWordCode ctx reader r index .actorDomain
  | 23 => auditFieldChunkWordCode ctx reader r index chunk .actorSubject
  | 24 => auditFieldChunkWordCode ctx reader r index chunk .actorDomain
  | 25 => refusalSlotWordCode rl index refusalReceiverCountWordCode
  | 26 => refusalSlotWordCode rl index fun s => refusalReceiverChunkWordCode s chunk
  | 27 => if index = 0 then 0 else auditChainWordCode ctx reader r index (index - 1)
  | 28 => if chunk < index then auditChainWordCode ctx reader r index chunk else 0
  | 29 =>
    if chunk < r.epochWord then
      let p := auditTrailFindWord ctx reader r index
      if p = 0 then 0
      else if taintWordsContainsWord (r.entryAt (p - 1)).predecessorWords chunk then 2 else 1
    else 0
  | _ => 0

/-- **The word read is the number read**: the word code's number is the number
code, for every opcode but the two status words; the trail's status is `0` just
when its word is too wide, and the ledger's is computed apart. -/
theorem auditReadWordCode_eq (ctx : LabelingContext) (reader : SecurityDomain)
    (st : SystemState) (opcode : Nat) (h0 : opcode ≠ 0) (hTwelve : opcode ≠ 12)
    (index chunk : UInt64) :
    (auditReadWordCode ctx reader st opcode index chunk).toNat =
      auditReadFastCode ctx reader st opcode index.toNat chunk.toNat := by
  unfold auditReadWordCode auditReadFastCode
  match opcode, h0, hTwelve with
  | 0, h, _ => exact absurd rfl h
  | 12, _, h => exact absurd rfl h
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 21, _, _ | 22, _, _ =>
    exact auditFieldCountWordCode_toNat ..
  | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 23, _, _ | 24, _, _ =>
    exact auditFieldChunkWordCode_toNat ..
  | 9, _, _ =>
    dsimp only
    rcases auditTrailFindWord_cases ctx reader st.declassificationAudit index with
      ⟨h, hF⟩ | ⟨h, hF⟩
    · simp only [h, hF, ↓reduceIte]; rfl
    · simp only [h, hF, ↓reduceIte, AuditRing.entryAt_eq, auditCoreAndTrustCode_toNat]
  | 10, _, _ => exact auditBasisCountWordCode_toNat ..
  | 11, _, _ => exact auditBasisWordWordCode_toNat ..
  | 13, _, _ =>
    have hA := st.declassificationRefusals.attemptCount.isLt
    have hD := st.declassificationRefusals.droppedCount.isLt
    simp only [refusalCountersWord, show maxRefusalCount = 65535 from rfl] at hA hD ⊢
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]
    omega
  | 14, _, _ =>
    dsimp only
    rw [refusalTagsSlotCode_eq]
    exact refusalSlotWordCode_scalar _ _ _ _ refusalTagsWordCode_toNat
  | 15, _, _ | 16, _, _ | 17, _, _ =>
    exact refusalSlotWordCode_scalar _ _ _ _ fun s => refusalFieldCountWord_toNat s _
  | 18, _, _ | 19, _, _ | 20, _, _ =>
    exact refusalSlotWordCode_scalar _ _ _ _ fun s => refusalFieldChunkWord_toNat s _ _
  | 25, _, _ =>
    exact refusalSlotWordCode_toNat _ _ _ _ refusalReceiverCountWordCode_toNat
  | 26, _, _ =>
    exact refusalSlotWordCode_toNat _ _ _ (fun x => refusalReceiverWordCode x chunk.toNat)
      fun s => refusalReceiverChunkWordCode_toNat s chunk
  | 27, _, _ =>
    dsimp only
    by_cases h : index = 0
    · subst h; rfl
    · have hN : ¬ index.toNat = 0 := fun h' => h (UInt64.toNat_inj.mp h')
      rw [if_neg h, if_neg hN, auditChainWordCode_toNat, ← wordCount_pred h, Nat.add_sub_cancel]
  | 28, _, _ =>
    simp only [UInt64.lt_iff_toNat_lt]
    split
    · exact auditChainWordCode_toNat ..
    · rfl
  | 29, _, _ =>
    simp only [UInt64.lt_iff_toNat_lt]
    show (if chunk.toNat < st.declassificationAudit.epoch then _ else _ : UInt64).toNat = _
    split
    · rcases auditTrailFindWord_cases ctx reader st.declassificationAudit index with
        ⟨h, hF⟩ | ⟨h, hF⟩
      · simp only [h, hF, ↓reduceIte]; rfl
      · simp only [h, hF, ↓reduceIte, AuditRing.entryAt_eq, taintWordsContainsWord_eq]
        split <;> rfl
    · rfl
  | _ + 30, _, _ => rfl

/-- The trail's status word, computed in words: its code's number when the word
fits a register, `0` when it does not. -/
theorem auditStatusWordCode_toNat (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) :
    (auditStatusWordCode ctx reader r).toNat =
      if auditStatusWord (auditWindowVisibleCount ctx reader r 0 r.length 0) r.epoch < 2 ^ 64 then
        auditStatusWord (auditWindowVisibleCount ctx reader r 0 r.length 0) r.epoch + 1
      else 0 := by
  have hL : r.lengthWord.toNat ≤ 256 := r.lengthWord_le
  have hC := auditWindowCountWord_toNat ctx reader r 0 r.lengthWord 0
    (by simpa using r.lengthWord.toNat_lt) (by simpa using r.lengthWord.toNat_lt)
  have hLe := auditWindowVisibleCount_le ctx reader r r.length 0 0
  have hC' : (auditWindowCountWord ctx reader r 0 r.lengthWord 0).toNat =
      auditWindowVisibleCount ctx reader r 0 r.length 0 := hC
  unfold auditStatusWordCode auditStatusWord auditStatusLengthSlots
  simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  unfold AuditRing.epoch at *
  unfold AuditRing.length at *
  by_cases h : r.epochWord.toNat < 36028797018963968
  · rw [if_pos h, if_pos (by omega)]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hC']
    omega
  · rw [if_neg h, if_neg (by omega)]
    rfl

/-- The refusal ledger's status word, in words. -/
@[inline] def refusalStatusWordAt (rl : RefusalLedger) : UInt64 :=
  UInt64.ofNat rl.nextSlot.val + 32 * UInt64.ofNat rl.version

/-- A ledger's status word fits a register exactly when its version is below
`2 ^ 59`, and is then the word computed in words. -/
theorem refusalStatusWord_fits_iff (rl : RefusalLedger) :
    refusalStatusWord rl.nextSlot.val rl.version < 2 ^ 64 ↔ rl.version < 576460752303423488 := by
  have h : rl.nextSlot.val < 32 := rl.nextSlot.isLt
  unfold refusalStatusWord refusalRingSize
  omega

theorem refusalStatusWordAt_eq (rl : RefusalLedger) :
    refusalStatusWordAt rl = (refusalStatusWord rl.nextSlot.val rl.version).toUInt64 := by
  have h : rl.nextSlot.val < 32 := rl.nextSlot.isLt
  apply UInt64.toNat_inj.mp
  unfold refusalStatusWordAt refusalStatusWord refusalRingSize
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat,
    Nat.toUInt64_eq]
  omega

/-- A refused read naming visible entry `index`: the index word when the view
holds none, else `e`. -/
@[inline] def auditEntryWordRefusal (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : UInt64) (e : KernelError) : KernelError :=
  if auditTrailFindWord ctx reader r index = 0 then .invalidArgument auditReadIndexWord else e

/-- A refused read naming a refusal-ledger slot: the index word for a slot out of
range or empty, else `e`. -/
@[inline] def refusalSlotWordRefusal (rl : RefusalLedger) (slot : UInt64) (e : KernelError) :
    KernelError :=
  if refusalSlotWordCode rl slot (fun _ => 1) = 0 then .invalidArgument auditReadIndexWord else e

/-- **A monitor's refused read, in words** (`auditReadWordRefusal_eq`). -/
def auditReadWordRefusal (ctx : LabelingContext) (reader : SecurityDomain) (st : SystemState)
    (opcode : Nat) (index chunk : UInt64) : KernelError :=
  let r := st.declassificationAudit
  let rl := st.declassificationRefusals
  match opcode with
  | 0 => .auditFieldTooLarge
  | 1 | 2 | 3 | 4 | 21 | 22 | 10 => auditEntryWordRefusal ctx reader r index .auditFieldTooLarge
  | 5 | 6 | 7 | 8 | 23 | 24 =>
      auditEntryWordRefusal ctx reader r index (.invalidArgument auditReadChunkWord)
  | 9 | 14 | 27 => .invalidArgument auditReadIndexWord
  | 11 =>
    let p := auditTrailFindWord ctx reader r index
    if p = 0 then .invalidArgument auditReadIndexWord
    else if (r.entryAt (p - 1)).authorizationBasis.render.utf8ByteSize ≤ maxAuditDesignationBytes
      then .invalidArgument auditReadChunkWord
    else .auditFieldTooLarge
  | 15 | 16 | 17 | 25 => refusalSlotWordRefusal rl index .auditFieldTooLarge
  | 18 | 19 | 20 | 26 => refusalSlotWordRefusal rl index (.invalidArgument auditReadChunkWord)
  | 28 => if chunk < index then .invalidArgument auditReadIndexWord
      else .invalidArgument auditReadChunkWord
  | 29 => if chunk < r.epochWord then .invalidArgument auditReadIndexWord
      else .invalidArgument auditReadChunkWord
  | _ => .invalidSyscallArgument

/-- WS-SX SX53.3 part 2: **a refused read is never an internal code**: every
refusal a read answers is an index, chunk or opcode refusal or a value too wide
to export, whatever the ledger slot it reads holds.  The internal-code
confinement check (`SeLe4n.Testing.InternalCodeConfinement`) stops at this
read on the strength of this theorem. -/
theorem auditReadWordRefusal_not_internal (ctx : LabelingContext) (reader : SecurityDomain)
    (st : SystemState) (opcode : Nat) (index chunk : UInt64) :
    (auditReadWordRefusal ctx reader st opcode index chunk).isInternal = false := by
  unfold auditReadWordRefusal auditEntryWordRefusal refusalSlotWordRefusal
  dsimp only
  split
  all_goals first
    | rfl
    | (split <;> first | rfl | (split <;> rfl))

/-- A chunk refusal of a word's value names the chunk word: a word always has a
chunk count. -/
theorem auditChunkRefusal_word (v : UInt64) :
    auditChunkRefusal (auditChunkCountN v.toNat) = .invalidArgument auditReadChunkWord := by
  unfold auditChunkRefusal
  rw [if_neg]
  rw [auditChunkCountN_word]; split <;> omega

theorem auditEntryWordRefusal_eq (ctx : LabelingContext) (reader : SecurityDomain)
    (r : AuditRing) (index : UInt64) (e : KernelError) (k : Nat → KernelError)
    (hk : ∀ j, k j = e) :
    auditEntryWordRefusal ctx reader r index e = auditEntryRefusal ctx reader r index.toNat k := by
  unfold auditEntryWordRefusal auditEntryRefusal
  rcases auditTrailFindWord_cases ctx reader r index with ⟨h, hF⟩ | ⟨h, hF⟩
  · simp only [h, hF, ↓reduceIte]
  · simp only [h, hF, ↓reduceIte, hk]

theorem refusalSlotWordRefusal_eq (rl : RefusalLedger) (slot : UInt64) (e : KernelError)
    (k : DeclassificationRefusal → KernelError)
    (hk : ∀ s : RefusalSlot, k (s.toRefusalWith none) = e ∧
      k (s.toRefusalWith (some s.receiver)) = e) :
    refusalSlotWordRefusal rl slot e = refusalSlotRefusal rl slot.toNat k := by
  unfold refusalSlotWordRefusal refusalSlotWordCode refusalSlotRefusal
  by_cases h : slot < 32
  · have hN : slot.toNat < refusalRingSize := UInt64.lt_iff_toNat_lt.mp h
    simp only [h, hN, ↓reduceDIte, refusalSlot_word rl hN]
    obtain ⟨hk0, hk1⟩ := hk (rl.slots.get ⟨slot.toNat, hN⟩)
    cases (rl.slots.get ⟨slot.toNat, hN⟩).occupied with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte, hk0, hk1, ite_self]
      rfl
  · have hN : ¬ slot.toNat < refusalRingSize := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h')
    simp only [h, hN, ↓reduceDIte, ↓reduceIte]

/-- **The word refusal is the number refusal**, for every opcode but the two
status words. -/
theorem auditReadWordRefusal_eq (ctx : LabelingContext) (reader : SecurityDomain)
    (st : SystemState) (opcode : Nat) (h0 : opcode ≠ 0) (index chunk : UInt64) :
    auditReadWordRefusal ctx reader st opcode index chunk =
      auditReadFastRefusal ctx reader st opcode index.toNat chunk.toNat := by
  have hE : ∀ (i : Nat) (f : AuditReadField) (j : Nat), auditChunkRefusal
      (auditExportedChunkCount (st.declassificationAudit.entry j) f) =
        .invalidArgument auditReadChunkWord := fun i f j => by
    rw [auditExportedChunkCount_eq i, auditExportedFieldValue_eq_word, auditChunkRefusal_word]
  have hR : ∀ (f : RefusalReadField) (s : RefusalSlot) (rc : Option SeLe4n.ThreadId),
      auditChunkRefusal (refusalFieldCount (s.toRefusalWith rc) f) =
        .invalidArgument auditReadChunkWord := fun f s rc => by
    rw [refusalFieldCount_eq, refusalSlotFieldWord_eq, auditChunkRefusal_word]
  unfold auditReadWordRefusal auditReadFastRefusal
  match opcode, h0 with
  | 0, h => exact absurd rfl h
  | 1, _ | 2, _ | 3, _ | 4, _ | 21, _ | 22, _ | 10, _ =>
    exact auditEntryWordRefusal_eq _ _ _ _ _ _ fun _ => rfl
  | 5, _ | 6, _ | 7, _ | 8, _ | 23, _ | 24, _ =>
    exact auditEntryWordRefusal_eq _ _ _ _ _ _ fun j => hE 0 _ j
  | 9, _ | 12, _ | 13, _ | 14, _ | 27, _ => rfl
  | 11, _ =>
    unfold auditEntryRefusal
    dsimp only
    rcases auditTrailFindWord_cases ctx reader st.declassificationAudit index with
      ⟨h, hF⟩ | ⟨h, hF⟩
    · simp only [h, hF, ↓reduceIte]
    · simp only [h, hF, ↓reduceIte, AuditRing.entryAt_eq]
  | 15, _ | 16, _ | 17, _ | 25, _ =>
    exact refusalSlotWordRefusal_eq _ _ _ _ fun _ => ⟨rfl, rfl⟩
  | 18, _ | 19, _ | 20, _ =>
    exact refusalSlotWordRefusal_eq _ _ _ _ fun s => ⟨hR _ s none, hR _ s _⟩
  | 26, _ =>
    exact refusalSlotWordRefusal_eq _ _ _ _ fun s => ⟨rfl, auditChunkRefusal_word s.receiver.word⟩
  | 28, _ =>
    simp only [UInt64.lt_iff_toNat_lt]
  | 29, _ =>
    simp only [UInt64.lt_iff_toNat_lt]
    rfl
  | _ + 30, _ => rfl

/-- **An admitted read's write**: the word staged into the caller's return
registers when it trapped with `Call`, nothing otherwise
(`Architecture.writeCallReturnWord`). -/
@[noinline] def auditReadPerform (tid : SeLe4n.ThreadId) (w : UInt64) (st : SystemState) :
    SystemState :=
  st.updateTcb tid (TCB.withCallReturnWord · w)

/-- **A monitor's audit read on the trail, in place**: the read's right, its
opcode (checked on the word), the configured clearance, the reader and the
monitor gate, then the word its code computes staged in place
(`auditReadWordCode`; the refusal ledger's status word apart,
`refusalStatusWordAt`), or the refusal the read finds (`auditReadWordRefusal`),
each a closed constant; equal to the specification's arm
(`auditReadTrailR_eq`). -/
@[inline] def auditReadTrailR (ctx : LabelingContext) (regs : SeLe4n.RegisterFile)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    if cap.admitsRight (syscallRequiredRight .auditRead) then
      if auditedArgWord regs 0 < 30 then
        match ctx.auditMonitorClearance with
        | none => .error (.illegalAuthority, st)
        | some m =>
          if auditClearanceDominates m then
            match st.scheduler.currentOnCore executingCore with
            | none => .error (.illegalState, st)
            | some reader =>
              if DomainFlowPolicy.legacyLattice.canFlow m
                  (embedLegacyLabel (ctx.threadLabelOf reader)) then
                let opcode := (auditedArgWord regs 0).toUInt32.toNat
                if opcode = 12 then
                  if st.declassificationRefusals.version < 576460752303423488 then
                    .ok ((), auditReadPerform tid
                      (refusalStatusWordAt st.declassificationRefusals) st)
                  else .error (.auditFieldTooLarge, st)
                else
                  let code := auditReadWordCode ctx (embedLegacyLabel (ctx.threadLabelOf reader))
                    st opcode (auditedArgWord regs 1) (auditedArgWord regs 2)
                  if code = 0 then
                    .error (auditReadWordRefusal ctx (embedLegacyLabel (ctx.threadLabelOf reader))
                      st opcode (auditedArgWord regs 1) (auditedArgWord regs 2), st)
                  else .ok ((), auditReadPerform tid (code - 1) st)
              else .error (.illegalAuthority, st)
          else .error (.illegalAuthority, st)
      else .error (.invalidSyscallArgument, st)
    else .error (.illegalAuthority, st)

/-- The in-place read on the trail is the specification's arm, for a call long
enough for its arguments. -/
theorem auditReadTrailR_eq (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState) {code : UInt64} (hT : cap.target = .auditTrail code)
    (hTr : auditTruncated .auditRead regs cap = false) :
    auditReadTrailR ctx regs tid executingCore cap st =
      auditGeneralR ctx .auditRead regs capAddr tid executingCore cap st := by
  unfold auditReadTrailR auditGeneralR
  cases hRight : cap.admitsRight (syscallRequiredRight .auditRead) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, auditedArmSpec, hT, extractAuditAuthority,
      auditedGate, hRight]
  | true =>
  have hL := Nat.not_lt.mpr (auditTruncated_false_le hTr hT hRight)
  simp only [↓reduceIte, auditedArmSpec, auditedDecoded, hT, extractAuditAuthority,
    auditedGate, hRight, Architecture.SyscallArgDecode.decodeAuditReadArgs,
    Architecture.SyscallArgDecode.requireMessageLength, hL,
    auditedDecoded_msgReg regs 0 (by decide), auditedDecoded_msgReg regs 1 (by decide),
    auditedDecoded_msgReg regs 2 (by decide), bind, Except.bind, pure, Except.pure,
    SeLe4n.RegValue.val_mk]
  by_cases hOp : auditedArgWord regs 0 < 30
  · have hN : (auditedArgWord regs 0).toNat < 30 := UInt64.lt_iff_toNat_lt.mp hOp
    obtain ⟨op, hD⟩ := Option.isSome_iff_exists.mp
      (decodeAuditReadOp_isSome hN (auditedArgWord regs 1).toNat (auditedArgWord regs 2).toNat)
    simp only [hOp, ↓reduceIte, hD]
    cases hM : ctx.auditMonitorClearance with
    | none =>
      simp only [validatedAuditMonitorClearance, hM, auditReadFromCore]
    | some m =>
    rw [validatedAuditMonitorClearance_eq ctx m hM]
    cases hDom : auditClearanceDominates m with
    | false => simp only [hDom, Bool.false_eq_true, ↓reduceIte, auditReadFromCore]
    | true =>
    simp only [hDom, ↓reduceIte, auditReadFromCore, auditReaderDomain]
    cases hCur : st.scheduler.currentOnCore executingCore with
    | none => simp only [Option.map_none]
    | some reader =>
    simp only [Option.map_some, liftLegacyContext_threadDomainOf]
    cases hMon : DomainFlowPolicy.legacyLattice.canFlow m
        (embedLegacyLabel (ctx.threadLabelOf reader)) with
    | false =>
      have hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m)
          (embedLegacyLabel (ctx.threadLabelOf reader)) = false := hMon
      simp only [hIs, Bool.false_eq_true, ↓reduceIte]
    | true =>
    have hIs : auditMonitorAuthorized (liftLegacyContext ctx) (some m)
        (embedLegacyLabel (ctx.threadLabelOf reader)) = true := hMon
    have hOpN : (auditedArgWord regs 0).toUInt32.toNat = (auditedArgWord regs 0).toNat := by
      rw [UInt64.toNat_toUInt32]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hN (by decide))
    simp only [hIs, ↓reduceIte, hOpN]
    have hSpec := fun w => auditReadFastCode_spec ctx m _ st (auditedArgWord regs 0).toNat
      (auditedArgWord regs 1).toNat (auditedArgWord regs 2).toNat w hMon
    have hRef := auditReadFastRefusal_spec ctx m _ st (auditedArgWord regs 0).toNat
      (auditedArgWord regs 1).toNat (auditedArgWord regs 2).toNat hMon
    simp only [hD] at hSpec hRef
    by_cases hTwelve : (auditedArgWord regs 0).toNat = 12
    · have hS := hSpec (refusalStatusWord st.declassificationRefusals.nextSlot.val
        st.declassificationRefusals.version) (by rw [hTwelve]; rfl)
      simp only [hTwelve, ↓reduceIte, hS]
      by_cases hV : st.declassificationRefusals.version < 576460752303423488
      · simp only [hV, (refusalStatusWord_fits_iff _).mpr hV, ↓reduceIte, refusalStatusWordAt_eq]
        rfl
      · simp only [hV, mt (refusalStatusWord_fits_iff _).mp hV, ↓reduceIte]
    simp only [hTwelve, ↓reduceIte]
    by_cases hZ : (auditedArgWord regs 0).toNat = 0
    · have hS := hSpec _ (by rw [hZ]; rfl)
      have hW := auditStatusWordCode_toNat ctx (embedLegacyLabel (ctx.threadLabelOf reader))
        st.declassificationAudit
      rw [hS]
      simp only [hZ]
      show (if auditStatusWordCode ctx _ st.declassificationAudit = 0 then _ else _) = _
      by_cases hFit : auditStatusWord (auditWindowVisibleCount ctx
          (embedLegacyLabel (ctx.threadLabelOf reader)) st.declassificationAudit 0
          st.declassificationAudit.length 0) st.declassificationAudit.epoch < 2 ^ 64
      · rw [if_pos hFit] at hW
        have hNe : ¬ auditStatusWordCode ctx (embedLegacyLabel (ctx.threadLabelOf reader))
            st.declassificationAudit = 0 := fun h => by rw [h] at hW; cases hW
        rw [if_neg hNe, if_pos hFit]
        have hP := wordCount_pred hNe
        rw [hW] at hP
        rw [← UInt64.ofNat_toNat (x := auditReadWordCode _ _ _ _ _ _ - 1)]
        rw [show (auditReadWordCode ctx (embedLegacyLabel (ctx.threadLabelOf reader)) st 0
          (auditedArgWord regs 1) (auditedArgWord regs 2) - 1).toNat = _ from Nat.succ.inj hP]
        rfl
      · rw [if_neg hFit] at hW
        rw [if_pos (UInt64.toNat_inj.mp hW), if_neg hFit]
        rfl
    have hC := auditReadWordCode_eq ctx (embedLegacyLabel (ctx.threadLabelOf reader)) st
      (auditedArgWord regs 0).toNat hZ hTwelve (auditedArgWord regs 1) (auditedArgWord regs 2)
    rw [auditReadWordRefusal_eq _ _ _ _ hZ]
    generalize auditReadWordCode ctx (embedLegacyLabel (ctx.threadLabelOf reader)) st
      (auditedArgWord regs 0).toNat (auditedArgWord regs 1) (auditedArgWord regs 2) = code at hC ⊢
    by_cases h0 : code = 0
    · have hR := hRef (by rw [← hC, h0]; rfl)
      simp only [h0, ↓reduceIte, hR]
    · have hS := hSpec (code - 1).toNat (by rw [← hC, wordCount_pred h0])
      simp only [h0, ↓reduceIte, hS, (code - 1).toNat_lt]
      show _ = Except.ok ((), Architecture.writeCallReturnWord st tid (code - 1).toNat.toUInt64)
      rw [show (code - 1).toNat.toUInt64 = code - 1 from UInt64.ofNat_toNat]
      rfl
  · have hN : 30 ≤ (auditedArgWord regs 0).toNat := by
      have := mt UInt64.lt_iff_toNat_lt.mpr hOp
      simp only [UInt64.reduceToNat] at this
      omega
    simp only [hOp, ↓reduceIte, decodeAuditReadOp_none hN]

/-- **`.auditRead` behind its operand check**: the idle-object check, the
truncation check, then the read on the trail in place (`auditReadTrailR`) —
the word computed by walking the ring's live window and staged in place, or
the refusal the same walk finds — and a capability naming anything else
refused `invalidCapability` (`auditReadOperandArmR_eq`). -/
@[inline] def auditReadOperandArmR (ctx : LabelingContext) (regs : SeLe4n.RegisterFile)
    (_capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
      if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
      else if auditTruncated .auditRead regs cap then .error (.truncatedMessage, st)
      else
        match cap.target with
        | .auditTrail _ => auditReadTrailR ctx regs tid executingCore cap st
        | _ => .error (.invalidCapability 0, st)

/-- `.auditRead` behind its operand check is the specification's arm and taint
step, on every capability the operand resolves to. -/
theorem auditReadOperandArmR_eq (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.syscallId = .auditRead)
    (hRegs : Architecture.SyscallArgDecode.MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : decoded.msgInfo.length = routedLength regs)
    (st : SystemState) (tcb : TCB) (ref : CSpaceAddr)
    (hRef : lookupSlot tcb decoded.capAddr st = .ok ref) :
    auditReadOperandArmR ctx regs decoded.capAddr tid executingCore
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
        (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
        st.declassificationAudit.length st.declassificationTaint) st := by
  rw [auditOperand_spec ctx decoded regs tid executingCore (.inl hSid) hRegs hLen st tcb ref hRef,
    hSid]
  rcases SystemState.lookupSlotCap st ref with _ | cap
  · rfl
  · simp only [auditReadOperandArmR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    by_cases hTr : auditTruncated .auditRead regs cap = true
    · simp only [hIdle, hTr, Bool.false_eq_true, ↓reduceIte, auditGeneralR,
        auditedArmSpec_audit_truncated ctx .auditRead decoded.capAddr regs tid executingCore cap
          st (.inl rfl) hTr]
    · simp only [hIdle, hTr, Bool.false_eq_true, ↓reduceIte]
      cases hT : cap.target with
      | auditTrail code =>
        exact auditReadTrailR_eq ctx decoded.capAddr regs tid executingCore cap st hT
          (Bool.eq_false_iff.mpr hTr)
      | _ =>
        simp only [auditGeneralR, auditedArmSpec_audit_not_trail ctx .auditRead decoded.capAddr
          regs tid executingCore cap st (.inl rfl) (fun c h => by rw [hT] at h; cases h)]

/-! ## `.declassifySignal` -/

/-- **WS-SX SX6.7: `.declassifySignal`'s arm on the notification capability it
signals**, extra capability 0's: the declassified signal of the notification it
names with that capability's badge, the woken receiver's stash cleared and both
deliveries staged (`auditedArmSpec_declassifySignal_trail`). -/
@[inline] def declassifySignalTargetSpec (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (cap : Capability) : Kernel Unit :=
  match cap.target with
  | .object notifId =>
    fun st =>
        match notificationSignalDeclassifiedCrossCoreDispatch (liftLegacyContext ctx)
                ctx.declassificationPolicy notifId cap.signalBadge executingCore st with
        | (st', .ok _) =>
            .ok ((), st')
        | (_, .error e) => .error e
  | _ => fun _ => .error (.invalidCapability 0)

/-- A `.declassifySignal` invoked on the audit-trail capability is its
notification's resolution, then the arm on the capability it resolved to. -/
theorem auditedArmSpec_declassifySignal_trail (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (xc : Nat) (cap : Capability) (st : SystemState) (code : UInt64)
    (hT : cap.target = .auditTrail code) :
    auditedArmSpec ctx .declassifySignal capAddr regs tid executingCore xc cap st =
      match resolveDeclassifySignalTarget tid xc st with
      | .error e => .error e
      | .ok (ncap, _) => declassifySignalTargetSpec ctx executingCore ncap st := by
  simp only [auditedArmSpec, hT]
  cases hR : resolveDeclassifySignalTarget tid xc st with
  | error e => rfl
  | ok r =>
    obtain ⟨ncap, oid⟩ := r
    have hR' := hR
    unfold resolveDeclassifySignalTarget at hR'
    cases hD : resolveDeclassifyTarget tid xc st with
    | error e => rw [hD] at hR'; cases hR'
    | ok d =>
      obtain ⟨dcap, did⟩ := d
      rw [hD] at hR'
      simp only at hR'
      split at hR'
      · cases hR'
        obtain ⟨_, _, _, hTg, _⟩ := resolveDeclassifyTarget_ok tid xc st _ _ hD
        simp only [declassifySignalTargetSpec, hTg]
      · cases hR'

/-- The stored signal's record: when its hop is a downgrade (`hop`), the event
written over the ring's next slot, with the caller's words read from the
signalled state as the specification reads them (`recordDeclassifiedHops`). -/
@[inline] def declassifySignalRecord (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId) (hop : Bool)
    (st1 : SystemState) : SystemState :=
  if hop then
    withTaintWordsAt st1 tid.toObjId fun c0 c1 c2 c3 c4 c5 c6 c7 cc cs =>
      recordEventInPlace c tid actorDomain notifDomain nid
        (st1.declassificationAudit.epochWord + st1.declassificationAudit.lengthWord) c0 c1 c2 c3 c4 c5 c6 c7 cc cs st1
  else st1

/-- **A stored `.declassifySignal`'s writes**: the badge stored in the
notification (`storeSignalPending`, the signal of a notification with no bound
receiver and no waiter), then the record the actor's hop owes and the fused
taint step over the caller's and the notification's words captured before the
signal.  Out of line, so the words reach it as scalars, and returning the state
alone, so no result record is built across the call. -/
@[noinline] def declassifySignalStoredPerform (c : Concurrency.CoreId) (tid actor : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hop : Bool) (epoch : UInt64) (len : UInt64) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) (ac : UInt64) (as : Bool)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) (bc : UInt64) (bs : Bool) (st : SystemState) :
    SystemState :=
  declassifySignalTaintStep .stored nid tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ epoch len
    (declassifySignalRecord c actor actorDomain notifDomain nid hop
      (storeSignalPending st nid badge))

/-- A write that leaves a thread's taint words where they are reads the same
words at every id. -/
theorem taintWordsAt_mapTcbInPlace_withMessageSlots (X : SystemState) (w : SeLe4n.ThreadId)
    (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile) (μ : Option IpcMessage → Option IpcMessage)
    (π : UInt64 → UInt64) (k : SeLe4n.ObjId) :
    (X.mapTcbInPlace w (TCB.withMessageSlots ρ μ π)).taintWordsAt k = X.taintWordsAt k := by
  rw [SystemState.taintWordsAt_eq, SystemState.taintWordsAt_eq, SystemState.objects_mapTcbInPlace]
  by_cases hw : (w.toObjId == k) = true
  · rw [if_pos hw]
    rcases X.objects[k]? with _ | o
    · rfl
    · cases o <;> rfl
  · rw [if_neg hw]

/-- The stored signal's record and a write to a waiter's message slots commute:
the record reads the trail and the caller's words, which the write leaves. -/
theorem declassifySignalRecord_mapTcbInPlace (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId) (hop : Bool)
    (X : SystemState) (w : SeLe4n.ThreadId) (ρ : SeLe4n.RegisterFile → SeLe4n.RegisterFile)
    (μ : Option IpcMessage → Option IpcMessage) (π : UInt64 → UInt64) :
    declassifySignalRecord c tid actorDomain notifDomain nid hop
        (X.mapTcbInPlace w (TCB.withMessageSlots ρ μ π)) =
      (declassifySignalRecord c tid actorDomain notifDomain nid hop X).mapTcbInPlace w
        (TCB.withMessageSlots ρ μ π) := by
  unfold declassifySignalRecord
  split
  · rw [withTaintWordsAt_eq, withTaintWordsAt_eq, taintWordsAt_mapTcbInPlace_withMessageSlots]
    rfl
  · rfl

theorem declassifySignalRecord_objects (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId) (hop : Bool)
    (X : SystemState) :
    (declassifySignalRecord c tid actorDomain notifDomain nid hop X).objects = X.objects := by
  unfold declassifySignalRecord
  split
  · rw [withTaintWordsAt_eq]; rfl
  · rfl

/-- **A declassified signal's wake**: the head waiter woken with the badge in
its badge register (`performSignalWoken`, the successor given as its code), then
the record the caller's hop owes written over the trail
(`declassifySignalWoken_eq_writes`). -/
@[inline] def declassifySignalWokenWrites (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (nextCode : UInt64) (badge : SeLe4n.Badge) (hop : Bool)
    (st : SystemState) : SystemState :=
  maybeDonateSchedContextFast
    (declassifySignalRecord c tid actorDomain notifDomain nid hop
      (performSignalWoken st nid waiter nextCode badge c)) nid.word waiter.word

/-- The specification's woken signal and its records is the written form. -/
theorem declassifySignalWoken_eq_writes (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hop : Bool) (st : SystemState) (hNext : next ≠ some ⟨0⟩) :
    maybeDonateSchedContext
        (declassifySignalRecord c tid actorDomain notifDomain nid hop
          (wakeThread (storeSignalWoken st nid waiter next badge) waiter c).1) nid waiter =
      declassifySignalWokenWrites c tid actorDomain notifDomain nid waiter
        (SeLe4n.ThreadId.linkCode next) badge hop st := by
  unfold declassifySignalWokenWrites
  rw [signalWoken_eq_perform _ _ _ _ _ _ hNext, maybeDonateSchedContextFast_eq]

/-- **A woken `.declassifySignal`'s writes**: the wake delivered with the
actor's record (`declassifySignalWokenWrites`), then the fused taint step over
the caller's and the notification's words captured before the signal. -/
@[noinline] def declassifySignalWokenPerform (c : Concurrency.CoreId) (tid actor : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (nextCode : UInt64) (badge : SeLe4n.Badge) (hop : Bool)
    (epoch : UInt64) (len : UInt64) (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) (ac : UInt64) (as : Bool)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) (bc : UInt64) (bs : Bool) (st : SystemState) :
    SystemState :=
  declassifySignalTaintStep (.toWaiter waiter) nid tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ epoch len
    (declassifySignalWokenWrites c actor actorDomain notifDomain nid waiter nextCode badge
      hop st)

/-- **A declassified signal's bound delivery**: the bound thread `t` taken off
the receive queue of the endpoint `epId` it is blocked on, made ready with the
badge in its badge register (`TCB.signalBoundWoken`), woken, then the record
the caller's hop owes written over the trail.  The wake drops the thread's reply
stash itself (`TCB.signalBoundWoken`).  The removal is given the words it reads
(`storeQueueRemoveWords`), so no caller keeps the endpoint's or the thread's
record across the writes. -/
@[inline] def declassifySignalBoundWrites (c : Concurrency.CoreId) (tid : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) (headCode tailCode : UInt64)
    (tag : QueuePPrevTag) (pprev next prev : UInt64)
    (badge : SeLe4n.Badge) (hop : Bool) (st : SystemState) : SystemState :=
  maybeDonateSchedContextFast
    (declassifySignalRecord c tid actorDomain notifDomain nid hop
      (wakeThread ((storeQueueRemoveWords st epId true t headCode tailCode tag pprev next
        prev).updateTcb t (TCB.signalBoundWoken badge)) t c).1) nid.word t.word

/-- **A bound `.declassifySignal`'s writes**: the bound delivery with the
actor's record (`declassifySignalBoundWrites`), then the fused taint step over
the caller's and the notification's words captured before the signal. -/
@[noinline] def declassifySignalBoundPerform (c : Concurrency.CoreId) (tid actor : SeLe4n.ThreadId)
    (actorDomain notifDomain : SecurityDomain) (nid : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId) (headCode tailCode : UInt64)
    (tag : QueuePPrevTag) (pprev next prev : UInt64)
    (badge : SeLe4n.Badge) (hop : Bool) (epoch len : UInt64)
    (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) (ac : UInt64) (as : Bool)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) (bc : UInt64) (bs : Bool) (st : SystemState) :
    SystemState :=
  declassifySignalTaintStep (.toBound t) nid tid ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ epoch len
    (declassifySignalBoundWrites c actor actorDomain notifDomain nid t epId headCode
      tailCode tag pprev next prev badge hop st)

/-- A notification with a bound-delivery target has no waiter. -/
theorem notificationSignalWaiter?_of_boundDeliveryTarget (st : SystemState) (nid : SeLe4n.ObjId)
    (t : SeLe4n.ThreadId) (epId : SeLe4n.ObjId)
    (h : boundDeliveryTarget? st nid = some (t, epId)) :
    notificationSignalWaiter? st nid = none := by
  unfold boundDeliveryTarget? at h
  unfold notificationSignalWaiter?
  split at h
  · next ntfn hN =>
    rw [hN]
    split at h
    · next h0 => simp only [Notification.waitHead, h0]; rfl
    · cases h
  · cases h

/-- Whether a hop from `src` to `dst` is refused: the base lattice denies the
flow and the declassification policy does not authorize it
(`declassifiedSignalHopAuthorization` on the lifted legacy context). -/
@[inline] def declassifySignalHopRefused (ctx : LabelingContext) (src dst : SecurityLabel) : Bool :=
  !securityFlowsTo src dst &&
    !ctx.declassifiesLabels src dst

/-- **Whether `.declassifySignal`'s plan refuses on a present notification**:
the capability names a notification and the caller's hop into it is refused
(`declassifySignalHopRefused`), which the specification answers with
`.declassificationDenied` (`auditedArmSpec_declassifySignal_planRefused`).  The
lookup is matched where it is made and its `some` discarded, so a caller that
reads the notification again (the admitted forms below) holds no option across
the test (`declassifySignalPresentRefused_true`). -/
@[inline] def declassifySignalPresentRefused (ctx : LabelingContext) (st : SystemState)
    (signaler : SeLe4n.ThreadId) (nid : SeLe4n.ObjId) : Bool :=
  match st.getNotification? nid with
  | some _ => declassifySignalHopRefused ctx (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid)
  | none => false

theorem declassifySignalPresentRefused_true {ctx : LabelingContext} {st : SystemState}
    {signaler : SeLe4n.ThreadId} {nid : SeLe4n.ObjId}
    (h : declassifySignalPresentRefused ctx st signaler nid = true) :
    (st.getNotification? nid).isSome = true ∧
      declassifySignalHopRefused ctx (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) =
        true := by
  unfold declassifySignalPresentRefused at h
  split at h
  · next hN => exact ⟨by simp only [hN, Option.isSome_some], h⟩
  · cases h

/-- **A `.declassifySignal` whose capability names no notification**: `1` when
the object it names is present but of another kind, `2` when nothing is there,
`0` when it names a notification.  The lookup is matched where it is made, so
no option is held across the test; the specification answers it as the
ordinary signal does (`auditedArmSpec_declassifySignal_absent`). -/
@[inline] def declassifySignalAbsentRefusal (st : SystemState) (nid : SeLe4n.ObjId) : Nat :=
  match st.getNotification? nid with
  | some _ => 0
  | none => if (st.getObjectType? nid).isSome then 1 else 2

/-- The error an absent notification's code names. -/
@[inline] def declassifySignalAbsentRefusalError (code : Nat) : KernelError :=
  if code = 1 then (.invalidCapability 0) else .objectNotFound

theorem declassifySignalAbsentRefusal_ne_zero {st : SystemState} {nid : SeLe4n.ObjId}
    (h : declassifySignalAbsentRefusal st nid ≠ 0) : st.getNotification? nid = none := by
  unfold declassifySignalAbsentRefusal at h
  split at h
  · exact absurd rfl h
  · assumption

/-- A `.declassifySignal` on a present notification whose caller's hop is
refused is the specification's refusal, `.declassificationDenied`. -/
theorem auditedArmSpec_declassifySignal_planRefused (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (cap : Capability) (st : SystemState)
    (nid : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId)
    (hT : cap.target = .object nid)
    (hCur : st.scheduler.currentOnCore executingCore = some signaler)
    (hPresent : (st.getNotification? nid).isSome = true)
    (hR : declassifySignalHopRefused ctx (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) =
      true) :
    declassifySignalTargetSpec ctx executingCore cap st = .error .declassificationDenied := by
  obtain ⟨ntfn, hN⟩ := Option.isSome_iff_exists.mp hPresent
  simp only [declassifySignalTargetSpec, hT,
    notificationSignalDeclassifiedCrossCoreDispatch,
    notificationSignalDeclassifiedOnCore, hCur, hN, declassificationActorOf,
    liftLegacyContext_threadDomainOf, liftLegacyContext_objectDomainOf, declassifiedSignalPlan,
    declassifiedSignalHopAuthorization, liftLegacyContext_policy, legacyLattice_canFlow_embed]
  have hR' := hR
  simp only [declassifySignalHopRefused, Bool.and_eq_true, Bool.not_eq_true'] at hR'
  simp only [hR'.1, hR'.2, ↓reduceIte, declassificationDecision, liftLegacyContext_policy,
    legacyLattice_canFlow_embed,
      LabelingContext.declassificationPolicy_embed, Bool.false_eq_true]

/-- `.declassifySignal`'s general form: the specification's arm, then its fused
taint step over the pre-state's words (`declassifySignalTaintStep_eq`), every
refusal carrying the state it was handed.  Proof-only: the compiled arm
(`declassifySignalTargetArmR`) writes every shape (`declassifySignalTargetArmR_eq`). -/
noncomputable def declassifySignalGeneralR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match declassifySignalTargetSpec ctx executingCore cap st with
    | .error e => .error (e, st)
    | .ok ((), post) =>
        .ok ((), declassifySignalTaintStep (signalTaintCaseOf st (some cap)) (capObjectId cap) tid
          (st.taintWordsAt tid.toObjId) (st.taintWordsAt (capObjectId cap))
          st.declassificationAudit.epochWord st.declassificationAudit.lengthWord post)

/-- A `.declassifySignal` whose capability names no notification is the
specification's refusal, with the error its code names. -/
theorem auditedArmSpec_declassifySignal_absent (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId) (cap : Capability) (st : SystemState)
    (nid : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId)
    (hT : cap.target = .object nid)
    (hCur : st.scheduler.currentOnCore executingCore = some signaler)
    (hAbsent : st.getNotification? nid = none) :
    declassifySignalTargetSpec ctx executingCore cap st =
      .error (declassifySignalAbsentRefusalError (declassifySignalAbsentRefusal st nid)) := by
  simp only [declassifySignalTargetSpec, hT,
    notificationSignalDeclassifiedCrossCoreDispatch, notificationSignalDeclassifiedOnCore, hCur,
    hAbsent, declassifySignalAbsentRefusal, declassifySignalAbsentRefusalError]
  by_cases hO : (st.getObjectType? nid).isSome = true <;> simp [hO]

/-- **A `.declassifySignal` the plan admits** is the specification's: the
signal, refused with its own error; then, when the hop is a downgrade and the
trail is full, the trail's refusal; otherwise the record the hop owes and the
donation to the thread the signal woke. -/
theorem auditedArmSpec_declassifySignal_authorized (ctx : LabelingContext)
    (executingCore : Concurrency.CoreId)
    (cap : Capability) (st : SystemState) (nid : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId)
    (ntfn : Notification)
    (hT : cap.target = .object nid)
    (hCur : st.scheduler.currentOnCore executingCore = some signaler)
    (hN : st.getNotification? nid = some ntfn)
    (hR : declassifySignalHopRefused ctx (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) =
      false) :
    declassifySignalTargetSpec ctx executingCore cap st =
      match notificationSignalBoundOnCore nid cap.signalBadge executingCore st with
      | (_, .error e) => .error e
      | (st1, .ok _) =>
        if !securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) &&
            !st.declassificationAudit.hasRoom then
          .error .auditLogCapacityExceeded
        else .ok ((), donateToSignalled st (declassifySignalRecord executingCore signaler
          (embedLegacyLabel (ctx.threadLabelOf signaler)) (embedLegacyLabel (ctx.objectLabelOf nid))
          nid (!securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid)) st1) nid) := by
  simp only [declassifySignalTargetSpec, hT,
    notificationSignalDeclassifiedCrossCoreDispatch,
    notificationSignalDeclassifiedOnCore, hCur, hN, declassificationActorOf,
    liftLegacyContext_threadDomainOf, liftLegacyContext_objectDomainOf, declassifiedSignalPlan,
    declassifiedSignalHopAuthorization, liftLegacyContext_policy, legacyLattice_canFlow_embed]
  have hLen := congrArg List.length (notificationSignalBoundOnCore_declassificationAuditLog_eq nid
    cap.signalBadge executingCore st)
  simp only [SystemState.declassificationAuditLog, AuditRing.length_toList] at hLen
  rcases hS : notificationSignalBoundOnCore nid cap.signalBadge
      executingCore st with ⟨st1, e | sgi⟩
  · by_cases hFlow : securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) = true
    · simp only [hFlow, ↓reduceIte]
    · have hDecl : ctx.declassifiesLabels (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) = true := by
        simpa [declassifySignalHopRefused, hFlow] using hR
      simp only [hFlow, Bool.false_eq_true, ↓reduceIte, declassificationDecision,
        liftLegacyContext_policy, legacyLattice_canFlow_embed,
        LabelingContext.declassificationPolicy_embed, hDecl]
  · rw [hS] at hLen
    simp only at hLen
    by_cases hFlow : securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) = true
    · simp only [hFlow, ↓reduceIte, declassifiedHopRecords, recordDeclassifiedHops_nil,
        declassifySignalRecord, Bool.not_true, Bool.false_eq_true, Bool.false_and]
    · have hDecl : ctx.declassifiesLabels (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) = true := by
        simpa [declassifySignalHopRefused, hFlow] using hR
      by_cases hRoom : st.declassificationAudit.length < maxDeclassificationAuditEntries
      · have hRoom1 : st1.declassificationAudit.length < maxDeclassificationAuditEntries := by
          rw [hLen]; exact hRoom
        simp only [hFlow, Bool.false_eq_true, ↓reduceIte, declassificationDecision,
          liftLegacyContext_policy, legacyLattice_canFlow_embed,
          LabelingContext.declassificationPolicy_embed, hDecl, declassifiedHopRecords,
          recordDeclassifiedHops, recordDeclassifiedHopsFrom, recordDeclassificationChecked,
          hRoom1, hRoom, AuditRing.hasRoom_eq, declassifySignalRecord, Bool.not_false, withTaintWordsAt_eq,
          decide_true, Bool.not_true, Bool.and_false]
        rw [recordEventInPlace_eq]
      · have hRoom1 : ¬ st1.declassificationAudit.length < maxDeclassificationAuditEntries := by
          rw [hLen]; exact hRoom
        simp only [hFlow, Bool.false_eq_true, ↓reduceIte, declassificationDecision,
          liftLegacyContext_policy, legacyLattice_canFlow_embed,
          LabelingContext.declassificationPolicy_embed, hDecl, declassifiedHopRecords,
          recordDeclassifiedHops, recordDeclassifiedHopsFrom, recordDeclassificationChecked,
          hRoom1, hRoom, AuditRing.hasRoom_eq, Bool.not_false, decide_false, Bool.true_and, Bool.not_false]




/-- Whether a `.declassifySignal`'s hop is a downgrade the trail has no room to
record: the refusal the specification answers after a signal that succeeds. -/
@[inline] def declassifySignalAuditFull (ctx : LabelingContext) (st : SystemState)
    (signaler : SeLe4n.ThreadId) (nid : SeLe4n.ObjId) : Bool :=
  !securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) &&
    !st.declassificationAudit.hasRoom

/-- The general form after a signal that succeeds: the trail's refusal when the
hop is a downgrade with no room, else the record over the signalled state, the
donation to the woken thread and the taint step. -/
theorem declassifySignalGeneralR_of_signal (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) (st : SystemState)
    (nid : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId) (ntfn : Notification)
    (hT : cap.target = .object nid)
    (hCur : st.scheduler.currentOnCore executingCore = some signaler)
    (hN : st.getNotification? nid = some ntfn)
    (hR : declassifySignalHopRefused ctx (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) =
      false)
    (S : SystemState) (x : Option (Concurrency.CoreId × Concurrency.SgiKind))
    (hS : notificationSignalBoundOnCore nid cap.signalBadge executingCore st = (S, .ok x)) :
    declassifySignalGeneralR ctx tid executingCore cap st =
      if declassifySignalAuditFull ctx st signaler nid then .error (.auditLogCapacityExceeded, st)
      else .ok ((), declassifySignalTaintStep (signalTaintCaseOf st (some cap)) nid tid
          (st.taintWordsAt tid.toObjId) (st.taintWordsAt nid)
          st.declassificationAudit.epochWord st.declassificationAudit.lengthWord
          (donateToSignalled st (declassifySignalRecord executingCore signaler
            (embedLegacyLabel (ctx.threadLabelOf signaler)) (embedLegacyLabel (ctx.objectLabelOf nid))
            nid (!securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid)) S) nid)) := by
  unfold declassifySignalGeneralR
  rw [auditedArmSpec_declassifySignal_authorized ctx executingCore cap st nid signaler ntfn
    hT hCur hN hR, hS]
  simp only [declassifySignalAuditFull, capObjectId, hT]
  by_cases hF : (!securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) &&
      !st.declassificationAudit.hasRoom) = true
  · rw [if_pos hF, if_pos hF]
  · rw [if_neg hF, if_neg hF]

/-- The general form after a signal that refuses: the signal's refusal, in the
state it was handed. -/
theorem declassifySignalGeneralR_of_signal_error (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) (st : SystemState)
    (nid : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId) (ntfn : Notification)
    (hT : cap.target = .object nid)
    (hCur : st.scheduler.currentOnCore executingCore = some signaler)
    (hN : st.getNotification? nid = some ntfn)
    (hR : declassifySignalHopRefused ctx (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid) =
      false)
    (S : SystemState) (e : KernelError)
    (hS : notificationSignalBoundOnCore nid cap.signalBadge executingCore st = (S, .error e)) :
    declassifySignalGeneralR ctx tid executingCore cap st = .error (e, st) := by
  unfold declassifySignalGeneralR
  rw [auditedArmSpec_declassifySignal_authorized ctx executingCore cap st nid signaler ntfn
    hT hCur hN hR, hS]


/-- **`.declassifySignal` on the notification capability it signals**, extra
capability 0's, written for every shape: the capability's and the plan's
refusals; then a wake of the head waiter in place (`signalWakesInPlace`; a wake
not in place is the signal's `objectNotFound`), a delivery to the bound thread
by the written removal (`storeQueueRemove`, refused as `queueRemoveRefusal`
reads), or the badge stored; the trail's refusal when the hop is a downgrade
with no room; otherwise the writes in place with the actor's record and the
fused taint step.  The labels and the downgrade's authorization are read off
the labelling context's tables, so no policy is built, and no shape takes the
specification (`declassifySignalTargetArmR_eq`). -/
@[inline] def declassifySignalTargetArmR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match cap.target, st.scheduler.currentOnCore executingCore with
    | .object nid, some signaler =>
      if declassifySignalAbsentRefusal st nid != 0 then
        .error (declassifySignalAbsentRefusalError (declassifySignalAbsentRefusal st nid), st)
      else
      if declassifySignalPresentRefused ctx st signaler nid then
        .error (.declassificationDenied, st)
      else
        match st.getNotification? nid with
        | some ntfn =>
          let k := ntfn.waitHeadCode
          if k ≠ 0 then
            if signalWakesInPlace st nid ⟨k⟩ then
              if declassifySignalAuditFull ctx st signaler nid then
                .error (.auditLogCapacityExceeded, st)
              else
                withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
                withTaintWordsAt st nid fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
                .ok ((), declassifySignalWokenPerform executingCore tid signaler
                  (embedLegacyLabel (ctx.threadLabelOf signaler))
                  (embedLegacyLabel (ctx.objectLabelOf nid)) nid ⟨k⟩ (ntfnSuccessorCode st ⟨k⟩)
                  cap.signalBadge
                  (!securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid))
                  st.declassificationAudit.epochWord st.declassificationAudit.lengthWord
                  a0 a1 a2 a3 a4 a5 a6 a7 ac as b0 b1 b2 b3 b4 b5 b6 b7 bc bs st)
            else .error (.objectNotFound, st)
          else
            match boundDeliveryTarget? st nid with
            | some (t, epId) =>
              match st.getObject? epId with
              | some (.endpoint ep) =>
                match st.getTcb? t with
                | some tcb =>
                  let r := queueRemoveRefusal st true t ep tcb
                  if r = 0 then
                    if declassifySignalAuditFull ctx st signaler nid then
                      .error (.auditLogCapacityExceeded, st)
                    else
                      withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
                      withTaintWordsAt st nid fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
                      .ok ((), declassifySignalBoundPerform executingCore tid signaler
                        (embedLegacyLabel (ctx.threadLabelOf signaler))
                        (embedLegacyLabel (ctx.objectLabelOf nid)) nid t epId
                        (removedEndCode (ep.headCodeOf true) t tcb.queueNextCode)
                        (removedEndCode (ep.tailCodeOf true) t tcb.queuePrevCode)
                        tcb.queuePPrevTag tcb.queuePPrevThread tcb.queueNextCode
                        tcb.queuePrevCode cap.signalBadge
                        (!securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid))
                        st.declassificationAudit.epochWord st.declassificationAudit.lengthWord
                        a0 a1 a2 a3 a4 a5 a6 a7 ac as b0 b1 b2 b3 b4 b5 b6 b7 bc bs st)
                  else .error (queueRemoveRefusalError r, st)
                | none => .error (.objectNotFound, st)
              | some _ => .error (.invalidCapability 0, st)
              | none => .error (.objectNotFound, st)
            | none =>
              if declassifySignalAuditFull ctx st signaler nid then
                .error (.auditLogCapacityExceeded, st)
              else
                withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
                withTaintWordsAt st nid fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
                .ok ((), declassifySignalStoredPerform executingCore tid signaler
                  (embedLegacyLabel (ctx.threadLabelOf signaler))
                  (embedLegacyLabel (ctx.objectLabelOf nid))
                  nid cap.signalBadge
                  (!securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf nid))
                  st.declassificationAudit.epochWord st.declassificationAudit.lengthWord
                  a0 a1 a2 a3 a4 a5 a6 a7 ac as b0 b1 b2 b3 b4 b5 b6 b7 bc bs st)
        | none => .error (.objectNotFound, st)
    | .object _, none => .error (.illegalState, st)
    | _, _ => .error (.invalidCapability 0, st)


set_option maxHeartbeats 1600000 in
/-- The written arm on the notification capability is the general form, for
every shape of the notification, its bound thread and its queue. -/
theorem declassifySignalTargetArmR_eq (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) (st : SystemState) :
    declassifySignalTargetArmR ctx tid executingCore cap st =
      declassifySignalGeneralR ctx tid executingCore cap st := by
  unfold declassifySignalTargetArmR
  split
  · next nid signaler hT hCur =>
    split
    · next hAb =>
      simp only [bne_iff_ne, ne_eq] at hAb
      unfold declassifySignalGeneralR
      rw [auditedArmSpec_declassifySignal_absent ctx executingCore
        cap st nid signaler hT hCur (declassifySignalAbsentRefusal_ne_zero hAb)]
    · next hAb =>
      split
      · next hR =>
        obtain ⟨hP, hR'⟩ := declassifySignalPresentRefused_true hR
        unfold declassifySignalGeneralR
        rw [auditedArmSpec_declassifySignal_planRefused ctx executingCore
          cap st nid signaler hT hCur hP hR']
      · next hR =>
        split
        · next ntfn hN =>
          have hR' : declassifySignalHopRefused ctx (ctx.threadLabelOf signaler)
              (ctx.objectLabelOf nid) = false := by
            simpa [declassifySignalPresentRefused, hN] using hR
          dsimp only
          generalize hKw : ntfn.waitHeadCode = k
          split
          · next hK =>
            have hHead : ntfn.waitHead = some ⟨k⟩ := by
              rw [← Notification.ofLinkCode_waitHeadCode, hKw]
              simp [SeLe4n.ThreadId.ofLinkCode, hK]
            have hBound : boundDeliveryTarget? st nid = none := by
              simp only [boundDeliveryTarget?, hN, hKw, hK, ↓reduceIte]
            have hWait : notificationSignalWaiter? st nid = some ⟨k⟩ := by
              simp only [notificationSignalWaiter?, hN, hHead]
            split
            · next hW =>
              have hS : notificationSignalBoundOnCore nid cap.signalBadge executingCore st =
                  ((wakeThread (storeSignalWoken st nid ⟨k⟩ (ntfnSuccessor? st ⟨k⟩)
                        cap.signalBadge) ⟨k⟩ executingCore).1,
                    .ok (wakeThread (storeSignalWoken st nid ⟨k⟩ (ntfnSuccessor? st ⟨k⟩)
                        cap.signalBadge) ⟨k⟩ executingCore).2) := by
                simp only [notificationSignalBoundOnCore, hBound, notificationSignalOnCore_eq_impl,
                  notificationSignalOnCoreImpl, hN, hHead, hW, ↓reduceIte]
              rw [declassifySignalGeneralR_of_signal ctx tid executingCore cap st nid signaler ntfn
                hT hCur hN hR' _ _ hS]
              split
              · rfl
              · have hCase : signalTaintCaseOf st (some cap) = .toWaiter ⟨k⟩ := by
                  simp only [signalTaintCaseOf, signalTaintCaseOfCap, hT, signalDelivery, hBound,
                    hWait]
                have hWk : signalWokenThread? st nid = some ⟨k⟩ := by
                  simp only [signalWokenThread?, hBound, hN, Option.bind_some, hHead]
                rw [withTaintWordsAt_eq, withTaintWordsAt_eq, hCase]
                simp only [donateToSignalled, hWk]
                rw [declassifySignalWoken_eq_writes _ _ _ _ _ _ _ _ _ st
                  (ntfnSuccessor?_ne_reserved _ _), ← linkCode_ntfnSuccessor?]
                simp only [declassifySignalWokenPerform, TaintWords.mk_fields]
            · next hW =>
              have hS : notificationSignalBoundOnCore nid cap.signalBadge executingCore st =
                  (st, .error .objectNotFound) := by
                simp only [notificationSignalBoundOnCore, hBound, notificationSignalOnCore_eq_impl,
                  notificationSignalOnCoreImpl, hN, hHead, hW, Bool.false_eq_true, ↓reduceIte]
              rw [declassifySignalGeneralR_of_signal_error ctx tid executingCore cap st nid
                signaler ntfn hT hCur hN hR' _ _ hS]
          · next hK0 =>
            have hK0 : k = 0 := Classical.byContradiction hK0
            have hHead : ntfn.waitHead = none := by
              rw [← Notification.ofLinkCode_waitHeadCode, hKw, hK0]; rfl
            split
            · next t epId hBT =>
              have hWait := notificationSignalWaiter?_of_boundDeliveryTarget st nid t epId hBT
              have hWk : signalWokenThread? st nid = some t := by
                simp only [signalWokenThread?, hBT]
              split
              · next ep hE0 =>
                have hE : st.objects[epId]? = some (.endpoint ep) := hE0
                split
                · next tcb hTt =>
                  have hS := notificationSignalBoundOnCore_bound_written nid cap.signalBadge
                    executingCore st t epId ep tcb hBT hE hTt
                  split
                  · next h0 =>
                    rw [if_pos h0] at hS
                    rw [declassifySignalGeneralR_of_signal ctx tid executingCore cap st nid
                      signaler ntfn hT hCur hN hR' _ _ hS]
                    split
                    · rfl
                    · have hCase : signalTaintCaseOf st (some cap) = .toBound t := by
                        simp only [signalTaintCaseOf, signalTaintCaseOfCap, hT, signalDelivery, hBT]
                      rw [withTaintWordsAt_eq, withTaintWordsAt_eq, hCase]
                      simp only [donateToSignalled, hWk, declassifySignalBoundPerform,
                        declassifySignalBoundWrites, storeQueueRemove_eq_words,
                        maybeDonateSchedContextFast_eq,
                        TaintWords.mk_fields]
                  · next h0 =>
                    rw [if_neg h0] at hS
                    rw [declassifySignalGeneralR_of_signal_error ctx tid executingCore cap st nid
                      signaler ntfn hT hCur hN hR' _ _ hS]
                · next hTt =>
                  exfalso
                  obtain ⟨tcb, hT', -⟩ := boundDeliveryTarget?_some _ _ _ _ hBT
                  rw [hTt] at hT'; cases hT'
              · next o hNotEp hO =>
                have hS : notificationSignalBoundOnCore nid cap.signalBadge executingCore st =
                    (st, .error (.invalidCapability 0)) := by
                  unfold notificationSignalBoundOnCore
                  rw [hBT]
                  dsimp only
                  unfold endpointQueueRemoveDual
                  rw [hO]
                  cases o with
                  | endpoint ep => exact absurd rfl (hNotEp ep)
                  | _ => rfl
                rw [declassifySignalGeneralR_of_signal_error ctx tid executingCore cap st nid
                  signaler ntfn hT hCur hN hR' _ _ hS]
              · next hO =>
                have hS : notificationSignalBoundOnCore nid cap.signalBadge executingCore st =
                    (st, .error .objectNotFound) := by
                  unfold notificationSignalBoundOnCore
                  rw [hBT]
                  dsimp only
                  unfold endpointQueueRemoveDual
                  rw [hO]
                rw [declassifySignalGeneralR_of_signal_error ctx tid executingCore cap st nid
                  signaler ntfn hT hCur hN hR' _ _ hS]
            · next hBT =>
              have hWait : notificationSignalWaiter? st nid = none := by
                simp only [notificationSignalWaiter?, hN, hHead]
              have hWk : signalWokenThread? st nid = none := by
                simp only [signalWokenThread?, hBT, hN, Option.bind_some, hHead]
              have hS : notificationSignalBoundOnCore nid cap.signalBadge executingCore st =
                  (storeSignalPending st nid cap.signalBadge, .ok none) := by
                simp only [notificationSignalBoundOnCore, hBT, notificationSignalOnCore_eq_impl,
                  notificationSignalOnCoreImpl, hN, hHead]
              rw [declassifySignalGeneralR_of_signal ctx tid executingCore cap st nid signaler ntfn
                hT hCur hN hR' _ _ hS]
              split
              · rfl
              · have hCase : signalTaintCaseOf st (some cap) = .stored := by
                  simp only [signalTaintCaseOf, signalTaintCaseOfCap, hT, signalDelivery, hBT,
                    hWait]
                rw [withTaintWordsAt_eq, withTaintWordsAt_eq, hCase]
                simp only [donateToSignalled, hWk, declassifySignalStoredPerform,
                  TaintWords.mk_fields]
        · next hNo =>
          exfalso
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hAb
          unfold declassifySignalAbsentRefusal at hAb
          rw [hNo] at hAb
          dsimp only at hAb
          split at hAb <;> simp at hAb
  · next hTgt hCur =>
    simp only [declassifySignalGeneralR, declassifySignalTargetSpec, hTgt,
      notificationSignalDeclassifiedCrossCoreDispatch, notificationSignalDeclassifiedOnCore, hCur]
  · next hNo1 hNo2 =>
    cases hTgt : cap.target with
    | object nid =>
      cases hCur : st.scheduler.currentOnCore executingCore with
      | none => exact absurd hCur (hNo2 nid hTgt)
      | some a => exact absurd hCur (hNo1 nid a hTgt)
    | _ => simp only [declassifySignalGeneralR, declassifySignalTargetSpec, hTgt]

/-- **`.declassifySignal` behind its operand check**: the idle-object check, the
audit-trail type and the trail's right of the classic lookup, then the
notification it signals, extra capability 0, resolved allocation-free
(`resolveDeclassifySignalTargetK`), then the arm on it
(`declassifySignalTargetArmR`; `declassifySignalOperandArmR_eq`). -/
@[inline] def declassifySignalOperandArmR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) :
    Option Capability → RefusalCarrying Unit :=
  fun operand st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
      if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
      else if !syscallTargetAccepted .declassifySignal st cap then .error (.invalidCapability 0, st)
      else if cap.admitsRight (syscallRequiredRight .declassifySignal) then
        resolveDeclassifySignalTargetK tid xc st (fun e => .error (e, st))
          (fun ncap _ => declassifySignalTargetArmR ctx tid executingCore ncap st)
      else .error (syscallMissingRightError .declassifySignal, st)

/-- What `resolveDeclassifySignalTarget` answers is extra capability 0's
capability, as the taint planner reads it. -/
theorem resolveDeclassifySignalTarget_ok (tid : SeLe4n.ThreadId) (xc : Nat) (st : SystemState)
    (cap : Capability) (oid : SeLe4n.ObjId)
    (h : resolveDeclassifySignalTarget tid xc st = .ok (cap, oid)) :
    ∃ addr, callerExtraCapAddr? st tid xc 0 = some addr ∧
      syscallOperandCap? st tid addr = some cap := by
  unfold resolveDeclassifySignalTarget at h
  cases hD : resolveDeclassifyTarget tid xc st with
  | error e => rw [hD] at h; cases h
  | ok d =>
    obtain ⟨dcap, did⟩ := d
    rw [hD] at h
    simp only at h
    split at h
    · cases h
      obtain ⟨addr, hA, hO, -, -⟩ := resolveDeclassifyTarget_ok tid xc st _ _ hD
      exact ⟨addr, hA, hO⟩
    · cases h

/-- `.declassifySignal` behind its operand check is the specification's arm and
taint step, on every capability the operand resolves to. -/
theorem declassifySignalOperandArmR_eq (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSid : decoded.syscallId = .declassifySignal)
    (hRegs : Architecture.SyscallArgDecode.MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : decoded.msgInfo.length = routedLength regs)
    (st : SystemState) (tcb : TCB) (ref : CSpaceAddr)
    (hTcb : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRef : lookupSlot tcb decoded.capAddr st = .ok ref) :
    declassifySignalOperandArmR ctx tid executingCore decoded.msgInfo.extraCaps
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
        (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
        st.declassificationAudit.length st.declassificationTaint) st := by
  rw [show st.declassificationAuditEpoch = st.declassificationAudit.epochWord.toNat from rfl,
    show st.declassificationAudit.length = st.declassificationAudit.lengthWord.toNat from rfl]
  simp only [dispatchCheckedArmThenTaint_of_ne (decoded := decoded) (by rw [hSid]; decide), RefusalCarrying.ofKernel, hSid,
    syscallInvokeTyped, syscallResolveCap, SyscallGate.lookupSlot_mk, hRef,
    declassifySignalTaintStep_eq st tid decoded hSid _ _ _ _ _ (decode_taintWordsAt st tid.toObjId)
      (decode_taintWordsAt st _),
    declassifyPlanOperand?_of_resolved st tid decoded.capAddr decoded.msgInfo.extraCaps tcb ref hTcb hRef]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [declassifySignalOperandArmR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    by_cases hType : syscallTargetAccepted .declassifySignal st cap = false
    · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    replace hType : syscallTargetAccepted .declassifySignal st cap = true := by simpa using hType
    by_cases hRight : cap.admitsRight (syscallRequiredRight .declassifySignal) = true
    · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]
      have hSpec := dispatchWithCapChecked_eq_auditedArmSpec ctx decoded regs tid executingCore
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } cap
        (by rw [hSid]; rfl) hRegs hLen rfl
      rw [hSid] at hSpec
      rw [hSpec]
      obtain ⟨code, hTc⟩ := auditTrail_of_declassifyAccepted (.inr rfl) hType
      rw [auditedArmSpec_declassifySignal_trail ctx decoded.capAddr regs tid executingCore _ cap st
        code hTc, resolveDeclassifySignalTargetK_eq]
      cases hR : resolveDeclassifySignalTarget tid decoded.msgInfo.extraCaps st with
      | error e => rfl
      | ok r =>
        obtain ⟨ncap, oid⟩ := r
        obtain ⟨addr, hA, hO⟩ := resolveDeclassifySignalTarget_ok tid _ st ncap oid hR
        simp only [hA, hO]
        rw [declassifySignalTargetArmR_eq]
        unfold declassifySignalGeneralR
        rcases declassifySignalTargetSpec ctx executingCore ncap st with _ | ⟨⟨⟩, post⟩ <;> rfl
    · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-! ## The routed dispatch -/

/-- A routed declassification or audit call's arm behind the operand check. -/
@[inline] def auditedOperandArmR (ctx : LabelingContext) (sid : SyscallId)
    (regs : SeLe4n.RegisterFile) (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : Option Capability → RefusalCarrying Unit :=
  match sid with
  | .declassify => declassifyOperandArmR ctx tid executingCore xc
  | .declassifySignal => declassifySignalOperandArmR ctx tid executingCore xc
  | .auditRead => auditReadOperandArmR ctx regs capAddr tid executingCore
  | .auditDrain => auditDrainOperandArmR ctx regs capAddr tid executingCore
  | _ => fun _ st => .error (.illegalState, st)

/-- `dispatchSyscallChecked` for a routed declassification or audit call, its
operand address, syscall and arguments read from the caller's register file
(`dispatchAuditedCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchAuditedCheckedR (ctx : LabelingContext) (sid : SyscallId)
    (capAddr : SeLe4n.CPtr) (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (auditedOperandArmR ctx sid regs capAddr tid executingCore xc)

theorem dispatchAuditedCheckedR_eq (ctx : LabelingContext) (decoded : SyscallDecodeResult)
    (regs : SeLe4n.RegisterFile) (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hRouted : routedAudited decoded.syscallId = true)
    (hRegs : Architecture.SyscallArgDecode.MsgRegsAgreeBelow decoded.msgRegs
      (SeLe4n.arm64DefaultLayout.msgRegs.map (readReg regs)) 4)
    (hLen : decoded.msgInfo.length = routedLength regs) :
    dispatchAuditedCheckedR ctx decoded.syscallId decoded.capAddr regs tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) := by
  have hNotYield : decoded.syscallId ≠ .yield := by
    intro h; rw [h] at hRouted; cases hRouted
  apply dispatchOperandCheckedR_eq ctx decoded tid executingCore _ hNotYield
    (hNR := fun h => by rw [h] at hRouted; cases hRouted)
  intro st tcb ref hTcb hRef
  rcases hs : decoded.syscallId <;> rw [hs] at hRouted <;>
    simp only [routedAudited, Bool.false_eq_true] at hRouted <;>
    simp only [auditedOperandArmR, syscallExtraCapCount, syscallReceivesOnCap, Bool.false_eq_true,
      ↓reduceIte]
  all_goals first
    | (have h := declassifyOperandArmR_eq ctx decoded regs tid executingCore hs hRegs hLen st tcb
        ref hTcb hRef
       rw [hs] at h; exact h)
    | (have h := declassifySignalOperandArmR_eq ctx decoded regs tid executingCore hs hRegs hLen st tcb
        ref hTcb hRef
       rw [hs] at h; exact h)
    | (have h := auditReadOperandArmR_eq ctx decoded regs tid executingCore hs hRegs hLen st tcb
        ref hRef
       rw [hs] at h; exact h)
    | (have h := auditDrainOperandArmR_eq ctx decoded regs tid executingCore hs hRegs hLen st tcb
        ref hRef
       rw [hs] at h; exact h)

end SeLe4n.Kernel
