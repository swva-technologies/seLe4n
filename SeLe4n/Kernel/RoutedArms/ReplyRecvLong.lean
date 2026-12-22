-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.RoutedArms.ReplyRecv

/-!
# The long reply-receive route's arm, out of line

The routed entry's `.replyRecvLong` arm (`syscallEntryCheckedK`): a
reply-receive of more than the inline words, as its own function, read and
filled as the long reply's (`replyRecvLongRoutedArm`): slot 0 read, the
reply-receive dispatched through its long arm in continuation form
(`replyRecvRoutedArmK`, `replyRecvLongOperandArmThenTaintR`'s), every refusal
told apart in the one decoder (`replyRecvRoutedRefusal`), on the state it is
handed, its
receive capability read after the reply where the reply answers and the entry
refuses it (`replyRecvOperandCheckedKW`).  The
replier's TCB is read here, off the state the arm is handed.

An overflow slot that does not read clamps the message to its four inline
words, as seL4's `handleInvocation` clamps a message with no IPC buffer, and
the short route's arm runs on it (`replyRecvRoutedArm`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The long reply-receive arm**: slot 0 read, then the
reply-receive's operand dispatch on the state it is handed; a refusal reported
under the entry's resolved or lookup continuation as the dispatch told them
apart, a result under the first. -/
@[noinline] def replyRecvLongRoutedArm (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (xc : Nat) (length extraCaps label : Nat) (st : SystemState) :
    SystemState :=
  match st.getObject? tid.toObjId with
  | some (.tcb tcb) =>
      SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
        (fun _ => replyRecvRoutedArm ctx executingCore tid capWord xc 4 extraCaps label st)
        (fun _ => replyRecvOperandCheckedKW ctx (SeLe4n.CPtr.ofWord capWord) tid executingCore xc
                  (fun c s noCap => replyRecvRoutedArmK ctx executingCore tid capWord
                    tcb.registerContext
                    (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
                    (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
                        true length extraCaps label
                    (fun cap => endpointReplyRecvLongCheckedArmR ctx tcb.registerContext length
                      extraCaps label tid executingCore cap) c s noCap)
                  st entryReportGeneral
                  entryReportLookupAtW
                  (replyRecvRoutedRefusalL ctx executingCore tid capWord tcb.registerContext
                    (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
                    (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
                    true length extraCaps
                        label)
                  (replyRecvRoutedRefusalAtW ctx executingCore tid capWord tcb.registerContext
                    (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
                    (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
                    true length extraCaps
                        label)
                  (fun cap s => replyRecvRoutedRefusalFlow ctx executingCore tid capWord
                    tcb.registerContext
                    (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
                    (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
                        true length extraCaps label
                    (receiveTaintSourceCode s cap) s))
  | _ => entryReportGeneral (.error (.illegalState, st))

/-- **The long reply-receive arm is the specification's routed reply-receive**
(`replyRecvRoutedK`) in each of the overflow read's continuations, on a running
caller. -/
theorem replyRecvLongRoutedArm_eq (ctx : LabelingContext) (executingCore : Concurrency.CoreId)
    (tid : SeLe4n.ThreadId) (capWord : UInt64) (length extraCaps label : Nat)
    (st : SystemState) (hCur : st.scheduler.currentOnCore executingCore = some tid)
    (hRq : ReplyFrameCounted st tid) (hL4 : 4 ≤ length) (hMax : length ≤ maxMessageRegisters)
    (hRt : ∀ tcb, st.getObject? tid.toObjId = some (.tcb tcb) → ∃ op capAddr mi,
      Architecture.RegisterDecode.registerRoutedSyscall op SeLe4n.arm64DefaultLayout
        tcb.registerContext 32 = .replyRecvLong capAddr mi ∧
      mi.length = length ∧ mi.extraCaps = extraCaps ∧ mi.label = label) :
    replyRecvLongRoutedArm ctx executingCore tid capWord 0 length extraCaps label st =
      match st.getObject? tid.toObjId with
      | some (.tcb tcb) =>
        SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK st tid 0
          (fun _ => replyRecvRoutedArm ctx executingCore tid capWord 0 4 extraCaps label st)
          (fun _ => replyRecvRoutedK ctx
            (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord capWord)
              (longReplyRegs st tid tcb.registerContext length)
              (SeLe4n.CPtr.ofWord
                (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
              length extraCaps label)
            tid executingCore st entryReportResolved entryReportLookupFor
            (dispatchOperandCheckedK .replyRecv (SeLe4n.CPtr.ofWord capWord) tid executingCore 0
              (replyRecvLongOperandArmThenTaintR ctx tcb.registerContext length extraCaps label
                tid executingCore (syscallRequiredRight .replyRecv))
              st entryReportGeneral
              (replyLookupRefusal true tid (replyRecvReplyAddr tcb.registerContext)
                entryReportResolved
                (entryReportLookupAt (replyRecvReplyAddr tcb.registerContext).word))
              entryReportLookupFor))
      | _ => entryReportGeneral (.error (.illegalState, st)) := by
  unfold replyRecvLongRoutedArm
  cases hT : st.getObject? tid.toObjId with
  | none => rfl
  | some o =>
    cases o with
    | tcb tcb =>
      dsimp only
      rw [SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq,
        SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMrK_eq]
      cases h0 : SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferReadMr st tid 0 with
      | error _ => rfl
      | ok w0 =>
      dsimp only
      have hRead := SeLe4n.Kernel.Architecture.IpcBufferRead.ipcBufferOverflowReadable
        (n := length - 4)
        (by unfold SeLe4n.Kernel.Architecture.IpcBufferRead.maxOverflowSlots; omega) ⟨w0, h0⟩
      obtain ⟨op, capAddr', mi, hRtT, hl, he, hb⟩ := hRt tcb hT
      refine (replyRecvOperandCheckedKW_eq ctx
        (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord capWord)
          (longReplyRegs st tid tcb.registerContext length)
          (SeLe4n.CPtr.ofWord
            (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
          length extraCaps label) tid executingCore 0
        (replyRecvLongOperandArmThenTaintR ctx tcb.registerContext length extraCaps label
          tid executingCore (syscallRequiredRight .replyRecv))
        _ st _ (entryReportPushOk 1)
        (replyLookupRefusalW true tid (replyRecvReplyAddr tcb.registerContext)
          (entryReportPushErrorW 1)
          (entryReportPushLookupAtW (replyRecvReplyAddr tcb.registerContext).word))
        entryReportLookup _
        (replyRecvAfterReplyRouted ctx executingCore tid capWord tcb.registerContext
          (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
          (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
          true length extraCaps label) _
              _ _
        (fun rid c b g => replyRecvAfterReplyRoute ctx executingCore tid capWord
          tcb.registerContext
          (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
          (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
          true length
              extraCaps label rid c b g st)
        tcb ?hK rfl hT rfl
        (fun cap hRes hG => replyRecvLongOperandArmThenTaintR_gateRefused ctx _ _ _ _ _ _ cap st
          hRes hG)
        (fun fb => replyRecvAfterReplyOr_eq ctx
          (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord capWord)
            (longReplyRegs st tid tcb.registerContext length)
            (SeLe4n.CPtr.ofWord
              (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
            length extraCaps label) tid tcb st
          (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg) fb _ hT
          rfl) rfl rfl
        (fun cap hRes hG hF => by
          unfold replyRecvRoutedRefusalFlow
          rw [replyRecvLongRoutedArmK_flowRefused ctx executingCore tid capWord tcb.registerContext
            (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
            (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
            length extraCaps label cap st
                hRes hG hF])).trans ?_
      case hK =>
        funext c s noCap
        exact replyRecvLongRoutedArmK_eq ctx executingCore tid capWord tcb.registerContext
          (rootHeldOf tcb.cspaceRootCap) (rootNodeOf tcb.cspaceRootCap)
          (rootGuardOf tcb.cspaceRootCap) (rootGuardSizeOf tcb.cspaceRootCap)
          length extraCaps label c s noCap
      have hIs : (st.scheduler.currentOnCore executingCore).isEqSome tid = true :=
        (threadId_isEqSome_iff _ _).2 hCur
      rw [hIs, dispatchOperandCheckedKW_reportReply]
      cases hR : replyRecvRefusedOnEntry? ctx
          (replyRecvRoutedDecode (SeLe4n.CPtr.ofWord capWord)
            (longReplyRegs st tid tcb.registerContext length)
            (SeLe4n.CPtr.ofWord
              (SeLe4n.readRegWord tcb.registerContext SeLe4n.arm64DefaultLayout.replyReg))
            length extraCaps label) tid st with
      | none =>
        rw [replyRecvRoutedK_of_none hR]
        rfl
      | some q =>
        obtain ⟨gate, rid, c, b, g⟩ := q
        dsimp only [replyRecvRefusedOnEntryThen]
        rw [if_pos rfl]
        exact replyRecvAfterReplyRoute_routedK ctx executingCore tid capWord tcb true length
          extraCaps label st gate rid c b g _ hT hR hIs (fun h => by cases h)
          (fun _ => ⟨hL4, hMax, by
            rw [show st.getTcb? tid = some tcb by
              rw [SystemState.getObject?_eq_getElem] at hT
              simp only [SystemState.getTcb?, hT]]; rfl,
            fun stcb hS => by rw [hRq stcb hS, frameOf hT stcb hS]⟩)
          (fun _ => ⟨op, capAddr', mi, hRtT, hl, he, hb, hRead, frameOf hT⟩)
    | _ => rfl

end SeLe4n.Kernel
