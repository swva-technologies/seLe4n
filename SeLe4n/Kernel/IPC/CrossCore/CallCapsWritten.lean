/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.CrossCore.CallWritten
import SeLe4n.Kernel.IPC.CrossCore.CallCapsDelivered
import SeLe4n.Kernel.IPC.CrossCore.LongCapsDelivered

/-!
# A linking call that transfers capabilities and lends its context, delivered

seL4's `sendIPC` for a call to a passive server runs `doIPCTransfer` (the
message and its capabilities) and then `reply_push`, which lends the caller's
scheduling context to the server.  The specification's dispatch runs the
rendezvous, the transfer, then the donation and the server's priority walk
(`endpointCallCrossCoreDispatch_linkCaps_ok`).  Here the rendezvous is written
in place, the transfer runs in place (`capTransferK`), then the donation, the
replenishment's migration and the walk, and the frame carrying the transfer's
report is written last.  The lending rendezvous is the plain one's compiled
code with its `donate` word set (`performCallCapsDelivered`, which then ends
in `finishCallCapsDonating`, and their long forms), so the transfer's code is emitted once.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model SeLe4n.Kernel.RobinHood
open Architecture.RegisterDecode

/-- **The staged donating call that transfers capabilities is the delivered
one**, for a message of at most four words read in the caller's registers. -/
theorem callRendezvousDonatingCaps_eq_delivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (scId : SeLe4n.SchedContextId) (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (ctcb rt : TCB)
    (count : Nat) (hNe : caller ≠ r)
    (hSz : Architecture.regMessageLength layout len ≤ 4)
    (hNext : next ≠ some ⟨0⟩) :
    (match receiveTransferCaps (frameCapRequestOf st ctcb count) (some endpointId)
        (capTargetOf st rt)
        (storeCallRendezvous st endpointId caller r next rid
          { registers := Architecture.regMessageBody layout rf len,
            badge := SeLe4n.Badge.opt badgeWord badged } core) with
      | .ok (s, st'') =>
        Architecture.stageWokenDelivery
          (PriorityInheritance.propagatePipChainCrossCore (migrateSchedContextReplenishment
            (donateSchedContextInPlace st'' caller r scId) scId donorHome doneeHome) r core).1
          (some r) s.capInfo
      | .error _ => st) =
      performCallCapsDelivered st endpointId caller r (ThreadId.linkCode next) rid layout rf len
        badgeWord badged core ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
          ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize count
        rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize true scId donorHome doneeHome := by
  have hA := ipcBufferReadsAgree_storeCallRendezvousReady st endpointId caller r
    (ThreadId.linkCode next) rid core
  unfold performCallCapsDelivered
  have hK := capTransferK_eq
    (storeCallRendezvousReady st endpointId caller r (ThreadId.linkCode next) rid core)
    endpointId ctcb count rt (fun i Y => if true then
      finishCallCapsDonating i Y caller r scId donorHome doneeHome core layout rf len badgeWord
        badged
    else finishCallCaps i Y r core layout rf len badgeWord badged)
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf,
    storeCallRendezvous_eq_hold _ _ _ _ _ _ _ _ hNe hNext]
  generalize storeCallRendezvousReady st endpointId caller r (ThreadId.linkCode next) rid core = X
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ X]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st ctcb count)
    (some endpointId) (capTargetOf st rt) X
  rw [hT]
  simp only [mapStepState]
  rw [donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ (Ne.symm hNe),
    migrateSchedContextReplenishment_mapTcbInPlace,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _, Architecture.stageWokenDelivery_some,
    stageDeliveredMessage_holdMessage_caps _ _ _ _
      (by rw [Architecture.regMessageBody_size]; exact hSz),
    returnFrameOfMessage_regMessageBody_caps]
  rfl

/-- **The staged long donating call that transfers capabilities is the
delivered one**. -/
theorem callRendezvousDonatingCaps_eq_deliveredLong (st : SystemState)
    (endpointId : SeLe4n.ObjId) (caller r : SeLe4n.ThreadId) (next : Option SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : Concurrency.CoreId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (ctcb rt : TCB)
    (count : Nat) (hNe : caller ≠ r)
    (hSize : layout.msgRegs.size = 4) (hLen : 4 ≤ len)
    (hNext : next ≠ some ⟨0⟩) :
    (match receiveTransferCaps (frameCapRequestOf st ctcb count) (some endpointId)
        (capTargetOf st rt)
        (storeCallRendezvous st endpointId caller r next rid
          (longSendMessage layout rf st caller len (SeLe4n.Badge.opt badgeWord badged)) core) with
      | .ok (s, st'') =>
        Architecture.stageWokenDelivery
          (PriorityInheritance.propagatePipChainCrossCore (migrateSchedContextReplenishment
            (donateSchedContextInPlace st'' caller r scId) scId donorHome doneeHome) r core).1
          (some r) s.capInfo
      | .error _ => st) =
      performCallCapsDeliveredLong st endpointId caller r (ThreadId.linkCode next) rid layout rf
        len badgeWord badged core ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
          ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize count
        rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize true scId donorHome doneeHome := by
  have hA := ipcBufferReadsAgree_storeCallRendezvousReady st endpointId caller r
    (ThreadId.linkCode next) rid core
  unfold performCallCapsDeliveredLong
  have hK := capTransferK_eq
    (storeCallRendezvousReady st endpointId caller r (ThreadId.linkCode next) rid core)
    endpointId ctcb count rt
    (fun i Y => if true then
      finishCallCapsDonatingLong i Y caller r scId donorHome doneeHome core layout rf len
        badgeWord badged
    else finishCallCapsLong i Y r core layout rf len caller badgeWord badged)
  rw [hK, hA.frameCapRequestOf, hA.capTargetOf,
    storeCallRendezvous_eq_hold _ _ _ _ _ _ _ _ hNe hNext]
  generalize storeCallRendezvousReady st endpointId caller r (ThreadId.linkCode next) rid core = X
    at hA
  rw [receiveTransferCaps_mapTcbInPlace (LinkBlindWrite.withMessageSlots _ _ _) r _ _ _ X]
  obtain ⟨s, Y1, hT⟩ := receiveTransferCaps_ok (frameCapRequestOf st ctcb count)
    (some endpointId) (capTargetOf st rt) X
  have hAY1 : ipcWordReadsAgree Y1 st :=
    (ipcWordReadsAgree_receiveTransferCaps _ _ _ hT).trans hA.words
  rw [hT]
  simp only [mapStepState]
  rw [donateSchedContextInPlace_msg _ _ _ _ _ _ _ _ (Ne.symm hNe),
    migrateSchedContextReplenishment_mapTcbInPlace,
    propagatePipChainCrossCore_msg _ _ _ _ _ _ _, Architecture.stageWokenDelivery_some]
  exact (deliverLongCapsFrame_eq (PriorityInheritance.propagatePipChainCrossCore
    (migrateSchedContextReplenishment (donateSchedContextInPlace Y1 caller r scId) scId
      donorHome doneeHome) r core).1 st r caller layout rf len badgeWord badged s.capInfo
    (((ipcBufferReadsAgree_propagatePipChainCrossCore _ r core).trans
      (ipcBufferReadsAgree_migrateDonateInPlace _ caller r scId donorHome doneeHome)).words.trans
      hAY1)
    hSize hLen).symm

/-! ### The linking call that transfers capabilities, written in place -/

/-- **The call-with-capabilities arm's linking rendezvous, written in place**:
the donating rendezvous where the server holds no context and the caller runs
on one, the plain one otherwise, each with its transfer and delivered into the
server's registers for a message of at most four words. -/
@[inline] def callLinkCapsDelivered (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  performCallCapsDelivered st endpointId caller r rt.queueNextCode rid layout rf len
    badgeWord badged core svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    (rt.scBindingScCode == 0 && (callerScId st caller).word != 0) (callerScId st caller)
    (determineTargetCore st caller) (determineTargetCore st r)

/-- The transfer's report and state, once its total form is read off. -/
theorem receiveTransferCapsDone_of_ok {req : Option (Capability × Array SeLe4n.CPtr)}
    {ep : Option SeLe4n.ObjId} {tgt : Option (TCB × Option CSpaceAddr)} {Z Y : SystemState}
    {s : CapTransferSummary} (h : receiveTransferCaps req ep tgt Z = .ok (s, Y)) :
    receiveTransferCapsDone req ep tgt Z = (s, Y) := by
  have e := receiveTransferCaps_eq_done req ep tgt Z
  rw [h] at e
  exact (Except.ok.inj e).symm

/-- `callLinkCapsDelivered` is the linking call's written state with its
transfer, staged. -/
theorem callLinkCapsDelivered_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (ctcb : TCB)
    (count : Nat)
    (hT : st.getTcb? r = some rt) (hRR : r.isReserved = false)
    (hCR : caller.isReserved = false) (hNe : caller ≠ r)
    (hSz : Architecture.regMessageLength layout len ≤ 4) :
    callLinkCapsDelivered st endpointId caller r rt rid layout rf len badgeWord badged core
        ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
        ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize count
        rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize =
      Architecture.stageWokenDelivery
        (callLinkCapsWritten st caller r core
          (receiveTransferCapsDone (frameCapRequestOf st ctcb count) (some endpointId)
            (capTargetOf st rt) (storeCallRendezvous st endpointId caller r rt.queueNext rid
              { registers := Architecture.regMessageBody layout rf len,
                badge := SeLe4n.Badge.opt badgeWord badged } core)).2)
        (some r)
        (receiveTransferCapsDone (frameCapRequestOf st ctcb count) (some endpointId)
          (capTargetOf st rt) (storeCallRendezvous st endpointId caller r rt.queueNext rid
            { registers := Architecture.regMessageBody layout rf len,
              badge := SeLe4n.Badge.opt badgeWord badged } core)).1.capInfo := by
  obtain ⟨s, Y, hOk⟩ := receiveTransferCaps_ok (frameCapRequestOf st ctcb count)
    (some endpointId) (capTargetOf st rt) (storeCallRendezvous st endpointId caller r
      rt.queueNext rid
      { registers := Architecture.regMessageBody layout rf len, badge := SeLe4n.Badge.opt badgeWord badged }
      core)
  rw [receiveTransferCapsDone_of_ok hOk]
  unfold callLinkCapsDelivered callLinkCapsWritten
  rw [callDonationSchedContext?_eq_code hT hRR hCR]
  cases hc : (rt.scBindingScCode == 0 && (callerScId st caller).word != 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := callRendezvousCaps_eq_delivered st endpointId caller r rt.queueNext rid layout rf
      len badgeWord badged core ctcb rt count (callerScId st caller)
      (determineTargetCore st caller) (determineTargetCore st r) hNe hSz
      (TCB.queueNext_ne_reserved _)
    rw [hOk, TCB.linkCode_queueNext] at h
    exact h.symm
  · simp only [↓reduceIte]
    have h := callRendezvousDonatingCaps_eq_delivered st endpointId caller r rt.queueNext rid
      (callerScId st caller) (determineTargetCore st caller) (determineTargetCore st r) layout rf
      len badgeWord badged core ctcb rt count hNe hSz (TCB.queueNext_ne_reserved _)
    rw [hOk, TCB.linkCode_queueNext] at h
    exact h.symm

/-- The long form of `callLinkCapsDelivered`. -/
@[inline] def callLinkCapsDeliveredLong (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId)
    (svf : SeLe4n.ObjId) (svr : AccessRightSet) (sb : SeLe4n.VAddr)
    (srn : SeLe4n.ObjId) (srg : UInt64) (srz : UInt8) (count : Nat)
    (rvf : SeLe4n.ObjId) (rvr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rrn : SeLe4n.ObjId) (rrg : UInt64) (rrz : UInt8) : SystemState :=
  performCallCapsDeliveredLong st endpointId caller r rt.queueNextCode rid layout rf len
    badgeWord badged core svf svr sb srn srg srz count rvf rvr rb rrn rrg rrz
    (rt.scBindingScCode == 0 && (callerScId st caller).word != 0) (callerScId st caller)
    (determineTargetCore st caller) (determineTargetCore st r)

/-- `callLinkCapsDeliveredLong` is the long linking call's written state with
its transfer, staged. -/
theorem callLinkCapsDeliveredLong_eq (st : SystemState) (endpointId : SeLe4n.ObjId)
    (caller r : SeLe4n.ThreadId) (rt : TCB) (rid : SeLe4n.ReplyId)
    (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) (len : Nat)
    (badgeWord : SeLe4n.Badge) (badged : Bool) (core : Concurrency.CoreId) (ctcb : TCB)
    (count : Nat)
    (hT : st.getTcb? r = some rt) (hRR : r.isReserved = false)
    (hCR : caller.isReserved = false) (hNe : caller ≠ r)
    (hSize : layout.msgRegs.size = 4) (hLen : 4 ≤ len) :
    callLinkCapsDeliveredLong st endpointId caller r rt rid layout rf len badgeWord badged core
        ctcb.bufferFrame ctcb.bufferRights ctcb.ipcBuffer
        ctcb.rootNode ctcb.rootGuard ctcb.rootGuardSize count
        rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize =
      Architecture.stageWokenDelivery
        (callLinkCapsWritten st caller r core
          (receiveTransferCapsDone (frameCapRequestOf st ctcb count) (some endpointId)
            (capTargetOf st rt) (storeCallRendezvous st endpointId caller r rt.queueNext rid
              (longSendMessage layout rf st caller len (SeLe4n.Badge.opt badgeWord badged))
              core)).2)
        (some r)
        (receiveTransferCapsDone (frameCapRequestOf st ctcb count) (some endpointId)
          (capTargetOf st rt) (storeCallRendezvous st endpointId caller r rt.queueNext rid
            (longSendMessage layout rf st caller len (SeLe4n.Badge.opt badgeWord badged))
            core)).1.capInfo := by
  obtain ⟨s, Y, hOk⟩ := receiveTransferCaps_ok (frameCapRequestOf st ctcb count)
    (some endpointId) (capTargetOf st rt) (storeCallRendezvous st endpointId caller r
      rt.queueNext rid (longSendMessage layout rf st caller len
        (SeLe4n.Badge.opt badgeWord badged)) core)
  rw [receiveTransferCapsDone_of_ok hOk]
  unfold callLinkCapsDeliveredLong callLinkCapsWritten
  rw [callDonationSchedContext?_eq_code hT hRR hCR]
  cases hc : (rt.scBindingScCode == 0 && (callerScId st caller).word != 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := callRendezvousCaps_eq_deliveredLong st endpointId caller r rt.queueNext rid layout rf
      len badgeWord badged core ctcb rt count (callerScId st caller)
      (determineTargetCore st caller) (determineTargetCore st r) hNe hSize hLen
      (TCB.queueNext_ne_reserved _)
    rw [hOk, TCB.linkCode_queueNext] at h
    exact h.symm
  · simp only [↓reduceIte]
    have h := callRendezvousDonatingCaps_eq_deliveredLong st endpointId caller r rt.queueNext rid
      (callerScId st caller) (determineTargetCore st caller) (determineTargetCore st r) layout rf
      len badgeWord badged core ctcb rt count hNe hSize hLen (TCB.queueNext_ne_reserved _)
    rw [hOk, TCB.linkCode_queueNext] at h
    exact h.symm

end SeLe4n.Kernel
