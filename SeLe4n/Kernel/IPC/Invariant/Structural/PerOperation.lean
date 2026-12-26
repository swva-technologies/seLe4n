-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.CallReplyRecv
import SeLe4n.Kernel.IPC.Invariant.NotificationPreservation
import SeLe4n.Kernel.IPC.Invariant.WaitingThreadHelpers
import SeLe4n.Kernel.IPC.Invariant.Structural.StoreObjectFrame
import SeLe4n.Kernel.IPC.Invariant.ReadViewAgreement

/-! # IPC Structural Preservation — Part 4 (PerOperation)

Extracted from `SeLe4n.Kernel.IPC.Invariant.Structural` as part of
AN3-C (IPC-M02 / Theme 4.7) to keep each module under the
2000-LOC maintenance ceiling. Declarations are unchanged in order,
content, and proof; only the file boundary has moved. The parent
`Structural.lean` re-exports every child so all existing
`import SeLe4n.Kernel.IPC.Invariant.Structural` consumers continue
to typecheck without modification.

Contains the final per-operation preservation cluster: the M3-E4
WithCaps `dualQueueSystemInvariant` preservation family, the
notification-moved stub comments, and the V3-G / V3-G4 per-operation
preservation witnesses for `endpointSendDual` / `endpointReceiveDual` /
`endpointCall` / `endpointReply`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- WS-RR RR3.11: badge well-formedness frames, relocated from
-- `Capability/Invariant/Preservation/BadgeIpcCapsAndCdtMaps.lean` (which is
-- downstream of this module) so the `*WithCaps` `ipcInvariantFull` bundles can
-- **establish** `badgeWellFormed` rather than thread it on their post-state.
-- Names, statements and proofs are unchanged by the move.
-- ============================================================================

/-- WS-F5/D1d: Storing a CNode preserves `notificationBadgesWellFormed`.
CNode stores never modify notification objects. -/
theorem storeObject_cnode_preserves_notificationBadgesWellFormed
    (st st' : SystemState) (targetId : SeLe4n.ObjId) (cn : CNode)
    (hInv : notificationBadgesWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject targetId (.cnode cn) st = .ok ((), st')) :
    notificationBadgesWellFormed st' :=
  storeObject_nonNotification_preserves_notificationBadgesWellFormed
    st st' targetId _ hInv hObjInv hStore (fun ntfn h => by cases h)

/-- WS-F5/D1d: Storing a CNode with all-valid badges preserves
`capabilityBadgesWellFormed`. -/
theorem storeObject_cnode_preserves_capabilityBadgesWellFormed
    (st st' : SystemState) (targetId : SeLe4n.ObjId) (cn : CNode)
    (hInv : capabilityBadgesWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject targetId (.cnode cn) st = .ok ((), st'))
    (hValid : ∀ slot cap badge, cn.lookup slot = some cap →
      cap.badge = some badge → badge.valid) :
    capabilityBadgesWellFormed st' := by
  intro oid cn' slot cap badge hObj hLookup hBadge
  by_cases hEq : oid = targetId
  · subst hEq; rw [storeObject_objects_eq st st' oid _ hObjInv hStore] at hObj
    cases hObj; exact hValid slot cap badge hLookup hBadge
  · exact hInv oid cn' slot cap badge
      ((storeObject_objects_ne st st' targetId oid _ hEq hObjInv hStore).symm.trans hObj)
      hLookup hBadge

theorem badgeWellFormed_of_objects_eq
    (st st' : SystemState)
    (hObj : st'.objects = st.objects)
    (hInv : badgeWellFormed st) :
    badgeWellFormed st' :=
  ⟨fun oid ntfn badge hLk hP => hInv.1 oid ntfn badge (by rw [hObj] at hLk; exact hLk) hP,
   fun oid cn slot cap badge hLk hS hB => hInv.2 oid cn slot cap badge (by rw [hObj] at hLk; exact hLk) hS hB⟩

/-- `badgeWellFormed` reads no derivation link, so it carries across a step that
rewrites objects only in their slots' links. -/
theorem badgeWellFormed_of_agreeOffDerivationLinks {st st' : SystemState}
    (h : SystemState.objectsAgreeOffDerivationLinks st' st) (hInv : badgeWellFormed st) :
    badgeWellFormed st' :=
  ⟨fun oid ntfn badge hLk hP =>
      hInv.1 oid ntfn badge (h.obj_back hLk (fun _ e => KernelObject.noConfusion e)) hP,
   capabilityBadgesWellFormed_of_slotCap_back hInv.2 fun _ _ hO =>
      let ⟨o, ho, hs, _⟩ := h.obj_slots_back hO; ⟨o, ho, hs⟩⟩

/-- WS-ZA ZA5.4 part 13: a free-index write rewrites no badge, so
`badgeWellFormed` carries across it. -/
theorem setCapFreeIndex_preserves_badgeWellFormed {st : SystemState} {addr : CSpaceAddr}
    {idx : Nat} (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt) :
    badgeWellFormed (setCapFreeIndex st addr idx) := by
  cases hO : st.objects[addr.cnode]? with
  | some o =>
    cases o with
    | cnode cn =>
      have hStore := setCapFreeIndex_eq_storeObject (idx := idx) hO
      refine ⟨storeObject_cnode_preserves_notificationBadgesWellFormed st _ addr.cnode _
          hInv.1 hObjInv hStore,
        storeObject_cnode_preserves_capabilityBadgesWellFormed st _ addr.cnode _
          hInv.2 hObjInv hStore ?_⟩
      intro slot cap badge hL hB
      obtain ⟨c, hc, rfl | rfl⟩ := CNode.lookup_setFreeIndex_back hL
      · exact hInv.2 addr.cnode (.cnode cn) slot _ badge hO hc hB
      · exact hInv.2 addr.cnode (.cnode cn) slot c badge hO hc
          (by rw [← Capability.withFreeIndex_badge c idx]; exact hB)
    | _ => unfold setCapFreeIndex SystemState.storeCNodeWith; simp only [hO]; exact hInv
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; simp only [hO]; exact hInv

/-- Setting a derivation's untyped source full rewrites no badge. -/
theorem untypedSourceSetFull_preserves_badgeWellFormed {st : SystemState} {src : CSpaceAddr}
    {cap : Capability} (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt) :
    badgeWellFormed (untypedSourceSetFull st src cap) :=
  untypedSourceSetFull_of (P := badgeWellFormed) hInv
    fun _ => setCapFreeIndex_preserves_badgeWellFormed hInv hObjInv

-- ============================================================================
-- IPC de-threading D8: cap-transfer `badgeWellFormed` frame.
-- `ipcUnwrapCaps` inserts the message caps into the receiver's CSpace, so it is
-- the one cap-transfer step that can affect `capabilityBadgesWellFormed`. The
-- frame holds provided every transferred cap carries a valid badge — the
-- precondition the dispatch layer discharges from the sender's pre-state
-- `capabilityBadgesWellFormed` (the message caps are looked up from the sender's
-- CSpace). Notifications are never touched, so `notificationBadgesWellFormed`
-- carries unconditionally.
-- ============================================================================

/-- IPC de-threading D8: `cspaceInsertSlot` preserves `badgeWellFormed` when the
inserted cap has a valid badge. The only object write is the receiver CNode
`cn.insert addr.slot cap`. -/
theorem cspaceInsertSlot_preserves_badgeWellFormed
    (st st' : SystemState) (addr : CSpaceAddr) (cap : Capability)
    (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt)
    (hCapValid : ∀ b, cap.badge = some b → b.valid)
    (hStep : cspaceInsertSlot addr cap st = .ok ((), st')) :
    badgeWellFormed st' := by
  obtain ⟨hNtfn, hCap⟩ := hInv
  obtain ⟨cn, hCn, _, _, hStore⟩ := cspaceInsertSlot_ok_decompose st st' addr cap hStep
  have hObj : st.objects[addr.cnode]? = some (.cnode cn) :=
    (SystemState.getCNode?_eq_some_iff st addr.cnode cn).mp hCn
  have hUniq := SeLe4n.Model.CNode.slotsUnique_holds cn
  refine ⟨?_, ?_⟩
  · exact storeObject_cnode_preserves_notificationBadgesWellFormed st st' addr.cnode _
      hNtfn hObjInv hStore
  · exact storeObject_cnode_preserves_capabilityBadgesWellFormed st st' addr.cnode _
      hCap hObjInv hStore
      (fun slot' cap' badge' hLk hBdg => by
        by_cases hSlotEq : addr.slot = slot'
        · subst hSlotEq
          rw [CNode.lookup_insert_eq cn addr.slot cap hUniq
            (CNode.slotAddressable_of_lookup_insert _ _ _ _ _ hLk)] at hLk
          cases hLk; exact hCapValid badge' hBdg
        · rw [CNode.lookup_insert_ne cn addr.slot slot' cap hSlotEq hUniq] at hLk
          exact hCap addr.cnode (.cnode cn) slot' cap' badge' hObj hLk hBdg)

/-- IPC de-threading D8: `ipcTransferSingleCap` preserves `badgeWellFormed` when the
transferred cap has a valid badge. The CDT-edge step (`addEdge`) leaves objects
unchanged, so the badge effect is exactly the
`cspaceInsertSlot` write. -/
theorem ipcTransferSingleCap_preserves_badgeWellFormed
    (cap : Capability) (srcNode : SlotRef) (dst : CSpaceAddr) (st st' : SystemState)
    (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt)
    (hCapValid : ∀ b, cap.badge = some b → b.valid)
    (hStep : ipcTransferSingleCap cap srcNode dst st = .ok ((), st')) :
    badgeWellFormed st' := by
  obtain ⟨_, st2, -, -, -, hIns, rfl⟩ := ipcTransferSingleCap_ok_cases hStep
  have hInvMid := cspaceInsertSlot_preserves_objects_invExt st st2 _ cap.withoutMapping hObjInv hIns
  have hAdd := SystemState.cdtAddChild_agreeObjects hInvMid srcNode dst .ipcTransfer
  exact untypedSourceSetFull_preserves_badgeWellFormed
    (badgeWellFormed_of_agreeOffDerivationLinks hAdd.1
      (cspaceInsertSlot_preserves_badgeWellFormed st st2 dst cap.withoutMapping hInv hObjInv
        hCapValid hIns))
    hAdd.2

/-- IPC de-threading D8: `ipcUnwrapCaps` preserves `badgeWellFormed` when every message
cap carries a valid badge: an install writes one of them (each transferred cap
feeds the single-cap frame), and an unwrapped badge goes to the receiver's
buffer, not to any slot. -/
theorem ipcUnwrapCaps_preserves_badgeWellFormed
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : badgeWellFormed st) (hObjInv : st.objects.invExt)
    (hCaps : ∀ (i : Nat) (c : TransferCap), caps[i]? = some c → ∀ b, c.cap.badge = some b → b.valid)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    badgeWellFormed st' :=
  (ipcUnwrapCaps_rel
    (fun a b => badgeWellFormed b → b.objects.invExt → badgeWellFormed a ∧ a.objects.invExt)
    (fun _ h1 h2 => ⟨h1, h2⟩)
    (fun _ _ _ h1 h2 hA hI => let r := h2 hA hI; h1 r.1 r.2)
    (fun s i b hA hI => by
      unfold recordUnwrappedBadge
      split
      · exact ⟨hA, hI⟩
      · exact ⟨hA, hI⟩)
    (fun dst s s' tc _ ⟨i, hi⟩ hT hA hI =>
      ⟨ipcTransferSingleCap_preserves_badgeWellFormed tc.cap tc.srcSlot dst s s' hA hI
          (hCaps i tc hi) hT,
        ipcTransferSingleCap_preserves_objects_invExt _ _ _ _ _ hI hT⟩)
    hStep hInv hObjInv).1

-- ============================================================================
-- M3-E4: dualQueueSystemInvariant preservation for WithCaps wrappers
-- ============================================================================

/-- WS-RR RR2.14: the capability transfer preserves
`blockedThreadsPendingMessageConsistent` — it writes no thread field but slot
links, so every post-state TCB is its pre-state self off them
(`ipcUnwrapCaps_tcb_backward`). -/
theorem ipcUnwrapCaps_preserves_blockedThreadsPendingMessageConsistent
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st
             = .ok (summary, st')) :
    blockedThreadsPendingMessageConsistent st' := by
  intro tid tcb hTcb'
  obtain ⟨t0, h0, hw⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
    st st' summary tid.toObjId tcb hObjInv hStep hTcb'
  exact TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) (hInv tid t0 h0)

/-- WS-RR RR2.14: the capability transfer preserves the **reciprocal** half of
`replyCallerLinkage`. Neither direction can break: a post-state TCB is its
pre-state self, a pre-state Reply survives forward, and a post-state Reply was
one before (`ipcUnwrapCaps_reply_backward`). -/
theorem ipcUnwrapCaps_preserves_replyCallerLinkageReciprocal
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hInv : replyCallerLinkageReciprocal st)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st
             = .ok (summary, st')) :
    replyCallerLinkageReciprocal st' := by
  refine ⟨?_, ?_⟩
  · intro tid tcb rid hTcb' hRO
    obtain ⟨t0, h0, hw⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
      st st' summary tid.toObjId tcb hObjInv hStep hTcb'
    obtain ⟨r, hr, hrc⟩ := hInv.1 tid t0 rid h0
      (TCB.of_withoutLinks_eq hw.symm (fun _ => Iff.rfl) hRO)
    exact ⟨r, ipcUnwrapCaps_preserves_reply_objects caps endpointId rtcb
      slot? st st' summary rid.toObjId r hr hObjInv hStep, hrc⟩
  · intro rid r tid hr' hrc
    obtain ⟨tcb, hTcb, hRO, hBlk⟩ := hInv.2 rid r tid
      (ipcUnwrapCaps_reply_backward caps endpointId rtcb slot?
        st st' summary rid.toObjId r hObjInv hStep hr') hrc
    obtain ⟨t', h', hw⟩ := ipcUnwrapCaps_preserves_tcb_objects caps endpointId rtcb
      slot? st st' summary tid.toObjId tcb hTcb hObjInv hStep
    exact ⟨t', h', TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) hRO,
      TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) hBlk⟩

-- ============================================================================
-- WS-RR RR3.11: `badgeWellFormed` for the WithCaps wrappers.
--
-- Each wrapper is its bare transition followed by `ipcUnwrapCaps`, and only the
-- transfer can affect `badgeWellFormed` (the bare transitions write TCBs,
-- endpoints and replies, never a CNode). The transfer's own frame needs the
-- badges on the caps it installs to be valid:
--
-- * send / call resolve the caps from the sender's CSpace at the rendezvous
-- (`sendCapRequest`, ZA4.7), and a capability at rest already carries a valid
-- badge, so `receiveTransferCaps_frame` supplies the condition from the
-- pre-state and the theorems need no side condition;
-- * receive carries them in the message it just delivered, which lives in a
-- TCB's `pendingMessage`, so the condition is the *pre*-state in-flight
-- invariant `pendingMessageCapBadgesWellFormed`, transported across the base
-- receive by `endpointReceiveDual_preserves_pendingMessageCapBadgesWellFormed`.
--
-- ============================================================================

/-- WS-RR RR3.11: `endpointSendDualWithCaps` **establishes** `badgeWellFormed`
from the pre-state; the caps it installs are resolved from the sender's CSpace. -/
theorem endpointSendDualWithCaps_preserves_badgeWellFormed
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    badgeWellFormed st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender
      payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    simp only [hSend] at hStep
    have hMid := endpointSendDual_preserves_badgeWellFormed st stMid endpointId sender
      payload hInv hObjInv hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender
      payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, _, hCaps, hOr⟩ := receiveTransferCaps_frame hT
    have hMidR : badgeWellFormed stR :=
      ⟨fun oid n b h hb => hMid.1 oid n b (hO ▸ h) hb,
       fun oid cn slot cap b h => hMid.2 oid cn slot cap b (hO ▸ h)⟩
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_badgeWellFormed _ _ _ _
        stR _ _ hMidR (hO ▸ hObjInvMid)
        (fun i c hc b hb => hCaps hMid.2 i c hc b hb) hU

/-- WS-RR RR3.11: `endpointCallWithCaps` **establishes** `badgeWellFormed`
from the pre-state; the caps it installs are resolved from the caller's CSpace. -/
theorem endpointCallWithCaps_preserves_badgeWellFormed
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    badgeWellFormed st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller
      payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := endpointCall_preserves_badgeWellFormed st stMid endpointId caller
      payload hInv hObjInv hCall
    have hObjInvMid := endpointCall_preserves_objects_invExt st stMid endpointId caller
      payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, _, hCaps, hOr⟩ := receiveTransferCaps_frame hT
    have hMidR : badgeWellFormed stR :=
      ⟨fun oid n b h hb => hMid.1 oid n b (hO ▸ h) hb,
       fun oid cn slot cap b h => hMid.2 oid cn slot cap b (hO ▸ h)⟩
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_badgeWellFormed _ _ _ _
        stR _ _ hMidR (hO ▸ hObjInvMid)
        (fun i c hc b hb => hCaps hMid.2 i c hc b hb) hU

/-- WS-RR RR3.11: `endpointReceiveDualWithCaps` **establishes** `badgeWellFormed`
from the pre-state.

WS-ZA ZA4.7: the caps this wrapper installs are resolved from the dequeued
sender's own CSpace at the rendezvous, so the side condition the transfer needs is
the at-rest badge invariant of that CSpace, already part of `badgeWellFormed`. -/
theorem endpointReceiveDualWithCaps_preserves_badgeWellFormed
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId)
    (summary : CapTransferSummary)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    badgeWellFormed st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    simp only [hRecv] at hStep
    have hMid := endpointReceiveDual_preserves_badgeWellFormed endpointId receiver sid replyId
      st stMid hInv hObjInv hRecv
    have hObjInvMid : stMid.objects.invExt :=
      endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId
        hObjInv hRecv
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨rfl, _⟩, rfl⟩ := hStep; exact hMid
    | some _ =>
    simp only [hRv] at hStep
    -- WS-ZA ZA4.7: the installed capabilities are the sender's own, resolved from
    -- its CSpace at the rendezvous, so their badges are valid because the badges
    -- at rest in that CSpace are (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok p =>
      obtain ⟨s, stF⟩ := p
      simp only [hT] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, _, hCaps, hOr⟩ := receiveTransferCaps_frame hT
      have hMidR : badgeWellFormed stR :=
        ⟨fun oid n b h hb => hMid.1 oid n b (hO ▸ h) hb,
         fun oid cn slot cap b h => hMid.2 oid cn slot cap b (hO ▸ h)⟩
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hMidR
      · exact ipcUnwrapCaps_preserves_badgeWellFormed _ _ _ _ stR _ _ hMidR (hO ▸ hObjInvMid)
          (fun i c hc b hb => hCaps hMid.2 i c hc b hb) hU

-- ============================================================================
-- V3-G6 (M-PRF-5): Primitive preservation for blockedThreadsPendingMessageConsistent
-- → Extracted to WaitingThreadHelpers.lean (available via import)
-- V3-G/I: Operation-level proofs (notificationSignal/Wait/Wake)
-- → Moved to NotificationPreservation.lean (available via import)
-- ============================================================================

-- ============================================================================
-- V3-G4: endpointQueuePopHead / endpointQueueEnqueue preservation
-- ============================================================================

/-- WS-WQ: an endpoint ring write keeps every thread's IPC state and pending
message, so the blocked threads' messages stay consistent. -/
theorem EndpointRingWrite.blockedThreadsPendingMessageConsistent {st st' : SystemState}
    {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt)
    (hInv : SeLe4n.Kernel.blockedThreadsPendingMessageConsistent st) :
    SeLe4n.Kernel.blockedThreadsPendingMessageConsistent st' := by
  intro tid tcb hT
  obtain ⟨t0, h0, hf⟩ := w.tcb_field_backward hObjInv (fun t => (t.ipcState, t.pendingMessage))
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hT
  have hC := hInv tid t0 h0
  simp only [Prod.mk.injEq] at hf
  rw [← hf.1, ← hf.2]; exact hC

/-- `endpointQueuePopHead` preserves `blockedThreadsPendingMessageConsistent`.
    PopHead only modifies the endpoint object (non-TCB) and TCB queue links;
    neither `ipcState` nor `pendingMessage` is changed for any thread. -/
theorem endpointQueuePopHead_preserves_blockedThreadsPendingMessageConsistent
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st st' : SystemState)
    (tid : SeLe4n.ThreadId) (headTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st')) :
    blockedThreadsPendingMessageConsistent st' :=
  (endpointQueuePopHead_ringWrite hStep).blockedThreadsPendingMessageConsistent hObjInv hInv

/-- `endpointQueueEnqueue` preserves `blockedThreadsPendingMessageConsistent`.
    Enqueue only modifies the endpoint object (non-TCB) and TCB queue links;
    neither `ipcState` nor `pendingMessage` is changed for any thread. -/
theorem endpointQueueEnqueue_preserves_blockedThreadsPendingMessageConsistent
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (enqueueTid : SeLe4n.ThreadId) (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st') :
    blockedThreadsPendingMessageConsistent st' :=
  (endpointQueueEnqueue_ringWrite hStep).blockedThreadsPendingMessageConsistent hObjInv hInv

/-- `endpointSendDual` preserves `blockedThreadsPendingMessageConsistent`.
    Handshake path: popHead + storeTcbIpcStateAndMessage(.ready) + ensureRunnable.
    Block path: enqueue + storeTcbIpcStateAndMessage(.blockedOnSend) + removeRunnable.
    `.blockedOnSend` is outside the invariant scope (⇒ `True`), so both paths preserve. -/
theorem endpointSendDual_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    blockedThreadsPendingMessageConsistent st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  -- Eliminate bounds-check if-branches
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
        -- Handshake path: popHead → storeTcbIpcStateAndMessage .ready → ensureRunnable
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping. It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hHead, hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hHead, hPop] at hStep
        | ok triple =>
          simp only [hSnd, hHead, hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st triple.2.2 triple.1 triple.2.1 hObjInv hPop
          have hInv1 := endpointQueuePopHead_preserves_blockedThreadsPendingMessageConsistent
            endpointId true st triple.2.2 triple.1 triple.2.1 hObjInv hInv hPop
          cases hMsg : storeTcbReceiveComplete triple.2.2 triple.1 (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hInv2 := storeTcbReceiveComplete_preserves_blockedThreadsPendingMessageConsistent
              triple.2.2 st2 triple.1 (some (sendPayloadMessage st sender payload)) hObjInv1 hMsg hInv1
            exact ensureRunnable_preserves_blockedThreadsPendingMessageConsistent _ _ hInv2
      | none =>
        -- Block path: enqueue → storeTcbIpcStateAndMessage .blockedOnSend → removeRunnable
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt
            endpointId false sender st st1 hObjInv hEnq
          have hInv1 := endpointQueueEnqueue_preserves_blockedThreadsPendingMessageConsistent
            endpointId false sender st st1 hObjInv hInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hInv2 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
              st1 st2 sender (.blockedOnSend endpointId) none hObjInv1 hMsg hInv1 rfl
            exact blockedThreadsPendingMessageConsistent_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_blockedThreadsPendingMessageConsistent _ _ hInv2

/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` preserves
`blockedThreadsPendingMessageConsistent`. The `.reply` store inside `linkReply`
touches no TCB; the caller `.tcb` store leaves `ipcState` and `pendingMessage`
unchanged (`{ tcb with replyObject := … }.ipcState = tcb.ipcState` and likewise
for `.pendingMessage`, both by `rfl`). Mirrors the per-conjunct frame pattern in
`Structural.StoreObjectFrame` (`linkCallerReply_preserves_allPendingMessagesBounded`). -/
private theorem linkCallerReply_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st'))
    (hInv : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent st' := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    -- The `.reply` store: a TCB present post-store sits at an OTHER slot.
    have hInv1 : blockedThreadsPendingMessageConsistent st1 := by
      unfold SystemState.linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => simp [hGetR] at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · intro t tcb hObj
          by_cases hEq : t.toObjId = rid.toObjId
          · rw [hEq, storeObject_objects_eq st st1 rid.toObjId _ hObjInv hLink] at hObj; cases hObj
          · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb) := by
              rwa [storeObject_objects_ne st st1 rid.toObjId t.toObjId _ hEq hObjInv hLink] at hObj
            exact hInv t tcb hObjPre
        · simp at hLink
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · -- Caller `.tcb` store: ipcState and pendingMessage unchanged.
        intro t tcb' hObj
        by_cases hEq : t.toObjId = caller.toObjId
        · rw [hEq, storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep] at hObj
          cases hObj
          have hTcbPre : st1.objects[caller.toObjId]? = some (.tcb tcb) :=
            (SystemState.getTcb?_eq_some_iff st1 caller tcb).mp hT
          -- `{ tcb with replyObject := some rid }.ipcState = tcb.ipcState` and
          -- `.pendingMessage = tcb.pendingMessage`, both by `rfl`.
          have := hInv1 t tcb (by rw [hEq]; exact hTcbPre)
          simpa using this
        · have hObjPre : st1.objects[t.toObjId]? = some (.tcb tcb') := by
            rwa [storeObject_objects_ne st1 st' caller.toObjId t.toObjId _ hEq hObjInv1 hStep] at hObj
          exact hInv1 t tcb' hObjPre
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` preserves
`blockedThreadsPendingMessageConsistent`. Composes `linkCallerReply` with one server
`.tcb` re-store that clears `pendingReceiveReply` (`ipcState` + `pendingMessage`
unchanged, both `rfl`). -/
-- WS-RR RR3.3: public — `endpointCallOnCore`'s own establisher (in
-- `IPC/CrossCore/EndpointCallInvariant.lean`) composes this link step.
theorem linkServerStashedReply_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st'))
    (hInv : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent st' := by
  replace hStep := SystemState.linkServerStashedReply_core hStep
  unfold SystemState.linkServerStashedReplyCore at hStep
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    cases hLink : SystemState.linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hInv1 := linkCallerReply_preserves_blockedThreadsPendingMessageConsistent st st1 caller rid hObjInv hLink hInv
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hInv1
      | some sTcb =>
        simp only [hT] at hStep
        intro t tcb' hObj
        by_cases hEq : t.toObjId = server.toObjId
        · rw [hEq, storeObject_objects_eq st1 st' server.toObjId _ hObjInv1 hStep] at hObj
          cases hObj
          have hTcbPre : st1.objects[server.toObjId]? = some (.tcb sTcb) :=
            (getTcb?_eq_some_iff st1 server sTcb).mp hT
          have := hInv1 t sTcb (by rw [hEq]; exact hTcbPre)
          simpa using this
        · have hObjPre : st1.objects[t.toObjId]? = some (.tcb tcb') := by
            rwa [storeObject_objects_ne st1 st' server.toObjId t.toObjId _ hEq hObjInv1 hStep] at hObj
          exact hInv1 t tcb' hObjPre

/-- `endpointReceiveDual` preserves `blockedThreadsPendingMessageConsistent`.
    Call path: sender→blockedOnReply(none) + receiver atomically set to .ready + senderMsg.
    Send path: sender→ready(none) + ensureRunnable + receiver atomically set to .ready + senderMsg.
    Block path: enqueue + receiver→blockedOnReceive + removeRunnable.
    AK1-D (I-M02): dropped the `hReceiverMsg` and `hReceiverNotBlocked`
    hypotheses for the rendezvous path once it began setting
    `receiver.ipcState := .ready` atomically alongside `pendingMessage :=
    senderMsg` -- a `.ready` post-state is unconstrained here, so both became
    vacuous.

    PR #873 round 11: `hReceiverMsg` is gone from the block path too, and the
    theorem is now unconditional. It survived there because blocking wrote only
    `ipcState`, leaving whatever the receiver already held to be carried into
    `.blockedOnReceive`; the hypothesis asserted that could not happen, and
    nothing in `ipcInvariantFull` established it -- a `.ready` thread may hold a
    message it has not consumed, which is exactly the state a second receive
    produces. The block now clears `pendingMessage` in the same store, so the
    obligation is discharged by the value written. -/
theorem endpointReceiveDual_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    blockedThreadsPendingMessageConsistent st' := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.sendHead with
      | some _ =>
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hHead, hPop] at hStep
        | ok pair =>
          simp only [hHead, hPop] at hStep
          have hObjInvPop := endpointQueuePopHead_preserves_objects_invExt
            endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop
          have hInvPop := endpointQueuePopHead_preserves_blockedThreadsPendingMessageConsistent
            endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hInv hPop
          -- Branch on senderWasCall
          cases hSenderIpc : pair.2.1.ipcState with
          | blockedOnCall _ =>
            simp only [hSenderIpc, ite_true] at hStep
            by_cases hLk :
              ((pair.2.1.ipcCanGrant || pair.2.1.ipcCanGrantReply) && replyId.isSome) = true
            case neg =>
              -- A `Call` that links no reply: the caller is completed `Inactive`.
              rw [ite_eq_right hLk] at hStep
              cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
              | error e => simp [hMsg] at hStep
              | ok st2 =>
                simp only [hMsg] at hStep
                have hObjInvMsg := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
                have hInvMsg := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                  pair.2.2 st2 pair.1 .ready none hObjInvPop hMsg hInvPop trivial
                have hInv3 := blockedThreadsPendingMessageConsistent_of_readViewAgreement
                  (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true hObjInvMsg) hInvMsg
                have hObjInv3 := SystemState.updateTcb_preserves_objects_invExt st2 pair.1
                  ((TCB.inactiveAfterCall true)) hObjInvMsg
                revert hStep
                cases hPend : storeTcbIpcStateAndMessage
                    (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready _ with
                | ok st4 =>
                  exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                    storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                      _ st4 receiver .ready _ hObjInv3 hPend hInv3 trivial
                | error _ => simp
            rw [ite_eq_left hLk] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 (.blockedOnReply endpointId) none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hInvMsg := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                pair.2.2 st2 pair.1 (.blockedOnReply endpointId) none hObjInvPop hMsg hInvPop trivial
              -- WS-SM SM6.D (#7.1 fold): atomic reply-link of the dequeued caller.
              cases hReplyId : replyId with
              | none => simp [hReplyId] at hStep
              | some rid =>
                simp only [hReplyId] at hStep
                cases hLink : SystemState.linkCallerReply pair.1 rid st2 with
                | error e => simp [hLink] at hStep
                | ok pLink =>
                  obtain ⟨_, stLinked⟩ := pLink
                  simp only [hLink] at hStep
                  have hObjInvLink : stLinked.objects.invExt :=
                    linkCallerReply_preserves_objects_invExt st2 stLinked pair.1 rid hObjInvMsg hLink
                  have hInvLink := linkCallerReply_preserves_blockedThreadsPendingMessageConsistent
                    st2 stLinked pair.1 rid hObjInvMsg hLink hInvMsg
                  revert hStep
                  -- AK1-D: atomic (.ready, senderMsg) receiver update; .ready falls through hTarget default
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready _ with
                  | ok st3 =>
                    exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                      
                        (storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                          stLinked st3 receiver .ready _ hObjInvLink hPend hInvLink trivial)
                  | error _ => simp
          | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnReply _ =>
            simp only [hSenderIpc] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hInvMsg := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                pair.2.2 st2 pair.1 .ready none hObjInvPop hMsg hInvPop trivial
              have hInvEns := ensureRunnable_preserves_blockedThreadsPendingMessageConsistent st2 pair.1 hInvMsg
              have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
              revert hStep
              -- AK1-D: atomic (.ready, senderMsg) receiver update; .ready falls through hTarget default
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready _ with
              | ok st4 =>
                exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                  storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                    _ st4 receiver .ready _ hObjInvEns hPend hInvEns trivial
              | error _ => simp
      | none =>
        -- Block path: cleanup → enqueue → storeTcbIpcState(.blockedOnReceive) → removeRunnable
        -- AI4-A: cleanupPreReceiveDonation before enqueue
        -- AK1-A (I-H01): Destructure checked variant, bridge to defensive form.
        cases hChecked : cleanupPreReceiveDonationChecked st receiver with
        | error _ => simp [hHead, hChecked] at hStep
        | ok stClean =>
          have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
            (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
          simp only [hHead, hChecked] at hStep
          rw [hBridge] at hStep
          have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hInvClean := cleanupPreReceiveDonation_preserves_blockedThreadsPendingMessageConsistent st receiver hObjInv hInv
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hObjInvEnq := endpointQueueEnqueue_preserves_objects_invExt
              endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
            have hInvEnq := endpointQueueEnqueue_preserves_blockedThreadsPendingMessageConsistent
              endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hInvClean hEnq
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hObjInv2 : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnq hIpc
              -- PR #873 round 11: the block clears `pendingMessage` in the same
              -- store, so the obligation is discharged by the value written
              -- rather than by an assumption about the receiver's pre-state.
              -- The twenty lines that used to transport `hReceiverMsg` through
              -- `cleanupPreReceiveDonation` and the enqueue are gone with it.
              have hInv2 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                st1 st2 receiver (.blockedOnReceive endpointId) none hObjInvEnq hIpc hInvEnq rfl
              -- WS-SM SM6.D (#7.1 fold): server-first stash store on the blocked receiver.
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact removeRunnable_preserves_blockedThreadsPendingMessageConsistent _ _ hInv2
              | some rTcb =>
                simp only [hGetR] at hStep
                -- WS-SM SM6.D (PR #827 review #6): the `.ok` outcome forces the stash guard
                -- true; strip it to recover the pre-guard store reduction.
                have hValid : st.replyStashValid replyId = true := by
                  cases hb : st.replyStashValid replyId with
                  | false => simp [hb] at hStep
                  | true => rfl
                rw [ite_eq_left hValid] at hStep
                have hObjInv2r := SystemState.recordReplyStasher_objects_invExt st2
                  (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2
                cases hStash : storeObject receiver.toObjId
                    (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId }) (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => simp [hStash] at hStep
                | ok pStash =>
                  obtain ⟨_, stStashed⟩ := pStash
                  simp only [hStash, Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  -- Stash store: only `pendingReceiveReply` changes; `ipcState` and
                  -- `pendingMessage` are unchanged (`rfl`), so the conjunct frames.
                  have hInv3 : blockedThreadsPendingMessageConsistent stStashed := by
                    intro t tcb' hObj
                    by_cases hEq : t.toObjId = receiver.toObjId
                    · rw [hEq, storeObject_objects_eq _ stStashed receiver.toObjId _ hObjInv2r hStash] at hObj
                      cases hObj
                      have hTcbPre : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
                        (SystemState.getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
                      have := hInv2 t rTcb (by rw [hEq]; exact hTcbPre)
                      simpa using this
                    · have hObjPre : st2.objects[t.toObjId]? = some (.tcb tcb') := by
                        rwa [storeObject_objects_ne _ stStashed receiver.toObjId t.toObjId _ hEq hObjInv2r hStash,
                          SystemState.recordReplyStasher_getElem?_tcb_iff _ _ _ hObjInv2] at hObj
                      exact hInv2 t tcb' hObjPre
                  exact removeRunnable_preserves_blockedThreadsPendingMessageConsistent _ _ hInv3

-- ============================================================================
-- V3-G4: endpointCall preservation
-- ============================================================================

/-- `endpointCall` preserves `blockedThreadsPendingMessageConsistent`.
    Handshake path: popHead + storeTcbIpcStateAndMessage(.ready, payload) + ensureRunnable
      + storeTcbIpcState(.blockedOnReply) + removeRunnable.
    Block path: enqueue + storeTcbIpcStateAndMessage(.blockedOnCall, payload) + removeRunnable.
    All ipcState transitions are to non-receiver-blocking states, so hTarget is trivial. -/
theorem endpointCall_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    blockedThreadsPendingMessageConsistent st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some r =>
        simp only [hHead] at hStep
        -- seL4 `sendIPC`: a call that links no reply delivers as a send's
        -- and leaves the caller `Inactive` (`callRendezvousLinks`).
        by_cases hLk : callRendezvousLinks st r payload = true
        case neg =>
          rw [ite_eq_right hLk] at hStep
          cases hPop : endpointQueuePopHead endpointId true st with
          | error e => simp [hPop] at hStep
          | ok pair =>
            simp only [hPop] at hStep
            have hObjInvPop := endpointQueuePopHead_preserves_objects_invExt
              endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hPop
            have hInvPop := endpointQueuePopHead_preserves_blockedThreadsPendingMessageConsistent
              endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hInv hPop
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st1 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              have hObjInv1 := storeTcbReceiveComplete_preserves_objects_invExt pair.2.2 st1 pair.1 _ hObjInvPop hMsg
              exact blockedThreadsPendingMessageConsistent_of_readViewAgreement
                (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                  (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt st1 pair.1 hObjInv1)))
                (removeRunnable_preserves_blockedThreadsPendingMessageConsistent _ _
                  (ensureRunnable_preserves_blockedThreadsPendingMessageConsistent st1 pair.1
                    (storeTcbReceiveComplete_preserves_blockedThreadsPendingMessageConsistent
                      pair.2.2 st1 pair.1 _ hObjInvPop hMsg hInvPop)))
        rw [ite_eq_left hLk] at hStep
        -- Handshake path: popHead + storeTcbIpcStateAndMessage(.ready) + ensureRunnable
        -- + storeTcbIpcState(.blockedOnReply) + removeRunnable
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInvPop := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hPop
          have hInvPop := endpointQueuePopHead_preserves_blockedThreadsPendingMessageConsistent
            endpointId true st pair.2.2 pair.1 pair.2.1 hObjInv hInv hPop
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st1 =>
            simp only [hMsg] at hStep
            have hObjInv1 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              pair.2.2 st1 pair.1 _ _ hObjInvPop hMsg
            have hInv1 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
              pair.2.2 st1 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObjInvPop hMsg hInvPop trivial
            have hInvEns := ensureRunnable_preserves_blockedThreadsPendingMessageConsistent st1 pair.1 hInv1
            have hObjInvEns : (ensureRunnable st1 pair.1).objects.invExt := by
              exact ensureRunnable_objects_invExt _ _ (by assumption)
            -- AK1-C (I-M01): storeTcbIpcStateAndMessage atomically clears caller's pendingMessage
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st1 pair.1) caller
                (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hInv2 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
                _ st2 caller (.blockedOnReply endpointId) none
                hObjInvEns hIpc hInvEns trivial
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt
                _ st2 caller _ none hObjInvEns hIpc
              -- WS-SM SM6.D (#7.3 fold): thread the server-first reply link.
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st2 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hInv5 := linkServerStashedReply_preserves_blockedThreadsPendingMessageConsistent
                  st2 st5 caller pair.1 hObjInv2 hLink hInv2
                exact removeRunnable_preserves_blockedThreadsPendingMessageConsistent _ _ hInv5
      | none =>
        -- Block path: enqueue + storeTcbIpcStateAndMessage(.blockedOnCall) + removeRunnable
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInvEnq := endpointQueueEnqueue_preserves_objects_invExt
            endpointId false caller st st1 hObjInv hEnq
          have hInvEnq := endpointQueueEnqueue_preserves_blockedThreadsPendingMessageConsistent
            endpointId false caller st st1 hObjInv hInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hInv2 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
              st1 st2 caller (.blockedOnCall endpointId) none
              hObjInvEnq hMsg hInvEnq rfl
            exact blockedThreadsPendingMessageConsistent_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_blockedThreadsPendingMessageConsistent _ _ hInv2

-- ============================================================================
-- V3-G: endpointReply preservation
-- ============================================================================

/-- `endpointReply` preserves `blockedThreadsPendingMessageConsistent`.
    Reply sets replyTarget's ipcState from `.blockedOnReply` to `.ready` with
    `pendingMessage := some msg`, then `ensureRunnable`. Both `.blockedOnReply`
    and `.ready` are unconstrained states, so the target case is trivial.
    Other threads: frame reasoning via storeTcbIpcStateAndMessage + ensureRunnable. -/
theorem endpointReply_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    blockedThreadsPendingMessageConsistent st' := by
  unfold endpointReply at hStep
  -- Eliminate bounds-check if-branches (error cases contradict hStep : ... = .ok ...)
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  -- lookupTcb
  cases hLk : lookupTcb st target with
  | none => simp [hLk] at hStep
  | some tcb =>
    simp only [hLk] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLk] at hStep
    -- ipcState match — only blockedOnReply proceeds
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      -- WS-ZA ZA6.34: a caller whose server is gone is answered too (seL4-MCS doReplyTransfer)
      suffices ∀ st1, storeTcbIpcStateAndMessage st target .ready (some msg) = .ok st1 →
          blockedThreadsPendingMessageConsistent (ensureRunnable st1 target) by
        cases hMsg : storeTcbIpcStateAndMessage st target .ready (some msg) with
        | error e => simp [hMsg] at hStep
        | ok st1 =>
          simp only [hMsg] at hStep
          have hMid := this st1 hMsg
          have hObjInvMid : (ensureRunnable st1 target).objects.invExt := by
            apply ensureRunnable_objects_invExt
            exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 target .ready (some msg) hObjInv hMsg
          -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
          cases hRO : tcb.replyObject with
          | none =>
            simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
            rw [← hStep]
            exact hMid
          | some rid =>
            simp only [hRO] at hStep
            have hRm := hStep
            exact removeCallerReplyFrame_preserves_blockedThreadsPendingMessageConsistent _ _ target rid
                hObjInvMid hMid hRm
      intro st1 hMsg
      exact ensureRunnable_preserves_blockedThreadsPendingMessageConsistent _ _
        (storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
          st st1 target .ready (some msg) hObjInv hMsg hInv trivial)

-- ============================================================================
-- V3-G5: endpointReplyRecv preservation
-- ============================================================================

/-- `endpointReplyRecv` preserves `blockedThreadsPendingMessageConsistent`.
    Reply phase: storeTcbIpcStateAndMessage(.ready, msg) on replyTarget + ensureRunnable.
    Receive phase: delegates to endpointReceiveDual.
    Requires `hNeq` (receiver ≠ replyTarget) so the reply phase does not change
    receiver's TCB, allowing receiver preconditions to propagate unchanged. -/
theorem endpointReplyRecv_preserves_blockedThreadsPendingMessageConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    blockedThreadsPendingMessageConsistent st' := by
  unfold endpointReplyRecv at hStep
  -- Eliminate message bounds checks
  split at hStep
  · simp at hStep
  · cases hLookup : lookupTcb st replyTarget with
    | none => simp [hLookup] at hStep
    | some tcb =>
      simp only [hLookup] at hStep
      rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
      cases hIpc : tcb.ipcState with
      | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
        | blockedOnCall _ => simp [hIpc] at hStep
      | blockedOnReply _ =>
        simp only [hIpc] at hStep
        -- Use suffices to factor out authorization check handling
        -- (PR #827 #3 fold: the receive leg's input is the post-consume state).
        -- PR #873 round 11: the receive leg's preservation is unconditional now
        -- that its block clears `pendingMessage`, so this no longer has to
        -- transport a receiver-holds-nothing fact through the reply phase.
        suffices ∀ st3, st3.objects.invExt → blockedThreadsPendingMessageConsistent st3 →
            (∀ stR, endpointReceiveDual endpointId receiver replyId
              (st3) = .ok stR →
              blockedThreadsPendingMessageConsistent stR.2) by
          revert hStep
          cases hStore : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
          | error e => simp
          | ok st1 =>
            simp only
            have hObjInv1 := storeTcbIpcStateAndMessage_preserves_objects_invExt
              st st1 replyTarget _ _ hObjInv hStore
            have hInv1 := storeTcbIpcStateAndMessage_preserves_blockedThreadsPendingMessageConsistent
              st st1 replyTarget .ready (some msg) hObjInv hStore hInv trivial
            have hInvEns := ensureRunnable_preserves_blockedThreadsPendingMessageConsistent
              st1 replyTarget hInv1
            have hObjInvEns : (ensureRunnable st1 replyTarget).objects.invExt := by
              exact ensureRunnable_objects_invExt _ _ (by assumption)
            -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
            cases hRO : tcb.replyObject with
            | none =>
              simp only
              cases hRecv : endpointReceiveDual endpointId receiver replyId
                  ((ensureRunnable st1 replyTarget)) with
              | error e => simp
              | ok result =>
                simp only [Except.ok.injEq, Prod.mk.injEq]
                intro ⟨_, hEq⟩; subst hEq
                exact this _ hObjInvEns hInvEns result hRecv
            | some rid =>
              cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable st1 replyTarget) with
              | error e => simp [hCons]
              | ok p3 =>
                obtain ⟨⟨⟩, st3⟩ := p3
                simp only [hCons]
                have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInvEns hCons
                have hInv3 := removeCallerReplyFrame_preserves_blockedThreadsPendingMessageConsistent _ _ replyTarget rid hObjInvEns hInvEns hCons
                have hFwd := removeCallerReplyFrame_tcb_forward _ _ replyTarget rid hObjInvEns hCons
                cases hRecv : endpointReceiveDual endpointId receiver replyId
                    (st3) with
                | error e => simp
                | ok result =>
                  simp only [Except.ok.injEq, Prod.mk.injEq]
                  intro ⟨_, hEq⟩; subst hEq
                  exact this st3 hObjInv3 hInv3 result hRecv
        -- Prove the core invariant preservation
        intro st3 hObjInv3 hInv3 stR hRecv
        exact endpointReceiveDual_preserves_blockedThreadsPendingMessageConsistent
          _ stR.2 endpointId receiver stR.1 replyId
          (hObjInv3)
          (hInv3)
          (by have : stR = (stR.1, stR.2) := Prod.ext rfl rfl; rw [this] at hRecv; exact hRecv)

end SeLe4n.Kernel
