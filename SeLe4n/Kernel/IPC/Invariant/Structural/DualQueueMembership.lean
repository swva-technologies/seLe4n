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
import SeLe4n.Kernel.IPC.Invariant.Structural.PerOperation
import SeLe4n.Kernel.IPC.Invariant.ReadViewAgreement

/-! # IPC Structural Preservation — Part 3 (DualQueueMembership)

Extracted from `SeLe4n.Kernel.IPC.Invariant.Structural` as part of
AN3-C (IPC-M02 / Theme 4.7) to keep each module under the
2000-LOC maintenance ceiling. Declarations are unchanged in order,
content, and proof; only the file boundary has moved. The parent
`Structural.lean` re-exports every child so all existing
`import SeLe4n.Kernel.IPC.Invariant.Structural` consumers continue
to typecheck without modification.

Contains the composed `ipcInvariantFull` preservation witnesses
(notificationSignal/Wait, endpointReply, endpointSendDual, etc.),
the V3-K `endpointQueueNoDup` preservation cluster, the V3-J
`ipcStateQueueConsistent` / `queueMembershipConsistent` cluster,
the WithCaps-wrapper `ipcInvariantFull` theorems, and the
T4-A/B/C compound preservation proofs.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- Carries one receive-leg precondition `h` across a write `hA` that changes run
links alone: an invariant by its run-link transfer, an endpoint-only fact by
rewriting each endpoint read, and a thread's `ipcState` read back through `hA`. -/
local macro "transfer_off_run_links " hA:term:max h:term:max : tactic =>
  `(tactic| first
    | exact $h
    | exact endpointQueueNoDup_of_objectsAgreeOffRunLinks $hA $h
    | exact dualQueueSystemInvariant_of_objectsAgreeOffRunLinks $hA $h
    | exact queueNextBlockingConsistent_of_objectsAgreeOffRunLinks $hA $h
    | exact queueHeadBlockedConsistent_of_objectsAgreeOffRunLinks $hA $h
    | exact queueNextTargetBlocked_of_objectsAgreeOffRunLinks $hA $h
    | exact endpointQueueTailBlockedConsistent_of_objectsAgreeOffRunLinks $hA $h
    | exact endpointQueueLinksOnlyBlocked_of_objectsAgreeOffRunLinks $hA $h
    | exact ipcStateQueueMembershipConsistent_of_objectsAgreeOffRunLinks $hA $h
    | exact ipcStateQueueConsistent_of_objectsAgreeOffRunLinks $hA $h
    | exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks $hA $h
    | exact donationBudgetTransfer_of_sameSchedContextBindings
        (sameSchedContextBindings.of_objectsAgreeOffRunLinks $hA) $h
    | (intro tcb hT; run_links_back $hA at tcb hT; exact $h tcb hT)
    | (intro tcb hT
       have hT' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
       run_links_back $hA at tcb hT'
       exact $h tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT'))
    | (intro rid hRid
       obtain ⟨⟨r, hr, hc⟩, hNo⟩ := $h rid hRid
       refine ⟨⟨r, (($hA).getReply? rid).trans hr, hc⟩, fun tid tcb hT => ?_⟩
       have hT' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
       run_links_back $hA at tcb hT'
       exact hNo tid tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT'))
    | simpa only [($hA).get_endpoint_iff] using $h)

-- ============================================================================
-- The receive's stasher record: the per-conjunct frames
-- ============================================================================
--
-- `recordReplyStasher` writes one Reply's `stasherCode` and nothing else, so
-- every conjunct that reads no Reply frames across it through the
-- `storeObject` lemmas of a non-endpoint, non-TCB store, or through the
-- lookup transports `recordReplyStasher_getElem?_tcb_iff` /
-- `recordReplyStasher_getElem?_nonReply_iff`.

section RecordReplyStasherFrames
open SeLe4n.Model.SystemState

variable {st : SystemState} {code : UInt64} {recv : SeLe4n.ThreadId}

theorem recordReplyStasher_preserves_ipcStateQueueConsistent (hObjInv : st.objects.invExt)
    (h : ipcStateQueueConsistent st) : ipcStateQueueConsistent (st.recordReplyStasher code recv) := by
  intro tid tcb hT
  have := h tid tcb ((recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mp hT)
  have hE : ∀ e : SeLe4n.ObjId, (∃ ep, st.objects[e]? = some (.endpoint ep)) →
      ∃ ep, (st.recordReplyStasher code recv).objects[e]? = some (.endpoint ep) :=
    fun _ ⟨ep, hE⟩ => ⟨ep, (recordReplyStasher_getElem?_nonReply_iff st code recv hObjInv
      (fun _ e => by cases e)).mpr hE⟩
  revert this
  cases tcb.ipcState <;> first | exact fun _ => trivial | exact hE _

theorem recordReplyStasher_preserves_blockedOnReplyHasReplyObject
    (hObjInv : st.objects.invExt) (h : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject (st.recordReplyStasher code recv) :=
  fun tid tcb ep hT hB =>
    h tid tcb ep ((recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mp hT) hB

theorem recordReplyStasher_sameSchedContextBindings (hObjInv : st.objects.invExt) :
    sameSchedContextBindings st (st.recordReplyStasher code recv) :=
  fun _ tcb' hT => ⟨tcb', (recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mp hT, rfl⟩

theorem recordReplyStasher_timeoutBudgetFrame (hObjInv : st.objects.invExt) :
    timeoutBudgetFrame st (st.recordReplyStasher code recv) :=
  fun _ tcb' hT => ⟨tcb', (recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mp hT, rfl⟩

theorem recordReplyStasher_preserves_donationOwnerValid (hObjInv : st.objects.invExt)
    (h : donationOwnerValid st) : donationOwnerValid (st.recordReplyStasher code recv) := by
  intro tid tcb scId owner hT hB
  have hT' := (recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mp hT
  obtain ⟨⟨sc, hSc, hSb⟩, ⟨oT, hO, hOu, hOb⟩⟩ := h tid tcb scId owner hT' hB
  exact ⟨⟨sc, (recordReplyStasher_getElem?_nonReply_iff st code recv hObjInv
      (fun _ e => by cases e)).mpr hSc, hSb⟩,
    ⟨oT, (recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mpr hO, hOu, hOb⟩⟩

theorem recordReplyStasher_preserves_replyCallerLinkageReciprocal (hObjInv : st.objects.invExt)
    (h : replyCallerLinkageReciprocal st) :
    replyCallerLinkageReciprocal (st.recordReplyStasher code recv) := by
  refine ⟨fun tid tcb rid hT hR => ?_, fun rid r tid hR hC => ?_⟩
  · obtain ⟨r, hr, hc⟩ := h.1 tid tcb rid
      ((recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mp hT) hR
    obtain ⟨k, hk⟩ := recordReplyStasher_getElem?_reply_fwd st code recv hObjInv hr
    exact ⟨_, hk, hc⟩
  · obtain ⟨r0, hr0, k, rfl⟩ := recordReplyStasher_getElem?_reply st code recv hObjInv hR
    obtain ⟨tcb, hT, hRo, hB⟩ := h.2 rid r0 tid hr0 hC
    exact ⟨tcb, (recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mpr hT, hRo, hB⟩

theorem recordReplyStasher_replyLinkageFrame (hObjInv : st.objects.invExt) :
    replyLinkageFrame st (st.recordReplyStasher code recv) where
  replyCallerAgree := fun rid c => by
    constructor
    · rintro ⟨r', hR, hC⟩
      obtain ⟨r0, hr0, k, rfl⟩ := recordReplyStasher_getElem?_reply st code recv hObjInv hR
      exact ⟨r0, hr0, hC⟩
    · rintro ⟨r0, hr0, hC⟩
      obtain ⟨k, hk⟩ := recordReplyStasher_getElem?_reply_fwd st code recv hObjInv hr0
      exact ⟨_, hk, hC⟩
  pullback := fun _ tcb' hT =>
    ⟨tcb', (recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mp hT, rfl⟩
  pushLinked := fun _ tcb _ hT _ =>
    ⟨tcb, (recordReplyStasher_getElem?_tcb_iff st code recv hObjInv).mpr hT, rfl,
      fun ep h => ⟨ep, h⟩⟩

end RecordReplyStasherFrames

-- ============================================================================
-- WS-RM (`v0.35.6`): the splice's per-conjunct frames
-- ============================================================================
--
-- `removeCallerReplyFrame` is `cutReplyFrameOutOrSelf` followed by
-- `consumeCallerReply`, so every preservation the consume proves lifts to the
-- removal once the splice is shown to preserve the same conjunct.  Each of these
-- is short by construction: the splice's writes are all `.reply` stores, so every
-- TCB, every endpoint, every SchedContext and the scheduler are **identical**
-- across it, and the only Reply fields it moves are the stack links `prev` and
-- `next` -- which no conjunct below reads.  Composing them is what keeps the removal's surface a
-- *composition* rather than a second copy of the consume's reasoning.

open SeLe4n.Model.SystemState in
theorem cutReplyFrameOutOrSelf_preserves_ipcStateQueueConsistent
    (st : SystemState) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent (cutReplyFrameOutOrSelf st rid) := by
  intro tid tcb hT
  have hPre := hInv tid tcb (cutReplyFrameOutOrSelf_tcb_backward st rid hObjInv _ tcb hT)
  have hEp : ∀ (epId : SeLe4n.ObjId) (ep : Endpoint),
      st.objects[epId]? = some (.endpoint ep) →
      (cutReplyFrameOutOrSelf st rid).objects[epId]? = some (.endpoint ep) :=
    fun epId ep h => (cutReplyFrameOutOrSelf_non_reply_agree st rid hObjInv epId
      (.endpoint ep) (fun rr => by exact KernelObject.noConfusion)).mpr h
  cases hq : tcb.ipcState with
  | ready => exact True.intro
  | blockedOnNotification _ => exact True.intro
  | blockedOnReply _ => exact True.intro
  | blockedOnSend epId => rw [hq] at hPre; obtain ⟨ep, hE⟩ := hPre; exact ⟨ep, hEp epId ep hE⟩
  | blockedOnReceive epId => rw [hq] at hPre; obtain ⟨ep, hE⟩ := hPre; exact ⟨ep, hEp epId ep hE⟩
  | blockedOnCall epId => rw [hq] at hPre; obtain ⟨ep, hE⟩ := hPre; exact ⟨ep, hEp epId ep hE⟩

open SeLe4n.Model.SystemState in
theorem cutReplyFrameOutOrSelf_preserves_blockedOnReplyHasReplyObject
    (st : SystemState) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject (cutReplyFrameOutOrSelf st rid) :=
  fun tid tcb ep hT hBlk =>
    hInv tid tcb ep (cutReplyFrameOutOrSelf_tcb_backward st rid hObjInv _ tcb hT) hBlk

open SeLe4n.Model.SystemState in
theorem cutReplyFrameOutOrSelf_sameSchedContextBindings
    (st : SystemState) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt) :
    sameSchedContextBindings st (cutReplyFrameOutOrSelf st rid) :=
  fun _ tcb' hT =>
    ⟨tcb', cutReplyFrameOutOrSelf_tcb_backward st rid hObjInv _ tcb' hT, rfl⟩

open SeLe4n.Model.SystemState in
theorem cutReplyFrameOutOrSelf_timeoutBudgetFrame
    (st : SystemState) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt) :
    timeoutBudgetFrame st (cutReplyFrameOutOrSelf st rid) :=
  fun _ tcb' hT =>
    ⟨tcb', cutReplyFrameOutOrSelf_tcb_backward st rid hObjInv _ tcb' hT, rfl⟩

open SeLe4n.Model.SystemState in
theorem cutReplyFrameOutOrSelf_donationOwnerFrameExcept
    (st : SystemState) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (woken : SeLe4n.ThreadId) :
    donationOwnerFrameExcept st (cutReplyFrameOutOrSelf st rid) woken where
  scForward := fun scId sc h =>
    ⟨sc, (cutReplyFrameOutOrSelf_non_reply_agree st rid hObjInv scId.toObjId
      (.schedContext sc) (fun rr => by exact KernelObject.noConfusion)).mpr h, rfl⟩
  tcbForward := fun t tcb h =>
    ⟨tcb, cutReplyFrameOutOrSelf_tcb_eq st rid hObjInv _ tcb h, rfl, Or.inr rfl⟩

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- The stash clause reads a TCB's `pendingReceiveReply` and the named Reply's
`caller`; the splice leaves every TCB alone and rewrites only stack links, which
`replyStackRewrite.caller_eq` keeps out of the `caller` projection. -/
theorem cutReplyFrameOutOrSelf_preserves_pendingReceiveReplyWellFormed
    (st : SystemState) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st) :
    pendingReceiveReplyWellFormed (cutReplyFrameOutOrSelf st rid) := by
  have hTcb := cutReplyFrameOutOrSelf_getTcb?_eq st rid hObjInv
  refine ⟨?_, ?_, ?_⟩
  · intro tid tcb ridX hT hStash
    obtain ⟨hBlk, r, hGetR, hFree⟩ := hInv.1 tid tcb ridX ((hTcb tid).symm.trans hT) hStash
    refine ⟨hBlk, ?_⟩
    obtain ⟨r', hGetR', hRw⟩ := cutReplyFrameOutOrSelf_reply_rewrite st rid hObjInv
      ridX.toObjId r ((getReply?_eq_some_iff st ridX r).mp hGetR)
    exact ⟨r', (getReply?_eq_some_iff _ ridX r').mpr hGetR', hRw.caller_eq.trans hFree⟩
  · intro tid₁ tid₂ tcb₁ tcb₂ ridX hT₁ hT₂ hStash₁ hStash₂
    exact hInv.2.1 tid₁ tid₂ tcb₁ tcb₂ ridX ((hTcb tid₁).symm.trans hT₁)
      ((hTcb tid₂).symm.trans hT₂) hStash₁ hStash₂
  · intro tid tcb ridX hT hStash
    obtain ⟨r, hGetR, hRec⟩ := hInv.2.2 tid tcb ridX ((hTcb tid).symm.trans hT) hStash
    obtain ⟨r', hGetR', hRw⟩ := cutReplyFrameOutOrSelf_reply_rewrite st rid hObjInv
      ridX.toObjId r ((getReply?_eq_some_iff st ridX r).mp hGetR)
    exact ⟨r', (getReply?_eq_some_iff _ ridX r').mpr hGetR', hRw.stasherCode_eq ▸ hRec⟩

-- ============================================================================
-- WS-SM SM6.D (#7.1 reply-objects fold): per-conjunct frame lemmas for the
-- atomic reply-link (`SystemState.linkCallerReply`) and the server-first stash
-- store that the folded `endpointReceiveDual` now performs. These mirror the
-- `linkCallerReply_preserves_<C>` helpers in `Structural.StoreObjectFrame`, but
-- here the framed conjuncts are the single structural ones consumed by the V3-K
-- / V3-J per-conjunct preservation theorems below (`endpointQueueNoDup`,
-- `ipcStateQueueMembershipConsistent`, `ipcStateQueueConsistent`).
--
-- `linkCallerReply` writes a `.reply` (via `linkReply`, a non-ep/non-tcb store)
-- then a caller `.tcb` differing only in `replyObject`; the stash writes a
-- receiver `.tcb` differing only in `pendingReceiveReply`. None of these three
-- conjuncts reads `replyObject` or `pendingReceiveReply` (only `ipcState`,
-- `queueNext`, and endpoint objects), so a TCB store agreeing on those two read
-- fields frames each conjunct.
-- ============================================================================

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.1 fold): a `.tcb` store that agrees with the previous TCB on
`ipcState` preserves `ipcStateQueueConsistent` — the conjunct dispatches on
`ipcState` (unchanged) and witnesses endpoint existence (endpoints untouched). -/
private theorem storeObject_tcb_readAgree_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb tcbNew : TCB)
    (hIS : tcbNew.ipcState = tcb.ipcState)
    (hInv : ipcStateQueueConsistent st) (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb tcbNew) st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  have hEpAgree : ∀ (epId : SeLe4n.ObjId) (ep : Endpoint),
      st.objects[epId]? = some (.endpoint ep) → st'.objects[epId]? = some (.endpoint ep) := by
    intro epId ep h
    by_cases hs : epId = id
    · subst hs; rw [hPrev] at h; cases h
    · rw [storeObject_objects_ne st st' id epId _ hs hObjInv hStore]; exact h
  intro tid tcbT hTcb
  by_cases hEqT : tid.toObjId = id
  · subst hEqT
    rw [storeObject_objects_eq st st' tid.toObjId _ hObjInv hStore] at hTcb
    cases hTcb
    rw [hIS]
    have hPre := hInv tid tcb hPrev
    cases hq : tcb.ipcState with
    | ready | blockedOnNotification _ | blockedOnReply _ => exact True.intro
    | blockedOnSend epId =>
        rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hEpAgree epId ep hEp⟩
    | blockedOnReceive epId =>
        rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hEpAgree epId ep hEp⟩
    | blockedOnCall epId =>
        rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hEpAgree epId ep hEp⟩
  · rw [storeObject_objects_ne st st' id tid.toObjId _ hEqT hObjInv hStore] at hTcb
    have hPre := hInv tid tcbT hTcb
    cases hq : tcbT.ipcState with
    | ready | blockedOnNotification _ | blockedOnReply _ => exact True.intro
    | blockedOnSend epId =>
        rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hEpAgree epId ep hEp⟩
    | blockedOnReceive epId =>
        rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hEpAgree epId ep hEp⟩
    | blockedOnCall epId =>
        rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hEpAgree epId ep hEp⟩

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` preserves `ipcStateQueueConsistent`.
The `.reply` store frames it; the caller `.tcb` store changes only `replyObject`
(ipcState unchanged). -/
private theorem linkCallerReply_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hInv : ipcStateQueueConsistent st) (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hInv1 : ipcStateQueueConsistent st1 := by
      unfold SystemState.linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => simp [hGetR] at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · have hReplyAt : st.objects[rid.toObjId]? = some (.reply r) :=
            (getReply?_eq_some_iff st rid r).mp hGetR
          intro tid tcbT hTcb
          by_cases hEq : tid.toObjId = rid.toObjId
          · rw [hEq, storeObject_objects_eq st st1 rid.toObjId _ hObjInv hLink] at hTcb; cases hTcb
          · have hPreObj : st.objects[tid.toObjId]? = some (.tcb tcbT) := by
              rwa [storeObject_objects_ne st st1 rid.toObjId tid.toObjId _ hEq hObjInv hLink] at hTcb
            have hPre := hInv tid tcbT hPreObj
            cases hq : tcbT.ipcState with
            | ready | blockedOnNotification _ | blockedOnReply _ => exact True.intro
            | blockedOnSend epId =>
                rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre
                have hNeEp : epId ≠ rid.toObjId := by
                  intro h; rw [h, hReplyAt] at hEp; cases hEp
                exact ⟨ep, by rw [storeObject_objects_ne st st1 rid.toObjId epId _ hNeEp hObjInv hLink]; exact hEp⟩
            | blockedOnReceive epId =>
                rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre
                have hNeEp : epId ≠ rid.toObjId := by
                  intro h; rw [h, hReplyAt] at hEp; cases hEp
                exact ⟨ep, by rw [storeObject_objects_ne st st1 rid.toObjId epId _ hNeEp hObjInv hLink]; exact hEp⟩
            | blockedOnCall epId =>
                rw [hq] at hPre; obtain ⟨ep, hEp⟩ := hPre
                have hNeEp : epId ≠ rid.toObjId := by
                  intro h; rw [h, hReplyAt] at hEp; cases hEp
                exact ⟨ep, by rw [storeObject_objects_ne st st1 rid.toObjId epId _ hNeEp hObjInv hLink]; exact hEp⟩
        · simp at hLink
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · have hTcbPre : st1.objects[caller.toObjId]? = some (.tcb tcb) :=
          (SystemState.getTcb?_eq_some_iff st1 caller tcb).mp hT
        exact storeObject_tcb_readAgree_preserves_ipcStateQueueConsistent
          st1 st' caller.toObjId tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } rfl
          hInv1 hObjInv1 hTcbPre hStep
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` preserves
`ipcStateQueueConsistent`. The server `.tcb` re-store clears `pendingReceiveReply`
(`ipcState` unchanged). -/
private theorem linkServerStashedReply_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hInv : ipcStateQueueConsistent st) (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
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
      have hInv1 := linkCallerReply_preserves_ipcStateQueueConsistent st st1 caller rid hInv hObjInv hLink
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hInv1
      | some sTcb =>
        simp only [hT] at hStep
        have hTcbPre : st1.objects[server.toObjId]? = some (.tcb sTcb) :=
          (getTcb?_eq_some_iff st1 server sTcb).mp hT
        exact storeObject_tcb_readAgree_preserves_ipcStateQueueConsistent
          st1 st' server.toObjId sTcb { sTcb with pendingReceiveReplyCode := 0 } rfl
          hInv1 hObjInv1 hTcbPre hStep

-- ============================================================================
-- WS-H12e/R3-B: Composed ipcInvariantFull preservation theorems
-- ============================================================================

-- R3-B/M-18: `notificationSignal_preserves_ipcInvariantFull` and
-- `notificationWaitPark_preserves_ipcInvariantFull` (all four core components derived from
-- pre-state invariants) are defined at the **end** of this file in IPC de-threading D2
-- form — they thread only `replyCallerLinkageReciprocal st'` and *preserve* the third
-- clause via `notification{Signal,Wait}_preserves_blockedOnReplyHasReplyObject`, placed
-- after those frame theorems to satisfy definition ordering.

-- R3-B/M-18: `endpointReply_preserves_ipcInvariantFull` (all four core components derived
-- from pre-state invariants) is defined at the **end** of this file in IPC de-threading D2
-- form — it threads only `replyCallerLinkageReciprocal st'` and *preserves* the third
-- clause via `endpointReply_preserves_blockedOnReplyHasReplyObject`, placed after that
-- frame theorem to satisfy definition ordering.

-- ============================================================================
-- V3-K IPC operation proofs: endpointQueueNoDup preservation
-- ============================================================================

-- ============================================================================
-- WS-H12e/R3-B: Composed ipcInvariantFull preservation theorems
-- ============================================================================

-- R3-B/M-18: `notificationSignal_preserves_ipcInvariantFull` and
-- `notificationWaitPark_preserves_ipcInvariantFull` (all four core components derived from
-- pre-state invariants) are defined at the **end** of this file in IPC de-threading D2
-- form — they thread only `replyCallerLinkageReciprocal st'` and *preserve* the third
-- clause via `notification{Signal,Wait}_preserves_blockedOnReplyHasReplyObject`, placed
-- after those frame theorems to satisfy definition ordering.

-- R3-B/M-18: `endpointReply_preserves_ipcInvariantFull` (all four core components derived
-- from pre-state invariants) is defined at the **end** of this file in IPC de-threading D2
-- form — it threads only `replyCallerLinkageReciprocal st'` and *preserves* the third
-- clause via `endpointReply_preserves_blockedOnReplyHasReplyObject`, placed after that
-- frame theorem to satisfy definition ordering.

-- ============================================================================
-- V3-K IPC operation proofs: endpointQueueNoDup preservation
-- ============================================================================

-- ============================================================================
-- Section: Compound V3-J preservation for IPC operations
-- ============================================================================

-- ============================================================================
-- T4-E/F (M-IPC-3): WithCaps wrappers preserve ipcInvariantFull
-- ============================================================================

-- T4-E (M-IPC-3): `endpointSendDualWithCaps_preserves_ipcInvariantFull` is defined at the
-- **end** of this file in IPC de-threading D2 form (threads only
-- `replyCallerLinkageReciprocal st'`; preserves the third clause via
-- `endpointSendDualWithCaps_preserves_blockedOnReplyHasReplyObject`).
-- T4-F (M-IPC-3): `endpointReceiveDualWithCaps_preserves_ipcInvariantFull` is defined at
-- the **end** of this file in IPC de-threading D2 form (threads only
-- `replyCallerLinkageReciprocal st'`; establishes the third clause via
-- `endpointReceiveDualWithCaps_establishes_blockedOnReplyHasReplyObject`).
-- T4-E (M-IPC-3): `endpointCallWithCaps_preserves_ipcInvariantFull` is defined at the
-- **end** of this file in IPC de-threading D2 form (threads only
-- `replyCallerLinkageReciprocal st'`; establishes the third clause via
-- `endpointCallWithCaps_establishes_blockedOnReplyHasReplyObject`).

-- ============================================================================
-- WS-L3/L3-B: Standalone tcbQueueLinkIntegrity preservation
-- ============================================================================

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- Slice-2c strict-match: a predecessor blocked on `endpointId` matching the enqueue direction (core
(b) form) and a target equal to the block-store state (matching the same direction, `hBlock` form)
strict-match per `queueNextTargetBlocked`. -/
theorem queueNextTargetBlocked_clause_of_predecessor_block
    (sA sB : ThreadIpcState) (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (hA : (isReceiveQ = true → sA = .blockedOnReceive endpointId) ∧
          (isReceiveQ = false → sA = .blockedOnSend endpointId ∨ sA = .blockedOnCall endpointId))
    (hBlock : if isReceiveQ then sB = .blockedOnReceive endpointId
              else sB = .blockedOnSend endpointId ∨ sB = .blockedOnCall endpointId) :
    (∀ ep, sA = .blockedOnReceive ep → sB = .blockedOnReceive ep) ∧
    (∀ ep, (sA = .blockedOnSend ep ∨ sA = .blockedOnCall ep) →
      (sB = .blockedOnSend ep ∨ sB = .blockedOnCall ep)) := by
  by_cases hR : isReceiveQ
  · have hAR := hA.1 hR
    have hBR : sB = .blockedOnReceive endpointId := by simpa [hR] using hBlock
    refine ⟨fun ep h => ?_, fun ep h => ?_⟩
    · rw [hAR] at h; injection h with hEp; rw [hBR, hEp]
    · rw [hAR] at h; rcases h with h | h <;> simp at h
  · have hAS := hA.2 (by simpa using hR)
    have hBS : sB = .blockedOnSend endpointId ∨ sB = .blockedOnCall endpointId := by
      simpa [hR] using hBlock
    refine ⟨fun ep h => ?_, fun ep h => ?_⟩
    · rcases hAS with h' | h' <;> rw [h'] at h <;> simp at h
    · rcases hAS with h' | h' <;> rcases h with hh | hh <;> rw [h'] at hh <;>
        first
        | (injection hh with hEp; subst hEp; rcases hBS with hb | hb <;> simp [hb])
        | simp at hh

-- ============================================================================
-- WS-L3/L3-C3: ipcStateQueueConsistent preservation — sub-operation helpers
-- ============================================================================

/-- WS-L3/L3-C2: PopHead preserves ipcStateQueueConsistent. PopHead does not
modify any thread's ipcState and preserves all endpoints, so the forward
implication (blocked → endpoint exists) is maintained. -/
theorem endpointQueuePopHead_preserves_ipcStateQueueConsistent
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (headTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st'))
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid' tcb' hTcb'
  -- Step 1: find the pre-state TCB with same ipcState
  obtain ⟨tcb, hTcb, hIpc⟩ := endpointQueuePopHead_tcb_ipcState_backward
    endpointId isReceiveQ st st' tid tid' tcb' hObjInv hStep hTcb'
  -- Step 2: apply pre-state invariant
  have hPre := hInv tid' tcb hTcb
  -- Step 3: show endpoints survive the operation
  rw [← hIpc]
  match h : tcb.ipcState with
  | .ready | .blockedOnNotification _ | .blockedOnReply _ => trivial
  | .blockedOnSend epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact endpointQueuePopHead_endpoint_forward endpointId isReceiveQ st st' tid headTcb epId ep hObjInv hStep hEp
  | .blockedOnReceive epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact endpointQueuePopHead_endpoint_forward endpointId isReceiveQ st st' tid headTcb epId ep hObjInv hStep hEp
  | .blockedOnCall epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact endpointQueuePopHead_endpoint_forward endpointId isReceiveQ st st' tid headTcb epId ep hObjInv hStep hEp

/-- WS-L3/L3-C2: Enqueue preserves ipcStateQueueConsistent. Enqueue does not
modify any thread's ipcState and preserves all endpoints. -/
theorem endpointQueueEnqueue_preserves_ipcStateQueueConsistent
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (enqueueTid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid' tcb' hTcb'
  obtain ⟨tcb, hTcb, hIpc⟩ := endpointQueueEnqueue_tcb_ipcState_backward
    endpointId isReceiveQ enqueueTid st st' tid' tcb' hObjInv hStep hTcb'
  have hPre := hInv tid' tcb hTcb
  rw [← hIpc]
  match h : tcb.ipcState with
  | .ready | .blockedOnNotification _ | .blockedOnReply _ => trivial
  | .blockedOnSend epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact endpointQueueEnqueue_endpoint_forward endpointId isReceiveQ enqueueTid st st' epId ep hObjInv hStep hEp
  | .blockedOnReceive epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact endpointQueueEnqueue_endpoint_forward endpointId isReceiveQ enqueueTid st st' epId ep hObjInv hStep hEp
  | .blockedOnCall epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact endpointQueueEnqueue_endpoint_forward endpointId isReceiveQ enqueueTid st st' epId ep hObjInv hStep hEp

-- ============================================================================
-- WS-L3/L3-C3: ipcStateQueueConsistent preservation — sub-operation helpers
-- ============================================================================

/-- WS-L3/L3-C3 helper: `ensureRunnable` preserves `ipcStateQueueConsistent`.
`ensureRunnable` only modifies the scheduler (run queue), not objects. -/
theorem ensureRunnable_preserves_ipcStateQueueConsistent
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent (ensureRunnable st tid) :=
  ipcStateQueueConsistent_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st tid) hInv

/-- WS-L3/L3-C3 helper: `removeRunnable` preserves `ipcStateQueueConsistent`.
`removeRunnable` only modifies the scheduler, not objects. -/
theorem removeRunnable_preserves_ipcStateQueueConsistent
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent (removeRunnable st tid) :=
  ipcStateQueueConsistent_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st tid) hInv

/-- WS-L3/L3-C3 helper: `storeTcbIpcStateAndMessage` preserves
`ipcStateQueueConsistent` when the new ipcState satisfies the invariant
obligation in the pre-state. Specifically:
- If ipc = blockedOnSend/Receive/Call epId, then the endpoint at epId
  must exist in the pre-state (the operation preserves it).
- If ipc = ready/blockedOnReply/blockedOnNotification, no obligation. -/
theorem storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (hInv : ipcStateQueueConsistent st)
    (hNewIpc : match ipc with
      | .blockedOnSend epId => ∃ ep, st.objects[epId]? = some (.endpoint ep)
      | .blockedOnReceive epId => ∃ ep, st.objects[epId]? = some (.endpoint ep)
      | .blockedOnCall epId => ∃ ep, st.objects[epId]? = some (.endpoint ep)
      | _ => True) :
    ipcStateQueueConsistent st' := by
  intro tid' tcb' hTcb'
  by_cases hEq : tid'.toObjId = tid.toObjId
  · -- Target TCB: ipcState was set to `ipc`
    have hIpcEq := storeTcbIpcStateAndMessage_ipcState_eq st st' tid ipc msg hObjInv hStep tcb' (hEq ▸ hTcb')
    rw [hIpcEq]
    cases ipc with
    | ready | blockedOnNotification _ | blockedOnReply _ => trivial
    | blockedOnSend epId =>
      obtain ⟨ep, hEp⟩ := hNewIpc
      exact ⟨ep, storeTcbIpcStateAndMessage_preserves_endpoint st st' tid _ msg epId ep hObjInv hEp hStep⟩
    | blockedOnReceive epId =>
      obtain ⟨ep, hEp⟩ := hNewIpc
      exact ⟨ep, storeTcbIpcStateAndMessage_preserves_endpoint st st' tid _ msg epId ep hObjInv hEp hStep⟩
    | blockedOnCall epId =>
      obtain ⟨ep, hEp⟩ := hNewIpc
      exact ⟨ep, storeTcbIpcStateAndMessage_preserves_endpoint st st' tid _ msg epId ep hObjInv hEp hStep⟩
  · -- Non-target TCB: object unchanged, pre-state invariant applies
    have hObjEq := storeTcbIpcStateAndMessage_preserves_objects_ne st st' tid ipc msg tid'.toObjId hEq hObjInv hStep
    rw [hObjEq] at hTcb'
    have hPre := hInv tid' tcb' hTcb'
    match h : tcb'.ipcState with
    | .ready | .blockedOnNotification _ | .blockedOnReply _ => trivial
    | .blockedOnSend epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbIpcStateAndMessage_preserves_endpoint st st' tid ipc msg epId ep hObjInv hEp hStep⟩
    | .blockedOnReceive epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbIpcStateAndMessage_preserves_endpoint st st' tid ipc msg epId ep hObjInv hEp hStep⟩
    | .blockedOnCall epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbIpcStateAndMessage_preserves_endpoint st st' tid ipc msg epId ep hObjInv hEp hStep⟩

/-- `storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st')
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid' tcb' hTcb'
  by_cases hEq : tid'.toObjId = tid.toObjId
  · -- Target TCB: ThreadIpcState.ready was set to `ThreadIpcState.ready`
    have hIpcEq := storeTcbSignalWoken_ipcState_eq st st' tid badge hObjInv hStep tcb' (hEq ▸ hTcb')
    rw [hIpcEq]; trivial
  · -- Non-target TCB: object unchanged, pre-state invariant applies
    have hObjEq := storeTcbSignalWoken_preserves_objects_ne st st' tid badge tid'.toObjId hEq hObjInv hStep
    rw [hObjEq] at hTcb'
    have hPre := hInv tid' tcb' hTcb'
    match h : tcb'.ipcState with
    | .ready | .blockedOnNotification _ | .blockedOnReply _ => trivial
    | .blockedOnSend epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbSignalWoken_preserves_endpoint st st' tid badge epId ep hObjInv hEp hStep⟩
    | .blockedOnReceive epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbSignalWoken_preserves_endpoint st st' tid badge epId ep hObjInv hEp hStep⟩
    | .blockedOnCall epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbSignalWoken_preserves_endpoint st st' tid badge epId ep hObjInv hEp hStep⟩

/-- Finding F-1: `storeTcbReceiveComplete` preserves `ipcStateQueueConsistent`.
The stored ipcState is `.ready`, which carries no endpoint-existence obligation,
so no `hNewIpc` precondition is needed. Mirror of
`storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent`. -/
theorem storeTcbReceiveComplete_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st')
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid' tcb' hTcb'
  by_cases hEq : tid'.toObjId = tid.toObjId
  · -- Target TCB: ipcState was set to `.ready`, no obligation
    have hIpcEq := storeTcbReceiveComplete_ipcState_eq st st' tid msg hObjInv hStep tcb' (hEq ▸ hTcb')
    rw [hIpcEq]; trivial
  · -- Non-target TCB: object unchanged, pre-state invariant applies
    have hObjEq := storeTcbReceiveComplete_preserves_objects_ne st st' tid msg tid'.toObjId hEq hObjInv hStep
    rw [hObjEq] at hTcb'
    have hPre := hInv tid' tcb' hTcb'
    match h : tcb'.ipcState with
    | .ready | .blockedOnNotification _ | .blockedOnReply _ => trivial
    | .blockedOnSend epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbReceiveComplete_preserves_endpoint st st' tid msg epId ep hObjInv hEp hStep⟩
    | .blockedOnReceive epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbReceiveComplete_preserves_endpoint st st' tid msg epId ep hObjInv hEp hStep⟩
    | .blockedOnCall epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbReceiveComplete_preserves_endpoint st st' tid msg epId ep hObjInv hEp hStep⟩

/-- WS-L3/L3-C3 helper: `storeTcbIpcState` preserves `ipcStateQueueConsistent`
under the same conditions as `storeTcbIpcStateAndMessage`. -/
theorem storeTcbIpcState_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st')
    (hInv : ipcStateQueueConsistent st)
    (hNewIpc : match ipc with
      | .blockedOnSend epId => ∃ ep, st.objects[epId]? = some (.endpoint ep)
      | .blockedOnReceive epId => ∃ ep, st.objects[epId]? = some (.endpoint ep)
      | .blockedOnCall epId => ∃ ep, st.objects[epId]? = some (.endpoint ep)
      | _ => True) :
    ipcStateQueueConsistent st' := by
  intro tid' tcb' hTcb'
  by_cases hEq : tid'.toObjId = tid.toObjId
  · have hIpcEq := storeTcbIpcState_ipcState_eq st st' tid ipc hObjInv hStep tcb' (hEq ▸ hTcb')
    rw [hIpcEq]
    cases ipc with
    | ready | blockedOnNotification _ | blockedOnReply _ => trivial
    | blockedOnSend epId =>
      obtain ⟨ep, hEp⟩ := hNewIpc
      exact ⟨ep, storeTcbIpcState_preserves_endpoint st st' tid _ epId ep hEp hObjInv hStep⟩
    | blockedOnReceive epId =>
      obtain ⟨ep, hEp⟩ := hNewIpc
      exact ⟨ep, storeTcbIpcState_preserves_endpoint st st' tid _ epId ep hEp hObjInv hStep⟩
    | blockedOnCall epId =>
      obtain ⟨ep, hEp⟩ := hNewIpc
      exact ⟨ep, storeTcbIpcState_preserves_endpoint st st' tid _ epId ep hEp hObjInv hStep⟩
  · have hObjEq := storeTcbIpcState_preserves_objects_ne st st' tid ipc tid'.toObjId hEq hObjInv hStep
    rw [hObjEq] at hTcb'
    have hPre := hInv tid' tcb' hTcb'
    match h : tcb'.ipcState with
    | .ready | .blockedOnNotification _ | .blockedOnReply _ => trivial
    | .blockedOnSend epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbIpcState_preserves_endpoint st st' tid ipc epId ep hEp hObjInv hStep⟩
    | .blockedOnReceive epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbIpcState_preserves_endpoint st st' tid ipc epId ep hEp hObjInv hStep⟩
    | .blockedOnCall epId =>
      rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
      exact ⟨ep, storeTcbIpcState_preserves_endpoint st st' tid ipc epId ep hEp hObjInv hStep⟩

/-- WS-L3/L3-C3 helper: `storeTcbPendingMessage` preserves
`ipcStateQueueConsistent`. This operation only changes pendingMessage,
not ipcState, so the invariant is trivially preserved. -/
theorem storeTcbPendingMessage_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st')
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid' tcb' hTcb'
  obtain ⟨tcb, hTcb, hIpc⟩ := storeTcbPendingMessage_tcb_ipcState_backward st st' tid msg tid' tcb' hObjInv hStep hTcb'
  have hPre := hInv tid' tcb hTcb
  rw [← hIpc]
  match h : tcb.ipcState with
  | .ready | .blockedOnNotification _ | .blockedOnReply _ => trivial
  | .blockedOnSend epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact ⟨ep, storeTcbPendingMessage_preserves_endpoint st st' tid msg epId ep hObjInv hEp hStep⟩
  | .blockedOnReceive epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact ⟨ep, storeTcbPendingMessage_preserves_endpoint st st' tid msg epId ep hObjInv hEp hStep⟩
  | .blockedOnCall epId =>
    rw [h] at hPre; obtain ⟨ep, hEp⟩ := hPre
    exact ⟨ep, storeTcbPendingMessage_preserves_endpoint st st' tid msg epId ep hObjInv hEp hStep⟩

-- ============================================================================
-- WS-L3/L3-C3: ipcStateQueueConsistent preservation — high-level IPC ops
-- ============================================================================

-- ============================================================================
-- WS-SM SM6.D reply-fold (PR #827 review #3): per-conjunct `consumeCallerReply`
-- frames. Placed before the first folded `endpointReply*` peel in this file;
-- built on the `Model/State.lean` consume transport drivers only.
-- ============================================================================

/-- WS-L3/L3-C3: endpointSendDual preserves ipcStateQueueConsistent.
Handshake path: PopHead (preserves) → storeTcbIpcStateAndMessage to .ready
(removes obligation) → ensureRunnable (preserves).
Blocking path: Enqueue (preserves) → storeTcbIpcStateAndMessage to
.blockedOnSend endpointId (endpoint exists from initial lookup) →
removeRunnable (preserves). -/
theorem endpointSendDual_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : ipcStateQueueConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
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
          obtain ⟨receiver, _tcb, stPop⟩ := triple
          cases hMsg : storeTcbReceiveComplete stPop receiver (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hObjInvPop : stPop.objects.invExt :=
              endpointQueuePopHead_preserves_objects_invExt endpointId true st stPop receiver _tcb hObjInv hPop
            exact ensureRunnable_preserves_ipcStateQueueConsistent _ _ <|
              storeTcbReceiveComplete_preserves_ipcStateQueueConsistent _ _ _ _ hObjInvPop hMsg
                (endpointQueuePopHead_preserves_ipcStateQueueConsistent endpointId true st stPop receiver _tcb
                  hObjInv hPop hInv)
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hObjInvEnq : st1.objects.invExt :=
              endpointQueueEnqueue_preserves_objects_invExt endpointId false sender st st1 hObjInv hEnq
            exact ipcStateQueueConsistent_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_ipcStateQueueConsistent _ _ <|
              storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvEnq hMsg
                (endpointQueueEnqueue_preserves_ipcStateQueueConsistent endpointId false sender st st1
                  hObjInv hEnq hInv)
                (endpointQueueEnqueue_endpoint_forward _ _ sender st st1 endpointId ep hObjInv hEnq hObj)

/-- WS-L3/L3-C3: endpointReceiveDual preserves ipcStateQueueConsistent.
Rendezvous (call): PopHead → storeTcbIpcStateAndMessage(.blockedOnReply, trivial)
→ storeTcbPendingMessage (preserves).
Rendezvous (send): PopHead → storeTcbIpcStateAndMessage(.ready, trivial) →
ensureRunnable → storeTcbPendingMessage (preserves).
Blocking: Enqueue → storeTcbIpcState(.blockedOnReceive epId, endpoint exists)
→ removeRunnable (preserves). -/
theorem endpointReceiveDual_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver resultTid : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : ipcStateQueueConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (resultTid, st')) :
    ipcStateQueueConsistent st' := by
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
        | ok triple =>
          simp only [hHead, hPop] at hStep
          obtain ⟨sender, senderTcb, stPop⟩ := triple
          have hObjInvPop : stPop.objects.invExt :=
            endpointQueuePopHead_preserves_objects_invExt endpointId false st stPop sender senderTcb hObjInv hPop
          have hInvPop := endpointQueuePopHead_preserves_ipcStateQueueConsistent
            endpointId false st stPop sender senderTcb hObjInv hPop hInv
          -- Branch on senderWasCall
          split at hStep
          · -- Call path: storeTcbIpcStateAndMessage(.blockedOnReply) → linkCallerReply → receiver update
            by_cases hLk :
              ((senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome) = true
            case neg =>
              -- A `Call` that links no reply: the caller is completed `Inactive`.
              rw [ite_eq_right hLk] at hStep
              cases hMsg : storeTcbIpcStateAndMessage stPop sender .ready none with
              | error e => simp [hMsg] at hStep
              | ok st2 =>
                simp only [hMsg] at hStep
                -- AK1-D: atomic (.ready, senderMsg) receiver update
                cases hPM : storeTcbIpcStateAndMessage (st2.updateTcb sender (TCB.inactiveAfterCall true)) receiver .ready (some (blockedSenderMessage stPop sender senderTcb)) with
                | error e => simp [hPM] at hStep
                | ok st3 =>
                  simp only [hPM] at hStep
                  have hEq : st3 = st' := by
                    have := Except.ok.inj hStep; exact (Prod.mk.inj this).2
                  subst hEq
                  have hObjInvMsgS : st2.objects.invExt :=
                    storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInvPop hMsg
                  have hObjInvEns : (st2.updateTcb sender (TCB.inactiveAfterCall true)).objects.invExt :=
                    SystemState.updateTcb_preserves_objects_invExt st2 sender ((TCB.inactiveAfterCall true))
                      (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)
                  exact storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvEns hPM
                    (ipcStateQueueConsistent_of_readViewAgreement
                      (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 sender true hObjInvMsgS)
                      (storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvPop hMsg hInvPop trivial)) trivial
            rw [ite_eq_left hLk] at hStep
            cases hMsg : storeTcbIpcStateAndMessage stPop sender (.blockedOnReply endpointId) none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInvPop hMsg
              have hInvMsg := storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvPop hMsg hInvPop trivial
              -- WS-SM SM6.D (#7.1 fold): atomic reply-link of the dequeued caller.
              cases hReplyId : replyId with
              | none => simp [hReplyId] at hStep
              | some rid =>
                simp only [hReplyId] at hStep
                cases hLink : SystemState.linkCallerReply sender rid st2 with
                | error e => simp [hLink] at hStep
                | ok pLink =>
                  obtain ⟨_, stLinked⟩ := pLink
                  simp only [hLink] at hStep
                  have hObjInvLink : stLinked.objects.invExt :=
                    linkCallerReply_preserves_objects_invExt st2 stLinked sender rid hObjInvMsg hLink
                  have hInvLink := linkCallerReply_preserves_ipcStateQueueConsistent st2 stLinked sender rid hInvMsg hObjInvMsg hLink
                  -- AK1-D: atomic (.ready, senderMsg) receiver update
                  cases hPM : storeTcbIpcStateAndMessage stLinked receiver .ready (some (blockedSenderMessage stPop sender senderTcb)) with
                  | error e => simp [hPM] at hStep
                  | ok st3 =>
                    simp only [hPM] at hStep
                    have hEq : st3 = st' := by
                      have := Except.ok.inj hStep; exact (Prod.mk.inj this).2
                    subst hEq
                    exact storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvLink hPM
                        hInvLink trivial
          · -- Send path: storeTcbIpcStateAndMessage(.ready) → ensureRunnable → storeTcbPendingMessage
            cases hMsg : storeTcbIpcStateAndMessage stPop sender .ready none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              -- AK1-D: atomic (.ready, senderMsg) receiver update
              cases hPM : storeTcbIpcStateAndMessage (ensureRunnable st2 sender) receiver .ready (some (blockedSenderMessage stPop sender senderTcb)) with
              | error e => simp [hPM] at hStep
              | ok st3 =>
                simp only [hPM] at hStep
                have hEq : st3 = st' := by
                  have := Except.ok.inj hStep; exact (Prod.mk.inj this).2
                subst hEq
                have hObjInvMsgS : st2.objects.invExt :=
                  storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInvPop hMsg
                have hObjInvEns : (ensureRunnable st2 sender).objects.invExt :=
                  ensureRunnable_objects_invExt st2 sender hObjInvMsgS
                exact storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvEns hPM
                  (ensureRunnable_preserves_ipcStateQueueConsistent _ _
                    (storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvPop hMsg hInvPop trivial)) trivial
      | none =>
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
          have hInvClean := cleanupPreReceiveDonation_preserves_ipcStateQueueConsistent st receiver hObjInv hInv
          have hObjClean := cleanupPreReceiveDonation_endpoint_forward st receiver hObjInv endpointId ep hObj
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hObjInvEnqR : st1.objects.invExt :=
                endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
              have hObjInv2 : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnqR hIpc
              have hInv2 :=
                storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvEnqR hIpc
                  (endpointQueueEnqueue_preserves_ipcStateQueueConsistent endpointId true receiver (cleanupPreReceiveDonation st receiver) st1
                    hObjInvClean hEnq hInvClean)
                  (endpointQueueEnqueue_endpoint_forward _ _ receiver (cleanupPreReceiveDonation st receiver) st1 endpointId ep hObjInvClean hEnq hObjClean)
              -- WS-SM SM6.D (#7.1 fold): server-first stash store on the blocked receiver.
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact removeRunnable_preserves_ipcStateQueueConsistent _ _ hInv2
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
                  have hTcbPre : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
                    (SystemState.getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
                  have hTcbPreR := (SystemState.recordReplyStasher_getElem?_tcb_iff st2
                    (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2).mpr hTcbPre
                  exact removeRunnable_preserves_ipcStateQueueConsistent _ _
                    (storeObject_tcb_readAgree_preserves_ipcStateQueueConsistent
                      _ stStashed receiver.toObjId rTcb
                      { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId } rfl
                      (recordReplyStasher_preserves_ipcStateQueueConsistent hObjInv2 hInv2) hObjInv2r hTcbPreR hStash)

-- ============================================================================
-- WS-SM SM6.D reply-fold (PR #827 review #3): per-conjunct `consumeCallerReply`
-- frames. Placed before the first folded `endpointReply*` peel in this file;
-- built on the `Model/State.lean` consume transport drivers only.
-- ============================================================================

-- WS-RR RR3.2: `consumeCallerReply_preserves_blockedThreadsPendingMessageConsistent`
-- moved to `IPC/Invariant/WaitingThreadHelpers.lean`. It was the single name
-- this module supplied to `Structural/PerOperation.lean`, and that one edge is
-- what forced `PerOperation` to sit *downstream* of the bundles that need its
-- establishers. With the theorem upstream of both, the edge reverses and the
-- `ipcInvariantFull` bundles here can call the per-transition establishers
-- directly instead of threading their conjuncts as post-state hypotheses.

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `ipcStateQueueConsistent` —
every blocked TCB's `ipcState` is preserved and the endpoint witnesses transport
forward unchanged. -/
theorem consumeCallerReply_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : ipcStateQueueConsistent st)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  have hNT := consumeCallerReply_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  have hFwd := consumeCallerReply_tcb_forward st st' caller rid hObjInv hStep
  intro tid tcb hObj
  obtain ⟨ty, hStObj, hIS, _⟩ := hFwd tid.toObjId tcb hObj
  have hbase := hInv tid ty hStObj
  rw [hIS]
  cases hq : ty.ipcState with
  | ready => exact True.intro
  | blockedOnNotification _ => exact True.intro
  | blockedOnReply _ => exact True.intro
  | blockedOnSend epId =>
      rw [hq] at hbase
      obtain ⟨ep, hEp⟩ := hbase
      exact ⟨ep, (hNT epId (.endpoint ep)
        (fun tt => by exact KernelObject.noConfusion)
        (fun rr => by exact KernelObject.noConfusion)).mpr hEp⟩
  | blockedOnReceive epId =>
      rw [hq] at hbase
      obtain ⟨ep, hEp⟩ := hbase
      exact ⟨ep, (hNT epId (.endpoint ep)
        (fun tt => by exact KernelObject.noConfusion)
        (fun rr => by exact KernelObject.noConfusion)).mpr hEp⟩
  | blockedOnCall epId =>
      rw [hq] at hbase
      obtain ⟨ep, hEp⟩ := hbase
      exact ⟨ep, (hNT epId (.endpoint ep)
        (fun tt => by exact KernelObject.noConfusion)
        (fun rr => by exact KernelObject.noConfusion)).mpr hEp⟩

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `blockedThreadTimeoutConsistent`
— `timeoutBudget`/`ipcState` are preserved TCB fields and the `.schedContext`
witness transports forward. -/
theorem consumeCallerReply_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : blockedThreadTimeoutConsistent st)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    blockedThreadTimeoutConsistent st' := by
  have hNT := consumeCallerReply_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  have hFwd := consumeCallerReply_tcb_forward st st' caller rid hObjInv hStep
  intro tid tcb scId hObj hBudget
  obtain ⟨ty, hStObj, hIS, _, _, _, _, hTB⟩ := hFwd tid.toObjId tcb hObj
  obtain ⟨⟨sc, hSc⟩, hState⟩ := hInv tid ty scId hStObj (hTB ▸ hBudget)
  refine ⟨⟨sc, (hNT scId.toObjId (.schedContext sc)
    (fun tt => by exact KernelObject.noConfusion)
    (fun rr => by exact KernelObject.noConfusion)).mpr hSc⟩, ?_⟩
  rw [hIS]; exact hState

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the removal preserves it — the splice, then the
consume. -/
theorem removeCallerReplyFrame_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : ipcStateQueueConsistent st)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  rw [removeCallerReplyFrame_eq] at hStep
  exact consumeCallerReply_preserves_ipcStateQueueConsistent _ st' caller rid
    (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv)
    (cutReplyFrameOutOrSelf_preserves_ipcStateQueueConsistent st rid hObjInv hInv) hStep

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `donationChainAcyclic` —
`schedContextBinding` is a preserved TCB field. -/
theorem consumeCallerReply_preserves_donationChainAcyclic
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : donationChainAcyclic st)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    donationChainAcyclic st' := by
  have hFwd := consumeCallerReply_tcb_forward st st' caller rid hObjInv hStep
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 hB2
  obtain ⟨ty1, hSt1, _, _, _, _, hSCB1, _⟩ := hFwd tid1.toObjId tcb1 h1
  obtain ⟨ty2, hSt2, _, _, _, _, hSCB2, _⟩ := hFwd tid2.toObjId tcb2 h2
  exact hInv tid1 tid2 ty1 ty2 scId1 scId2 hSt1 hSt2 (hSCB1 ▸ hB1) (hSCB2 ▸ hB2)

-- WS-RR RR3.2: `consumeCallerReply_preserves_blockedThreadsPendingMessageConsistent`
-- moved to `IPC/Invariant/WaitingThreadHelpers.lean`. It was the single name
-- this module supplied to `Structural/PerOperation.lean`, and that one edge is
-- what forced `PerOperation` to sit *downstream* of the bundles that need its
-- establishers. With the theorem upstream of both, the edge reverses and the
-- `ipcInvariantFull` bundles here can call the per-transition establishers
-- directly instead of threading their conjuncts as post-state hypotheses.

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `donationOwnerValid` —
`schedContextBinding`/`ipcState` are preserved TCB fields; the `.schedContext`
and owner-TCB witnesses transport forward. -/
theorem consumeCallerReply_preserves_donationOwnerValid
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : donationOwnerValid st)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    donationOwnerValid st' := by
  have hNT := consumeCallerReply_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  have hFwd := consumeCallerReply_tcb_forward st st' caller rid hObjInv hStep
  have hBwd := consumeCallerReply_tcb_backward st st' caller rid hObjInv hStep
  intro tid tcb scId owner hObj hBind
  obtain ⟨ty, hStObj, _, _, _, _, hSCB, _⟩ := hFwd tid.toObjId tcb hObj
  obtain ⟨⟨sc, hSc, hBound⟩, ⟨ownerTcb, hOwner, hOwnerBind, hOwnerIpc⟩⟩ :=
    hInv tid ty scId owner hStObj (hSCB ▸ hBind)
  obtain ⟨ownerTx, hOwnerSt, hOwnerIS, _, _, _, hOwnerSCB, _⟩ :=
    hBwd owner.toObjId ownerTcb hOwner
  refine ⟨⟨sc, (hNT scId.toObjId (.schedContext sc)
    (fun tt => by exact KernelObject.noConfusion)
    (fun rr => by exact KernelObject.noConfusion)).mpr hSc, hBound⟩,
    ⟨ownerTx, hOwnerSt, ?_, ?_⟩⟩
  · rw [hOwnerSCB]; exact hOwnerBind
  · rw [hOwnerIS]; exact hOwnerIpc

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: the `consumeCallerReply` timeout-budget frame —
`timeoutBudget` is a preserved TCB field. Composes with a transition's own
`timeoutBudgetFrame` via `timeoutBudgetFrame.trans` in the folded reply peels. -/
theorem consumeCallerReply_timeoutBudgetFrame
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  have hFwd := consumeCallerReply_tcb_forward st st' caller rid hObjInv hStep
  intro tid tcb' hT
  obtain ⟨tcb, hSt, _, _, _, _, _, hTB⟩ := hFwd tid.toObjId tcb' hT
  exact ⟨tcb, hSt, hTB.symm⟩

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the removal's frame — the splice's composed with the
consume's. -/
theorem removeCallerReplyFrame_timeoutBudgetFrame
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  rw [removeCallerReplyFrame_eq] at hStep
  exact (timeoutBudgetFrame.trans (cutReplyFrameOutOrSelf_timeoutBudgetFrame st rid hObjInv)
    (consumeCallerReply_timeoutBudgetFrame _ st' caller rid
      (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv) hStep))

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `blockedOnReplyHasReplyObject`
when the answered caller is **no longer** `.blockedOnReply` — exactly the fold's
composition order, where the fused reply transition wakes the caller `.ready`
*before* tearing down its link. Every other TCB keeps its `replyObject`
untouched, and the consumed caller no longer constrains the clause. -/
theorem consumeCallerReply_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hCallerNotBlocked : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    -- Reply-leg: the `.reply` write is TCB-invisible, so both the conjunct and
    -- the caller-side ipcState exclusion transport into `st1`.
    have hFrame1 : ∀ (x : SeLe4n.ObjId) (t : TCB),
        st1.objects[x]? = some (.tcb t) → st.objects[x]? = some (.tcb t) := by
      intro x t hT
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact hT
      | some r =>
        rw [hGet] at hCons
        by_cases hx : x = rid.toObjId
        · subst hx
          rw [storeObject_objects_eq st st1 rid.toObjId _ hObjInv hCons] at hT
          cases hT
        · rw [storeObject_objects_ne st st1 rid.toObjId x _ hx hObjInv hCons] at hT
          exact hT
    have hInv1 : blockedOnReplyHasReplyObject st1 := by
      intro tid tcb ep hObj hIpc
      exact hInv tid tcb ep (hFrame1 tid.toObjId tcb hObj) hIpc
    -- TCB-leg: the caller's `replyObject := none` write is excluded by its
    -- (preserved) non-`.blockedOnReply` ipcState; every other TCB is framed.
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact hInv1
    | some tcb0 =>
      simp only [hT] at hStep
      intro tid tcb ep hObj hIpc
      by_cases hx : tid.toObjId = caller.toObjId
      · rw [hx, storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep] at hObj
        cases hObj
        exact absurd hIpc (hCallerNotBlocked tcb0
          (hFrame1 caller.toObjId tcb0 ((getTcb?_eq_some_iff st1 caller tcb0).mp hT)) ep)
      · rw [storeObject_objects_ne st1 st' caller.toObjId tid.toObjId _ hx hObjInv1 hStep] at hObj
        exact hInv1 tid tcb ep hObj hIpc

/-- WS-L3/L3-C3: endpointReply preserves ipcStateQueueConsistent.
Reply sets target from blockedOnReply to .ready (removes obligation),
then ensureRunnable (preserves). The _fromTcb variant is rewritten to
the standard form via the equivalence theorem. -/
theorem endpointReply_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (replier target : SeLe4n.ThreadId)
    (msg : IpcMessage)
    (hInv : ipcStateQueueConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      -- Rewrite _fromTcb to standard form
      rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
      -- authorized = true
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st2 =>
        simp only [hStore] at hStep
        have hMid : ipcStateQueueConsistent (ensureRunnable st2 target) :=
          ensureRunnable_preserves_ipcStateQueueConsistent _ _ <|
            storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInv hStore hInv trivial
        have hObjInvMid : (ensureRunnable st2 target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st2 target .ready (some msg) hObjInv hStore
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]
          exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact removeCallerReplyFrame_preserves_ipcStateQueueConsistent _ _ target rid
              hObjInvMid hMid hRm
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnCall _ | blockedOnNotification _ =>
      simp [hIpc] at hStep

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the removal preserves it — the splice, then the
consume. -/
theorem removeCallerReplyFrame_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : blockedOnReplyHasReplyObject st)
    (hCallerNotBlocked : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  rw [removeCallerReplyFrame_eq] at hStep
  refine consumeCallerReply_preserves_blockedOnReplyHasReplyObject _ st' caller rid
    (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv)
    (cutReplyFrameOutOrSelf_preserves_blockedOnReplyHasReplyObject st rid hObjInv hInv)
    ?_ hStep
  intro tcb hT
  exact hCallerNotBlocked tcb
    (cutReplyFrameOutOrSelf_tcb_backward st rid hObjInv _ tcb hT)

-- ============================================================================
-- WS-SM SM6.D: storing a `.reply` over a slot that already held a `.reply`
-- preserves `ipcInvariantFull`.
--
-- A `.reply` object is foreign to every `ipcInvariantFull` conjunct: no
-- conjunct dereferences a `.reply`. The uniform `reply_store_kind_agree`
-- helper below captures the single fact that drives every conjunct —
-- for every *non-reply* object kind, the pre- and post-store lookups agree
-- (the post-store slot at `id` holds `.reply r'` and the pre-store slot held
-- `.reply r`, so neither side can witness a non-reply kind at `id`, and every
-- other slot is untouched by `storeObject_objects_ne`).
-- ============================================================================

/-- T4-A (M-IPC-1): storeObject on a notification preserves ipcStateQueueConsistent.
Notification objects are neither TCBs nor endpoints, so the invariant—which only
queries TCB ipcState and endpoint existence—is trivially preserved. -/
theorem storeObject_notification_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (nid : SeLe4n.ObjId) (ntfn : Notification)
    (hNtfn : ∃ ntfn', st.objects[nid]? = some (.notification ntfn'))
    (hObjInv : st.objects.invExt)
    (hStore : storeObject nid (.notification ntfn) st = .ok ((), st'))
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid tcb hTcb
  have hNeTcb : tid.toObjId ≠ nid := by
    intro h; obtain ⟨n', hn'⟩ := hNtfn
    rw [h, storeObject_objects_eq st st' nid _ hObjInv hStore] at hTcb; cases hTcb
  rw [storeObject_objects_ne st st' nid tid.toObjId _ hNeTcb hObjInv hStore] at hTcb
  have hOrig := hInv tid tcb hTcb
  cases hIpc : tcb.ipcState with
  | blockedOnSend epId =>
    simp only [hIpc] at hOrig; obtain ⟨ep, hEp⟩ := hOrig
    have hNeEp : epId ≠ nid := by
      intro h; obtain ⟨n', hn'⟩ := hNtfn; rw [h] at hEp; rw [hn'] at hEp; cases hEp
    exact ⟨ep, by rw [storeObject_objects_ne st st' nid epId _ hNeEp hObjInv hStore]; exact hEp⟩
  | blockedOnReceive epId =>
    simp only [hIpc] at hOrig; obtain ⟨ep, hEp⟩ := hOrig
    have hNeEp : epId ≠ nid := by
      intro h; obtain ⟨n', hn'⟩ := hNtfn; rw [h] at hEp; rw [hn'] at hEp; cases hEp
    exact ⟨ep, by rw [storeObject_objects_ne st st' nid epId _ hNeEp hObjInv hStore]; exact hEp⟩
  | blockedOnCall epId =>
    simp only [hIpc] at hOrig; obtain ⟨ep, hEp⟩ := hOrig
    have hNeEp : epId ≠ nid := by
      intro h; obtain ⟨n', hn'⟩ := hNtfn; rw [h] at hEp; rw [hn'] at hEp; cases hEp
    exact ⟨ep, by rw [storeObject_objects_ne st st' nid epId _ hNeEp hObjInv hStore]; exact hEp⟩
  | ready | blockedOnReply _ | blockedOnNotification _ => trivial

/-- T4-C (M-IPC-1): notificationSignal preserves ipcStateQueueConsistent.
Signal either wakes a waiter (→ .ready, trivial) or accumulates a badge
(notification-only update, no TCB ipcState change). -/
theorem notificationSignal_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hInv : ipcStateQueueConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  unfold notificationSignal SystemState.getObject? at hStep
  cases hObj : st.objects[notificationId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | endpoint _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | notification ntfn =>
      simp only [hObj] at hStep
      -- WS-ZA ZA4.4: signal wakes the queue head.
      cases hWaiters : ntfn.waitHead with
      | some waiter =>
        -- Wake path: storeObject (notification) → storeTcbIpcStateAndMessage (waiter, .ready) → ensureRunnable
        simp only [hWaiters] at hStep
        -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
        have hD := detachNtfnHead_linksRewritten st waiter hObjInv
        have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
          (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
        generalize hStore1 : storeObject notificationId _ (detachNtfnHead st waiter) = r1 at hStep
        cases r1 with
        | error e => simp at hStep
        | ok pair1 =>
          simp only at hStep
          generalize hMsg : storeTcbSignalWoken pair1.2 waiter badge = rMsg at hStep
          cases rMsg with
          | error e => simp at hStep
          | ok st2 =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            have hObjInv1 := storeObject_preserves_objects_invExt' _ notificationId _ pair1 hD.2.1 hStore1
            exact ensureRunnable_preserves_ipcStateQueueConsistent _ _ <|
              storeTcbSignalWoken_preserves_ipcStateQueueConsistent _ _ _ _ hObjInv1 hMsg
                (storeObject_notification_preserves_ipcStateQueueConsistent _ pair1.2 notificationId _
                  ⟨ntfn, hObjD⟩ hD.2.1 hStore1 (ipcStateQueueConsistent_of_ntfnLinksRewritten hD hInv))
      | none =>
        -- Accumulate path: storeObject (notification) only
        simp only [hWaiters] at hStep
        exact storeObject_notification_preserves_ipcStateQueueConsistent st st' notificationId _
          ⟨ntfn, hObj⟩ hObjInv hStep hInv

/-- T4-C (M-IPC-1): notificationWait preserves ipcStateQueueConsistent.
Wait either consumes a pending badge (→ .ready, trivial) or blocks the waiter
on the notification (→ .blockedOnNotification, which is _ => True). -/
theorem notificationWaitPark_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (notificationId : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (result : Option SeLe4n.Badge)
    (hInv : ipcStateQueueConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : notificationWaitPark notificationId waiter st = .ok (result, st')) :
    ipcStateQueueConsistent st' := by
  unfold notificationWaitPark SystemState.getObject? at hStep
  cases hObj : st.objects[notificationId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | endpoint _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | notification ntfn =>
      simp only [hObj] at hStep
      cases hBadge : ntfn.pendingBadge with
      | some badge =>
        -- Consume path: storeObject (notification) → storeTcbIpcState (waiter, .ready)
        simp only [hBadge] at hStep
        generalize hStore1 : storeObject notificationId _ st = r1 at hStep
        cases r1 with
        | error e => simp at hStep
        | ok pair1 =>
          simp only at hStep
          cases hIpc : storeTcbIpcState pair1.2 waiter .ready with
          | error e => simp [hIpc] at hStep
          | ok st2 =>
            simp only [hIpc, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨rfl, rfl⟩ := hStep
            have hObjInv1 := storeObject_preserves_objects_invExt' st notificationId _ pair1 hObjInv hStore1
            exact storeTcbIpcState_preserves_ipcStateQueueConsistent _ _ _ _ hObjInv1 hIpc
              (storeObject_notification_preserves_ipcStateQueueConsistent st pair1.2 notificationId _
                ⟨ntfn, hObj⟩ hObjInv hStore1 hInv) trivial
      | none =>
        -- Block path: lookupTcb → storeObject (notification) → storeTcbIpcState_fromTcb (.blockedOnNotification) → removeRunnable
        simp only [hBadge] at hStep
        cases hLookup : lookupTcb st waiter with
        | none => simp [hLookup] at hStep
        | some tcb =>
          simp only [hLookup] at hStep
          split at hStep
          · simp at hStep -- already waiting → error
          · generalize hStore1 : storeObject notificationId _ st = r1 at hStep
            cases r1 with
            | error e => simp at hStep
            | ok pair1 =>
              simp only at hStep
              have hTcbObj := lookupTcb_some_objects st waiter tcb hLookup
              have hNe : waiter.toObjId ≠ notificationId := by
                intro h; rw [h] at hTcbObj; rw [hObj] at hTcbObj; cases hTcbObj
              have hTcbObj' : pair1.2.objects[waiter.toObjId]? = some (.tcb tcb) := by
                rw [storeObject_objects_ne st pair1.2 notificationId waiter.toObjId _ hNe hObjInv hStore1]
                exact hTcbObj
              have hLookup' : lookupTcb pair1.2 waiter = some tcb := by
                unfold lookupTcb SystemState.getTcb?; split
                · -- isReserved: contradiction (original lookupTcb succeeded so not reserved)
                  rename_i hRes
                  unfold lookupTcb SystemState.getTcb? at hLookup; simp [hRes] at hLookup
                · rw [hTcbObj']
              rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup'] at hStep
              cases hIpc : storeTcbIpcStateAndMessage pair1.2 waiter
                  (.blockedOnNotification notificationId) none with
              | error e => simp [hIpc] at hStep
              | ok st2 =>
                simp only [hIpc, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨rfl, rfl⟩ := hStep
                have hObjInv1 := storeObject_preserves_objects_invExt' st notificationId _ pair1 hObjInv hStore1
                exact removeRunnable_preserves_ipcStateQueueConsistent _ _ <|
                  storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInv1 hIpc
                    (storeObject_notification_preserves_ipcStateQueueConsistent st pair1.2 notificationId _
                      ⟨ntfn, hObj⟩ hObjInv hStore1 hInv) trivial

/-- T4-A (M-IPC-1): endpointCall preserves ipcStateQueueConsistent.
The handshake path sets receiver to .ready (trivial) and caller to .blockedOnReply
(falls under _ => True). The blocking path sets caller to .blockedOnCall with
an endpoint existence obligation discharged by endpointQueueEnqueue_endpoint_forward. -/
theorem endpointCall_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : ipcStateQueueConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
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
          | ok triple =>
            simp only [hPop] at hStep
            obtain ⟨receiver, _tcb, stPop⟩ := triple
            cases hMsg : storeTcbReceiveComplete stPop receiver (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              have hObjInvPop : stPop.objects.invExt :=
                endpointQueuePopHead_preserves_objects_invExt endpointId true st stPop receiver _tcb hObjInv hPop
              exact ipcStateQueueConsistent_of_readViewAgreement
                (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                  (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _
                    (storeTcbReceiveComplete_preserves_objects_invExt _ _ _ _ (by assumption) hMsg))))
                (removeRunnable_preserves_ipcStateQueueConsistent _ caller (
                  ensureRunnable_preserves_ipcStateQueueConsistent _ _ <|
                  storeTcbReceiveComplete_preserves_ipcStateQueueConsistent _ _ _ _ hObjInvPop hMsg
                    (endpointQueuePopHead_preserves_ipcStateQueueConsistent endpointId true st stPop receiver _tcb
                      hObjInv hPop hInv)))
        rw [ite_eq_left hLk] at hStep
        -- Handshake path: PopHead → storeTcbIpcStateAndMessage(receiver, .ready) → ensureRunnable →
        -- storeTcbIpcState(caller, .blockedOnReply) → removeRunnable
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok triple =>
          simp only [hPop] at hStep
          obtain ⟨receiver, _tcb, stPop⟩ := triple
          cases hMsg : storeTcbIpcStateAndMessage stPop receiver .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInvPop := endpointQueuePopHead_preserves_objects_invExt endpointId true st stPop receiver _tcb hObjInv hPop
            have hObjInvMsg := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 receiver _ _ hObjInvPop hMsg
            have hObjInvEns := ensureRunnable_objects_invExt st2 receiver hObjInvMsg
            -- AK1-C (I-M01): storeTcbIpcStateAndMessage atomically clears caller's pendingMessage
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 receiver) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st3 =>
              simp only [hIpc] at hStep
              have hISQC3 : ipcStateQueueConsistent st3 :=
                storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ none hObjInvEns hIpc
                  (ensureRunnable_preserves_ipcStateQueueConsistent _ _ <|
                    storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvPop hMsg
                      (endpointQueuePopHead_preserves_ipcStateQueueConsistent endpointId true st stPop receiver _tcb
                        hObjInv hPop hInv) trivial) trivial
              have hObjInv3 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ st3 caller _ none hObjInvEns hIpc
              -- WS-SM SM6.D (#7.3 fold): thread the server-first reply link.
              cases hLink : SystemState.linkServerStashedReply caller receiver st3 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, rfl⟩ := hStep
                have hISQC5 := linkServerStashedReply_preserves_ipcStateQueueConsistent st3 st5 caller receiver hISQC3 hObjInv3 hLink
                exact removeRunnable_preserves_ipcStateQueueConsistent _ _ hISQC5
      | none =>
        -- Blocking path: Enqueue → storeTcbIpcStateAndMessage(caller, .blockedOnCall) → removeRunnable
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            have hObjInvEnq := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
            exact ipcStateQueueConsistent_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_ipcStateQueueConsistent _ _ <|
              storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInvEnq hMsg
                (endpointQueueEnqueue_preserves_ipcStateQueueConsistent endpointId false caller st st1
                  hObjInv hEnq hInv)
                (endpointQueueEnqueue_endpoint_forward _ _ caller st st1 endpointId ep hObjInv hEnq hObj)

/-- T4-B (M-IPC-1): endpointReplyRecv preserves ipcStateQueueConsistent.
ReplyRecv first replies (target → .ready, trivial obligation), then enters
the full endpointReceiveDual path, which has proven preservation. -/
theorem endpointReplyRecv_preserves_ipcStateQueueConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : ipcStateQueueConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    ipcStateQueueConsistent st' := by
  unfold endpointReplyRecv at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hIpcS : tcb.ipcState with
    | blockedOnReply epId =>
      simp only [hIpcS] at hStep
      rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
      -- authorized
      cases hStore : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hObjInv1 := storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 replyTarget _ _ hObjInv hStore
        have hInv1 := storeTcbIpcStateAndMessage_preserves_ipcStateQueueConsistent _ _ _ _ _ hObjInv hStore hInv trivial
        have hObjInvEns := ensureRunnable_objects_invExt st1 replyTarget hObjInv1
        have hInvEns := ensureRunnable_preserves_ipcStateQueueConsistent st1 replyTarget hInv1
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO] at hStep
          -- endpointReceiveDual on ensured state
          generalize hRecv : endpointReceiveDual endpointId receiver replyId
                ((ensureRunnable st1 replyTarget)) = rRecv at hStep
          cases rRecv with
          | error e => simp at hStep
          | ok pair =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            exact endpointReceiveDual_preserves_ipcStateQueueConsistent _ _ _ _ pair.1 replyId (hInvEns) (hObjInvEns) hRecv
        | some rid =>
          simp only [hRO] at hStep
          cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable st1 replyTarget) with
          | error e => simp [hCons] at hStep
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons] at hStep
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInvEns hCons
            have hInv3 := removeCallerReplyFrame_preserves_ipcStateQueueConsistent _ _ replyTarget rid hObjInvEns hInvEns hCons
            generalize hRecv : endpointReceiveDual endpointId receiver replyId
                (st3) = rRecv at hStep
            cases rRecv with
            | error e => simp at hStep
            | ok pair =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact endpointReceiveDual_preserves_ipcStateQueueConsistent _ _ _ _ pair.1 replyId (hInv3) (hObjInv3) hRecv
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnCall _ | blockedOnNotification _ =>
      simp [hIpcS] at hStep

-- ============================================================================
-- WS-SM SM6.D: storing a `.reply` over a slot that already held a `.reply`
-- preserves `ipcInvariantFull`.
--
-- A `.reply` object is foreign to every `ipcInvariantFull` conjunct: no
-- conjunct dereferences a `.reply`. The uniform `reply_store_kind_agree`
-- helper below captures the single fact that drives every conjunct —
-- for every *non-reply* object kind, the pre- and post-store lookups agree
-- (the post-store slot at `id` holds `.reply r'` and the pre-store slot held
-- `.reply r`, so neither side can witness a non-reply kind at `id`, and every
-- other slot is untouched by `storeObject_objects_ne`).
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D: after storing `.reply r'` over a slot that held `.reply r`,
the lookup of any *non-`.reply`* object agrees between pre- and post-state.
This is the single uniform fact behind every `ipcInvariantFull` conjunct:
none of them reads a `.reply`, so each object lookup they perform is
unchanged. -/
private theorem reply_store_kind_agree
    (st st' : SystemState) (id : SeLe4n.ObjId) (r r' : SeLe4n.Kernel.Reply)
    (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.reply r))
    (hStore : storeObject id (.reply r') st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (k : KernelObject), (∀ rr, k ≠ .reply rr) →
      (st'.objects[s]? = some k ↔ st.objects[s]? = some k) := by
  intro s k hk
  by_cases hs : s = id
  · subst hs
    rw [storeObject_objects_eq st st' s (.reply r') hObjInv hStore, hPrev]
    constructor
    · intro h; cases h; exact absurd rfl (hk r')
    · intro h; cases h; exact absurd rfl (hk r)
  · rw [storeObject_objects_ne st st' id s (.reply r') hs hObjInv hStore]

-- ----------------------------------------------------------------------------
-- Conjunct 2 (`dualQueueSystemInvariant`) support: transport each sub-predicate
-- through `reply_store_kind_agree`. The three sub-predicates
-- (`dualQueueEndpointWellFormed` per endpoint, `tcbQueueLinkIntegrity`,
-- `tcbQueueChainAcyclic`) dereference only endpoints and TCBs — both non-reply.
-- ----------------------------------------------------------------------------

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D: storing a `.reply` object over a slot that already held a
`.reply` preserves the full IPC invariant. No `ipcInvariantFull` conjunct
reads `.reply` objects, and the slot held a `.reply` both before and after, so
every notification/TCB/endpoint/cnode/schedContext lookup is unchanged. -/
theorem storeObject_reply_preserves_ipcInvariantCore
    (st st' : SystemState) (id : SeLe4n.ObjId) (r r' : SeLe4n.Kernel.Reply)
    (hInv : ipcInvariantCore st) (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.reply r))
    (hStore : storeObject id (.reply r') st = .ok ((), st')) :
    ipcInvariantCore st' := by
  -- The single uniform fact: non-reply lookups agree pre/post-store.
  have hAgree := reply_store_kind_agree st st' id r r' hObjInv hPrev hStore
  -- The scheduler is untouched by `storeObject`.
  have hSched : st'.scheduler = st.scheduler :=
    storeObject_scheduler_eq st st' id (.reply r') hStore
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ipcInvariant: reads `.notification` only.
  · intro oid ntfn hObj
    exact hInv.ipcInvariant oid ntfn ((hAgree oid (.notification ntfn)
      (fun rr => by exact KernelObject.noConfusion)).mp hObj)
  -- 3. allPendingMessagesBounded: reads `.tcb` only.
  · intro tid tcb msg hObj hMsg
    exact hInv.allPendingMessagesBounded tid tcb msg
      ((hAgree tid.toObjId (.tcb tcb)
        (fun rr => by exact KernelObject.noConfusion)).mp hObj) hMsg
  -- 4. badgeWellFormed: notification badges (reads `.notification`) +
  -- capability badges (reads `.cnode`).
  · obtain ⟨hNB, hCB⟩ := hInv.badgeWellFormed
    refine ⟨?_, ?_⟩
    · intro oid ntfn badge hObj hBadge
      exact hNB oid ntfn badge ((hAgree oid (.notification ntfn)
        (fun rr => by exact KernelObject.noConfusion)).mp hObj) hBadge
    · intro oid o slot cap badge hObj hLook hBadge
      exact hCB oid o slot cap badge ((hAgree oid o
        (fun rr e => by subst e; simp [KernelObject.slotCap] at hLook)).mp hObj) hLook hBadge
  -- 5. blockedThreadsPendingMessageConsistent: reads `.tcb` only.
  · intro tid tcb hObj
    exact hInv.blockedThreadsPendingMessageConsistent tid tcb
      ((hAgree tid.toObjId (.tcb tcb)
        (fun rr => by exact KernelObject.noConfusion)).mp hObj)
  -- 10. blockedThreadTimeoutConsistent: hypothesis `.tcb`; conclusion has a
  -- `.schedContext` existence witness to transport forward.
  · intro tid tcb scId hObj hBudget
    have hTcb' := (hAgree tid.toObjId (.tcb tcb)
      (fun rr => by exact KernelObject.noConfusion)).mp hObj
    obtain ⟨⟨sc, hSc⟩, hState⟩ := hInv.blockedThreadTimeoutConsistent tid tcb scId
      hTcb' hBudget
    exact ⟨⟨sc, (hAgree scId.toObjId (.schedContext sc)
      (fun rr => by exact KernelObject.noConfusion)).mpr hSc⟩, hState⟩
  -- 11. donationChainAcyclic: two `.tcb` hypotheses only.
  · intro tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 hB2
    exact hInv.donationChainAcyclic tid1 tid2 tcb1 tcb2 scId1 scId2
      ((hAgree tid1.toObjId (.tcb tcb1)
        (fun rr => by exact KernelObject.noConfusion)).mp h1)
      ((hAgree tid2.toObjId (.tcb tcb2)
        (fun rr => by exact KernelObject.noConfusion)).mp h2) hB1 hB2
  -- 12. donationOwnerValid: hypothesis `.tcb`; conclusion has a `.schedContext`
  -- witness and an owner `.tcb` witness to transport forward.
  · intro tid tcb scId owner hObj hBind
    have hTcb' := (hAgree tid.toObjId (.tcb tcb)
      (fun rr => by exact KernelObject.noConfusion)).mp hObj
    obtain ⟨⟨sc, hSc, hBound⟩, ⟨ownerTcb, hOwner, hOwnerBind, hOwnerIpc⟩⟩ :=
      hInv.donationOwnerValid tid tcb scId owner hTcb' hBind
    refine ⟨⟨sc, (hAgree scId.toObjId (.schedContext sc)
      (fun rr => by exact KernelObject.noConfusion)).mpr hSc, hBound⟩,
      ⟨ownerTcb, (hAgree owner.toObjId (.tcb ownerTcb)
        (fun rr => by exact KernelObject.noConfusion)).mpr hOwner,
        hOwnerBind, hOwnerIpc⟩⟩
  -- 14. donationBudgetTransfer: two `.tcb` hypotheses only.
  · intro tid1 tid2 tcb1 tcb2 scId hObj1 hObj2 hNe hSc1 hSc2
    exact hInv.donationBudgetTransfer tid1 tid2 tcb1 tcb2 scId
      ((hAgree tid1.toObjId (.tcb tcb1)
        (fun rr => by exact KernelObject.noConfusion)).mp hObj1)
      ((hAgree tid2.toObjId (.tcb tcb2)
        (fun rr => by exact KernelObject.noConfusion)).mp hObj2) hNe hSc1 hSc2

-- ============================================================================
-- WS-SM SM6.D: storing a `.tcb` that differs from the stored slot's previous
-- TCB only in `replyObject` preserves `ipcInvariantFull`.
--
-- Unlike the `.reply` store above (whose changed slot is foreign to every
-- conjunct), the changed slot here stays a `.tcb`, so the uniform driver is
-- split in two:
-- (a) for every *non-`.tcb`* object kind the pre/post lookups still agree
-- (`tcb_replyObject_store_nonTcb_agree`), exactly as in the `.reply`
-- case; and
-- (b) for `.tcb` lookups the post-store TCB at `id` is
-- `{ tcb with replyObject := v }`, which agrees with `tcb` on every
-- field any conjunct reads (ipcState, pendingMessage,
-- queueNext/Prev/PPrev, schedContextBinding, timeoutBudget) — a
-- structure update of `replyObject` leaves all other projections
-- definitionally equal. `tcb_replyObject_store_tcb_forward` /
-- `_backward` expose those read-field equalities in each direction.
-- No `ipcInvariantFull` conjunct reads `replyObject`.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D: after storing `.tcb { tcb with replyObject := v }` over a slot
that held `.tcb tcb`, the lookup of any *non-`.tcb`* object agrees between pre-
and post-state. This drives every conjunct that dereferences a notification,
endpoint, cnode, or schedContext: the slot at `id` holds a `.tcb` both before
and after, so neither side can witness a non-`.tcb` kind there, and every other
slot is untouched by `storeObject_objects_ne`. -/
private theorem tcb_replyObject_store_nonTcb_agree
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (k : KernelObject), (∀ tt, k ≠ .tcb tt) →
      (st'.objects[s]? = some k ↔ st.objects[s]? = some k) := by
  intro s k hk
  by_cases hs : s = id
  · subst hs
    rw [storeObject_objects_eq st st' s (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) hObjInv hStore,
        hPrev]
    constructor
    · intro h; cases h; exact absurd rfl (hk _)
    · intro h; cases h; exact absurd rfl (hk _)
  · rw [storeObject_objects_ne st st' id s (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) hs hObjInv hStore]

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D: a post-store `.tcb` lookup transports back to a pre-store
`.tcb` lookup, agreeing on every field any `ipcInvariantFull` conjunct reads.
At `id` the post-store TCB is `{ tcb with replyObject := v }`, whose
non-`replyObject` projections equal `tcb`'s by `rfl`; elsewhere the TCB is
literally unchanged. -/
private theorem tcb_replyObject_store_tcb_forward
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (tx : TCB), st'.objects[s]? = some (.tcb tx) →
      ∃ ty, st.objects[s]? = some (.tcb ty) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget := by
  intro s tx hObj
  by_cases hs : s = id
  · subst hs
    rw [storeObject_objects_eq st st' s (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) hObjInv hStore] at hObj
    cases hObj
    exact ⟨tcb, hPrev, rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩
  · rw [storeObject_objects_ne st st' id s (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) hs hObjInv hStore]
      at hObj
    exact ⟨tx, hObj, rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D: a pre-store `.tcb` lookup transports forward to a post-store
`.tcb` lookup, agreeing on every read field. Symmetric counterpart of
`tcb_replyObject_store_tcb_forward`; used to push object witnesses that appear
in conjunct *goals* (queue boundaries, link-integrity duals) forward to the
post-state. -/
private theorem tcb_replyObject_store_tcb_backward
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (ty : TCB), st.objects[s]? = some (.tcb ty) →
      ∃ tx, st'.objects[s]? = some (.tcb tx) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget := by
  intro s ty hObj
  by_cases hs : s = id
  · subst hs
    rw [hPrev] at hObj
    cases hObj
    exact ⟨{ tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v },
      storeObject_objects_eq st st' s (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) hObjInv hStore,
      rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩
  · refine ⟨ty, ?_, rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩
    rw [storeObject_objects_ne st st' id s (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) hs hObjInv hStore]
    exact hObj

-- ----------------------------------------------------------------------------
-- Conjunct 2 (`dualQueueSystemInvariant`) support: the three sub-predicates
-- dereference only endpoints and TCBs. Endpoints transport via the non-`.tcb`
-- iff; `.tcb` lookups transport via the forward/backward field-agreement
-- helpers (queueNext/queuePrev are among the preserved fields, so each queue
-- link carries through unchanged).
-- ----------------------------------------------------------------------------

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.0), generalised at WS-RR RR2.5: the reusable `ipcInvariantCore`
driver. Given the neither-`.tcb`-nor-`.schedContext` kind agreement (`hNT`), the
SchedContext *survival* clause (`hSC` — the key still holds a SchedContext, whose
value may differ), the forward/backward read-field agreement (`hFwd`/`hBwd` over
ipcState, pendingMessage, queueNext/Prev/PPrev, timeoutBudget), the eleven
conjuncts that read **no** `schedContextBinding` transport across the agreement; the three that do (`donationChainAcyclic`,
`donationOwnerValid`, `donationBudgetTransfer`) are supplied
on the post-state.

`hSC` is weaker than kind agreement on purpose: the only binding-free conjunct
that touches a SchedContext is `blockedThreadTimeoutConsistent`, and it asks only
that the referenced object still *be* a SchedContext. A donation rebinds
`SchedContext.boundThread`, so it can satisfy survival but never value equality.

The binding is deliberately *absent* from the agreement. A transition that
frames it recovers the original all-14 discharge through
`storeObject_tcb_ipcInvariantCore_of_agreements` below, which is this driver
instantiated with the three conjuncts proved from the binding agreement. A
transition that **writes** a binding — donation is the only one — cannot state
that agreement at all, and takes this driver directly, proving the trio from
its own post-state characterisation (`Kernel/IPC/Invariant/DonationPreservation.lean`).
Before RR2.5 the binding sat inside the agreement, so the donation primitives
had no route to the eleven and no bundle theorem at all. -/
theorem ipcInvariantCore_of_nonBindingAgreements
    (st st' : SystemState)
    -- WS-RR RR3.12: the pre-state hypothesis names the eleven conjuncts this
    -- transport actually reads. The three donation ones are taken at the
    -- **post**-state, so demanding them of the pre-state as well (the former
    -- `ipcInvariantCore st`) blocked every caller whose pre-state is mid-reply,
    -- where `donationOwnerValid` is false.
    (hInv : ipcInvariantCoreNonDonation st)
    -- WS-OD OD3.2: Replies are excluded too.  This driver reads `hNT` only at
    -- notifications, endpoints and CNodes, and the donation return's reply-stack
    -- pop rewrites one Reply's stack links — so demanding whole-object agreement
    -- at Replies would be demanding a fact no caller of this driver uses and one
    -- caller cannot supply.
    (hNT : ∀ (s : SeLe4n.ObjId) (k : KernelObject), (∀ tt, k ≠ .tcb tt) →
      (∀ sc, k ≠ .schedContext sc) → (∀ r, k ≠ .reply r) →
      (st'.objects[s]? = some k ↔ st.objects[s]? = some k))
    (hSC : ∀ (s : SeLe4n.ObjId) (sc : SchedContext),
      st.objects[s]? = some (.schedContext sc) →
      ∃ sc', st'.objects[s]? = some (.schedContext sc'))
    (hFwd : ∀ (s : SeLe4n.ObjId) (tx : TCB), st'.objects[s]? = some (.tcb tx) →
      ∃ ty, st.objects[s]? = some (.tcb ty) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.timeoutBudget = ty.timeoutBudget)
    (hAcyclic : donationChainAcyclic st') (hOwnerValid : donationOwnerValid st')
    (hBudgetTransfer : donationBudgetTransfer st') :
    ipcInvariantCore st' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ipcInvariant: reads `.notification` only → (a).
  · intro oid ntfn hObj
    exact hInv.ipcInvariant oid ntfn ((hNT oid (.notification ntfn)
      (fun tt => by exact KernelObject.noConfusion)
        (fun sc => by exact KernelObject.noConfusion)
        (fun r => by exact KernelObject.noConfusion)).mp hObj)
  -- 3. allPendingMessagesBounded: reads `tcb.pendingMessage` → (b) forward.
  · intro tid tcb msg hObj hMsg
    obtain ⟨ty, hStObj, _, hPM, _⟩ := hFwd tid.toObjId tcb hObj
    -- **WS-RR RR8.16 (`v0.35.190`)**: the pre-state message need only BOUND the
    -- post-state one, which is what this conjunct reads; the revocation sweep
    -- drops capabilities from a message in flight, so equality is unavailable.
    have hSome := hPM.1
    cases hTy : ty.pendingMessage with
    | none => rw [hMsg, hTy] at hSome; simp at hSome
    | some msg' =>
        exact hPM.2 msg msg' hMsg hTy (hInv.allPendingMessagesBounded tid ty msg' hStObj hTy)
  -- 4. badgeWellFormed: `.notification` + `.cnode` → (a).
  · obtain ⟨hNB, hCB⟩ := hInv.badgeWellFormed
    refine ⟨?_, ?_⟩
    · intro oid ntfn badge hObj hBadge
      exact hNB oid ntfn badge ((hNT oid (.notification ntfn)
        (fun tt => by exact KernelObject.noConfusion)
        (fun sc => by exact KernelObject.noConfusion)
        (fun r => by exact KernelObject.noConfusion)).mp hObj) hBadge
    · exact capabilityBadgesWellFormed_holds st'
  -- 5. blockedThreadsPendingMessageConsistent: reads `tcb.ipcState`+`pendingMessage` → (b).
  · intro tid tcb hObj
    obtain ⟨ty, hStObj, hIS, hPM, _⟩ := hFwd tid.toObjId tcb hObj
    -- **WS-RR RR8.16 (`v0.35.190`)**: this conjunct reads only whether a message
    -- is PRESENT, which the agreement carries; its content may shrink.
    have hPrev := hInv.blockedThreadsPendingMessageConsistent tid ty hStObj
    -- WS-ZA ZA4.7: a ready thread is unconstrained, so it may drop its message.
    by_cases hR : ty.ipcState = .ready
    · rw [hIS, hR]; trivial
    have hSome : tcb.pendingMessage.isSome = ty.pendingMessage.isSome := hPM.isSome_eq hR
    have hNone : tcb.pendingMessage = none ↔ ty.pendingMessage = none := by
      constructor
      · intro h
        rw [h] at hSome
        cases hB : ty.pendingMessage with
        | none => rfl
        | some _ => rw [hB] at hSome; simp at hSome
      · intro h
        rw [h] at hSome
        cases hA : tcb.pendingMessage with
        | none => rfl
        | some _ => rw [hA] at hSome; simp at hSome
    rw [hIS]
    cases hS : ty.ipcState <;> rw [hS] at hPrev <;> simp only at hPrev ⊢ <;>
      first
        | trivial
        | exact hNone.mpr hPrev
        | exact hSome.trans hPrev
  -- 10. blockedThreadTimeoutConsistent: hyp `.tcb` via (b); `.schedContext` witness via (a).
  · intro tid tcb scId hObj hBudget
    obtain ⟨ty, hStObj, hIS, _, hTB⟩ := hFwd tid.toObjId tcb hObj
    obtain ⟨⟨sc, hSc⟩, hState⟩ := hInv.blockedThreadTimeoutConsistent tid ty scId
      hStObj (hTB ▸ hBudget)
    refine ⟨hSC scId.toObjId sc hSc, ?_⟩
    rw [hIS]; exact hState
  -- 11-14. The four `schedContextBinding`-reading conjuncts are supplied on the
  -- post-state: the read agreement deliberately says nothing about bindings,
  -- which is what lets a *donation* (the only kernel write to that field)
  -- instantiate this driver.
  · exact hAcyclic
  · exact hOwnerValid
  · exact hBudgetTransfer

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.0): the all-14 `ipcInvariantCore` driver behind every TCB
field-store whose changed field is read by *no* structural core conjunct. Given
the non-`.tcb` kind agreement (`hNT`), the forward/backward read-field agreement
(`hFwd`/`hBwd` over ipcState, pendingMessage, queueNext/Prev/PPrev,
schedContextBinding, timeoutBudget) and the slot-capability agreement, the store
preserves all 14 structural conjuncts; no conjunct reads the scheduler. Both the `replyObject` store and the
`pendingReceiveReply` store (the server-first stash the #7 fold writes inside
`endpointReceiveDual`) instantiate it via the field-specific agreement helpers,
so the 14-conjunct discharge is proven exactly once.

Since WS-RR RR2.5 this is the *binding-framing* specialisation of
`ipcInvariantCore_of_nonBindingAgreements`: the eleven binding-free conjuncts come
from that driver, and the three binding-reading ones are discharged here from the
`schedContextBinding` half of the agreement. -/
theorem storeObject_tcb_ipcInvariantCore_of_agreements
    (st st' : SystemState)
    (hInv : ipcInvariantCore st)
    (hNT : ∀ (s : SeLe4n.ObjId) (k : KernelObject), (∀ tt, k ≠ .tcb tt) →
      (st'.objects[s]? = some k ↔ st.objects[s]? = some k))
    (hFwd : ∀ (s : SeLe4n.ObjId) (tx : TCB), st'.objects[s]? = some (.tcb tx) →
      ∃ ty, st.objects[s]? = some (.tcb ty) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget)
    (hBwd : ∀ (s : SeLe4n.ObjId) (ty : TCB), st.objects[s]? = some (.tcb ty) →
      ∃ tx, st'.objects[s]? = some (.tcb tx) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget) :
    ipcInvariantCore st' := by
  have hFwd' : ∀ (s : SeLe4n.ObjId) (tx : TCB), st'.objects[s]? = some (.tcb tx) →
      ∃ ty, st.objects[s]? = some (.tcb ty) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.timeoutBudget = ty.timeoutBudget := by
    intro s tx h
    obtain ⟨ty, h1, e1, e2, _, e7⟩ := hFwd s tx h
    exact ⟨ty, h1, e1, e2, e7⟩
  refine ipcInvariantCore_of_nonBindingAgreements st st'
    (ipcInvariantCoreNonDonation_of_core hInv)
    (fun s k hk _ _ => hNT s k hk)
    (fun s sc h => ⟨sc, (hNT s (.schedContext sc)
      (fun tt => by exact KernelObject.noConfusion)).mpr h⟩)
    hFwd' ?_ ?_ ?_
  -- 11. donationChainAcyclic: two `.tcb` hyps + `schedContextBinding` → (b).
  · intro tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 hB2
    obtain ⟨ty1, hSt1, _, _, hSCB1, _⟩ := hFwd tid1.toObjId tcb1 h1
    obtain ⟨ty2, hSt2, _, _, hSCB2, _⟩ := hFwd tid2.toObjId tcb2 h2
    exact hInv.donationChainAcyclic tid1 tid2 ty1 ty2 scId1 scId2 hSt1 hSt2
      (hSCB1 ▸ hB1) (hSCB2 ▸ hB2)
  -- 12. donationOwnerValid: hyp `.tcb` via (b); `.schedContext` + owner `.tcb` witnesses
  -- pushed forward via (a) and (b).
  · intro tid tcb scId owner hObj hBind
    obtain ⟨ty, hStObj, hIS, _, hSCB, _⟩ := hFwd tid.toObjId tcb hObj
    obtain ⟨⟨sc, hSc, hBound⟩, ⟨ownerTcb, hOwner, hOwnerBind, hOwnerIpc⟩⟩ :=
      hInv.donationOwnerValid tid ty scId owner hStObj (hSCB ▸ hBind)
    obtain ⟨ownerTx, hOwnerSt, hOwnerIS, _, hOwnerSCB, _⟩ :=
      hBwd owner.toObjId ownerTcb hOwner
    refine ⟨⟨sc, (hNT scId.toObjId (.schedContext sc)
      (fun tt => by exact KernelObject.noConfusion)).mpr hSc, hBound⟩,
      ⟨ownerTx, hOwnerSt, ?_, ?_⟩⟩
    · rw [hOwnerSCB]; exact hOwnerBind
    · rw [hOwnerIS]; exact hOwnerIpc
  -- 14. donationBudgetTransfer: two `.tcb` hyps + `schedContextBinding` → (b).
  · intro tid1 tid2 tcb1 tcb2 scId hObj1 hObj2 hNe hSc1 hSc2
    obtain ⟨ty1, hSt1, _, _, hSCB1, _⟩ := hFwd tid1.toObjId tcb1 hObj1
    obtain ⟨ty2, hSt2, _, _, hSCB2, _⟩ := hFwd tid2.toObjId tcb2 hObj2
    exact hInv.donationBudgetTransfer tid1 tid2 ty1 ty2 scId hSt1 hSt2 hNe
      (hSCB1 ▸ hSc1) (hSCB2 ▸ hSc2)

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D: storing a `.tcb` that differs from the stored slot's previous TCB
only in `replyObject` preserves `ipcInvariantCore`. No structural conjunct reads
`replyObject`; every read field (ipcState, pendingMessage, queueNext/Prev/PPrev,
schedContextBinding, timeoutBudget) is unchanged. Thin instance of
`storeObject_tcb_ipcInvariantCore_of_agreements`. -/
theorem storeObject_tcb_replyObject_preserves_ipcInvariantCore
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hInv : ipcInvariantCore st) (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ipcInvariantCore st' :=
  storeObject_tcb_ipcInvariantCore_of_agreements st st' hInv
    (tcb_replyObject_store_nonTcb_agree st st' id tcb v hObjInv hPrev hStore)
    (tcb_replyObject_store_tcb_forward st st' id tcb v hObjInv hPrev hStore)
    (tcb_replyObject_store_tcb_backward st st' id tcb v hObjInv hPrev hStore)

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.0): non-`.tcb` kind agreement across a `pendingReceiveReply`
store — verbatim dual of `tcb_replyObject_store_nonTcb_agree`. -/
private theorem tcb_pendingReceiveReply_store_nonTcb_agree
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (k : KernelObject), (∀ tt, k ≠ .tcb tt) →
      (st'.objects[s]? = some k ↔ st.objects[s]? = some k) := by
  intro s k hk
  by_cases hs : s = id
  · subst hs
    rw [storeObject_objects_eq st st' s (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) hObjInv hStore,
        hPrev]
    constructor
    · intro h; cases h; exact absurd rfl (hk _)
    · intro h; cases h; exact absurd rfl (hk _)
  · rw [storeObject_objects_ne st st' id s (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) hs hObjInv hStore]

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.0): forward read-field agreement across a `pendingReceiveReply`
store — verbatim dual of `tcb_replyObject_store_tcb_forward`. -/
private theorem tcb_pendingReceiveReply_store_tcb_forward
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (tx : TCB), st'.objects[s]? = some (.tcb tx) →
      ∃ ty, st.objects[s]? = some (.tcb ty) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget := by
  intro s tx hObj
  by_cases hs : s = id
  · subst hs
    rw [storeObject_objects_eq st st' s (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) hObjInv hStore] at hObj
    cases hObj
    exact ⟨tcb, hPrev, rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩
  · rw [storeObject_objects_ne st st' id s (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) hs hObjInv hStore]
      at hObj
    exact ⟨tx, hObj, rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.0): backward read-field agreement across a `pendingReceiveReply`
store — verbatim dual of `tcb_replyObject_store_tcb_backward`. -/
private theorem tcb_pendingReceiveReply_store_tcb_backward
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ∀ (s : SeLe4n.ObjId) (ty : TCB), st.objects[s]? = some (.tcb ty) →
      ∃ tx, st'.objects[s]? = some (.tcb tx) ∧
        tx.ipcState = ty.ipcState ∧ pendingMessageReadAgrees ty.ipcState tx.pendingMessage ty.pendingMessage ∧
        tx.schedContextBinding = ty.schedContextBinding ∧
        tx.timeoutBudget = ty.timeoutBudget := by
  intro s ty hObj
  by_cases hs : s = id
  · subst hs
    rw [hPrev] at hObj
    cases hObj
    exact ⟨{ tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v },
      storeObject_objects_eq st st' s (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) hObjInv hStore,
      rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩
  · refine ⟨ty, ?_, rfl, pendingMessageReadAgrees_refl _, rfl, rfl⟩
    rw [storeObject_objects_ne st st' id s (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) hs hObjInv hStore]
    exact hObj

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.0): storing a `.tcb` that differs only in `pendingReceiveReply`
preserves `ipcInvariantCore` — the server-first stash field the #7 receive fold
writes. No structural conjunct reads it (only the full-invariant
`pendingReceiveReplyWellFormed` does, established separately), so this is the same
read-field-agreement instance as the `replyObject` store. -/
theorem storeObject_tcb_pendingReceiveReply_preserves_ipcInvariantCore
    (st st' : SystemState) (id : SeLe4n.ObjId) (tcb : TCB) (v : Option SeLe4n.ReplyId)
    (hInv : ipcInvariantCore st) (hObjInv : st.objects.invExt)
    (hPrev : st.objects[id]? = some (.tcb tcb))
    (hStore : storeObject id (.tcb { tcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode v }) st = .ok ((), st')) :
    ipcInvariantCore st' :=
  storeObject_tcb_ipcInvariantCore_of_agreements st st' hInv
    (tcb_pendingReceiveReply_store_nonTcb_agree st st' id tcb v hObjInv hPrev hStore)
    (tcb_pendingReceiveReply_store_tcb_forward st st' id tcb v hObjInv hPrev hStore)
    (tcb_pendingReceiveReply_store_tcb_backward st st' id tcb v hObjInv hPrev hStore)

-- ============================================================================
-- WS-SM SM6.D: the two reply-linkage operations preserve `ipcInvariantFull`.
--
-- `linkCallerReply` / `consumeCallerReply` (the Call/Reply-path linkage ops)
-- each compose exactly two object stores — a `.reply` store (the B1 mutator)
-- followed by a caller-TCB `replyObject` store — so their preservation chains
-- the two generic frame lemmas above: store A (`…reply…`) on the reply write,
-- store B (`…tcb_replyObject…`) on the TCB write, with `objects.invExt`
-- threaded between by `linkReply_preserves_objects_invExt` /
-- `consumeReply_preserves_objects_invExt`. The live `.call` / `.reply`
-- dispatch (Phase C-wire) composes these ops after `endpointCall` /
-- `endpointReply`, so this is the preservation it needs.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (PR #822 review): `linkCallerReply` frames every object slot other
than the linked reply (`rid`) and the linking caller (`caller`) — its two stores
(`linkReply` at `rid.toObjId`, the TCB write at `caller.toObjId`) leave all other
slots intact. The frame the `replyCallerLinkage` establishment reads for untouched
TCBs/Replies. -/
theorem linkCallerReply_objects_frame (st st' : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : linkCallerReply caller rid st = .ok ((), st'))
    (x : SeLe4n.ObjId) (hxR : x ≠ rid.toObjId) (hxC : x ≠ caller.toObjId) :
    st'.objects[x]? = st.objects[x]? := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hFrame1 : st1.objects[x]? = st.objects[x]? := by
      unfold linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hLink; simp at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · exact storeObject_objects_ne st st1 rid.toObjId x _ hxR hObjInv hLink
        · simp at hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · have hInv1 := linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
        rw [storeObject_objects_ne st1 st' caller.toObjId x _ hxC hInv1 hStep, hFrame1]
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.0): `linkCallerReply` preserves the 14 structural conjuncts
(`ipcInvariantCore`). The reply store changes only `reply.caller` (read by no
core conjunct) and the TCB store changes only `replyObject` (likewise) — so the
generic reply/TCB-field core-preservation lemmas chain directly, with no
caller-blocked precondition (unlike the full-invariant version, which must also
re-establish the 16th `replyCallerLinkage` conjunct). The `#7` receive fold uses
the structural projections of this on the dequeued-caller link. -/
theorem linkCallerReply_preserves_ipcInvariantCore
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hInv : ipcInvariantCore st) (hObjInv : st.objects.invExt)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    ipcInvariantCore st' := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hObjInv1 : st1.objects.invExt :=
      linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    have hCore1 : ipcInvariantCore st1 := by
      unfold linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hLink; simp at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · exact storeObject_reply_preserves_ipcInvariantCore st st1 rid.toObjId r
            { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) } hInv hObjInv
            ((getReply?_eq_some_iff st rid r).mp hGetR) hLink
        · simp at hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact storeObject_tcb_replyObject_preserves_ipcInvariantCore st1 st'
          caller.toObjId tcb (some rid) hCore1 hObjInv1
          ((getTcb?_eq_some_iff st1 caller tcb).mp hT) hStep
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D: `consumeCallerReply` frames every object slot other than the consumed
reply (`rid`) and the unblocked caller (`caller`) — symmetric to the link frame. -/
theorem consumeCallerReply_objects_frame (st st' : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st'))
    (x : SeLe4n.ObjId) (hxR : x ≠ rid.toObjId) (hxC : x ≠ caller.toObjId) :
    st'.objects[x]? = st.objects[x]? := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hFrame1 : st1.objects[x]? = st.objects[x]? := by
      unfold consumeReply at hCons
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hCons; cases hCons; rfl
      | some r =>
        rw [hGetR] at hCons
        exact storeObject_objects_ne st st1 rid.toObjId x _ hxR hObjInv hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact hFrame1
    | some tcb =>
      simp only [hT] at hStep
      have hInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
      rw [storeObject_objects_ne st1 st' caller.toObjId x _ hxC hInv1 hStep, hFrame1]

open SeLe4n.Model.SystemState in
/-- **The removal's write set is four keys**: the consumed Reply, the answered
caller's TCB, and the two frames the `reply_remove` splice repairs — the frame
above the consumed Reply and the frame below it (WS-HP HP6.4; it was three while
the removal severed and wrote only the frame above). -/
theorem removeCallerReplyFrame_objects_frame (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st'))
    (x : SeLe4n.ObjId) (hxR : x ≠ rid.toObjId) (hxC : x ≠ caller.toObjId)
    (hxA : ∀ above, replyFrameAbove? st rid = some above → x ≠ above.toObjId)
    (hxB : ∀ below, replyFrameBelow? st rid = some below → x ≠ below.toObjId) :
    st'.objects[x]? = st.objects[x]? := by
  rw [removeCallerReplyFrame_eq] at hStep
  rw [consumeCallerReply_objects_frame _ st' caller rid
      (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv) hStep x hxR hxC]
  exact cutReplyFrameOutOrSelf_objects_ne st rid hObjInv x hxA hxB hxR

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the removal's frame *up to the stack links the splice
rewrites*.  Outside the consumed Reply and the answered caller every slot reads
back to the pre-state, except at the frames either side of the cut — where each
Reply survives with only its stack links rewritten, which
`replyStackRewrite.caller_eq` keeps out of every projection the linkage conjuncts
read.  This is the form the reply
delivery's reciprocity payoff consumes: it cannot exclude the frame above,
because no reply-path hypothesis names it. -/
theorem removeCallerReplyFrame_objects_rewrite (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st'))
    (x : SeLe4n.ObjId) (hxR : x ≠ rid.toObjId) (hxC : x ≠ caller.toObjId) :
    st'.objects[x]? = st.objects[x]? ∨
      ∃ r r', st.objects[x]? = some (.reply r) ∧ st'.objects[x]? = some (.reply r') ∧
        replyStackRewrite r' r := by
  rw [removeCallerReplyFrame_eq] at hStep
  have hFrame := consumeCallerReply_objects_frame _ st' caller rid
    (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv) hStep x hxR hxC
  rcases cutReplyFrameOutOrSelf_objects_rewrite st rid hObjInv x with h | ⟨r, r', hr, hr', hRw⟩
  · exact Or.inl (hFrame.trans h)
  · exact Or.inr ⟨r, r', hr, hFrame.trans hr', hRw⟩

open SeLe4n.Model.SystemState in
/-- **WS-ZA ZA6.33: the removal breaks the chain at the cut**, as seL4-MCS's
`reply_remove` does (*"not the head, remove from middle - break the chain"*): the
frame above stops linking down (`a.unlinkedFrom rid`) and the frame below stops
linking up (`next := none`), so the frames below the cut leave the context's
stack and neither side names the removed frame.

Stated at `removeCallerReplyFrame` rather than at the store step, deliberately:
the consume that follows writes the *cut* frame again, and a claim about the
stores alone would say nothing about whether that write disturbs the two
neighbours.  It does not, and the argument needs no key-distinctness hypothesis:
a key at which the post-removal state holds a `.reply` is one at which the
consume's own TCB lookup fails, so the store it would perform there never happens.

This is the fact `replyStackOuterCaller?` reads after a middle removal
(`middleRemoval_atCallDepthThree_severs`). -/
theorem removeCallerReplyFrame_breaks_chain (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid above below : SeLe4n.ReplyId) (r a b : Reply)
    (hObjInv : st.objects.invExt)
    (hR : st.getReply? rid = some r) (hN : r.next = some (.frame above))
    (hA : st.getReply? above = some a) (hP : a.prev = some rid)
    (hBelow : cutFrameBelow? st rid r above = some (below, b))
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    st'.getReply? above = some (a.unlinkedFrom rid) ∧
      st'.getReply? below = some { b with nextFrameCode := 0, headOfCode := 0 } := by
  -- The splice ran: `rid` resolves, names a frame above, and that frame links back.
  have hStores : cutReplyFrameStores st rid above r a
      = .ok (cutReplyFrameOutOrSelf st rid) := by
    obtain ⟨s', hS⟩ := cutReplyFrameStores_isOk st rid above r a
    have hOut : cutReplyFrameOut st rid = .ok s' := by
      unfold cutReplyFrameOut
      rw [hR]
      simp only [hN, hA, hP, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact hS
    have hFold : cutReplyFrameOutOrSelf st rid = s' := by
      unfold cutReplyFrameOutOrSelf; rw [hOut]
    rw [hFold]; exact hS
  -- The post-splice values at the two neighbours.
  have hAboveVal := cutReplyFrameStores_getReply?_above hObjInv hR hN hA hP
    (cutFrameBelow?_above_ne_cut hR hA hP hBelow) hStores
  dsimp -failIfUnchanged only at hAboveVal
  have hBelowVal := cutReplyFrameStores_getReply?_below hObjInv hR hN hA hP hBelow hStores
  have hNeBR : below ≠ rid := cutFrameBelow?_ne_cut hR hN hBelow
  have hNeAR : above ≠ rid := cutFrameBelow?_above_ne_cut hR hA hP hBelow
  have hInvSp : (cutReplyFrameOutOrSelf st rid).objects.invExt :=
    cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv
  rw [removeCallerReplyFrame_eq] at hStep
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid (cutReplyFrameOutOrSelf st rid) with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    -- The consume's first leg writes the cut frame alone.
    have hFrame1 : ∀ x : SeLe4n.ObjId, x ≠ rid.toObjId →
        st1.objects[x]? = (cutReplyFrameOutOrSelf st rid).objects[x]? := by
      intro x hx
      unfold consumeReply at hCons
      cases hGetR : (cutReplyFrameOutOrSelf st rid).getReply? rid with
      | none => rw [hGetR] at hCons; cases hCons; rfl
      | some r0 =>
        rw [hGetR] at hCons
        exact storeObject_objects_ne _ st1 rid.toObjId x _ hx hInvSp hCons
    have hAbove1 : st1.objects[above.toObjId]? = some (.reply (a.unlinkedFrom rid)) := by
      rw [hFrame1 above.toObjId (fun hx => hNeAR (SeLe4n.ReplyId.toObjId_injective _ _ hx))]
      exact (getReply?_eq_some_iff _ _ _).mp hAboveVal
    have hBelow1 : st1.objects[below.toObjId]?
        = some (.reply { b with nextFrameCode := 0, headOfCode := 0 }) := by
      rw [hFrame1 below.toObjId (fun hx => hNeBR (SeLe4n.ReplyId.toObjId_injective _ _ hx))]
      exact (getReply?_eq_some_iff _ _ _).mp hBelowVal
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]
      exact ⟨(getReply?_eq_some_iff _ _ _).mpr hAbove1,
        (getReply?_eq_some_iff _ _ _).mpr hBelow1⟩
    | some tcb =>
      simp only [hT] at hStep
      have hT1 : st1.objects[caller.toObjId]? = some (.tcb tcb) :=
        (getTcb?_eq_some_iff _ _ _).mp hT
      have hInv1 := consumeReply_preserves_objects_invExt _ st1 rid hInvSp hCons
      -- A key holding a `.reply` is not the key the TCB store writes.
      have hNeAC : above.toObjId ≠ caller.toObjId := by
        intro hx; rw [hx, hT1] at hAbove1; cases hAbove1
      have hNeBC : below.toObjId ≠ caller.toObjId := by
        intro hx; rw [hx, hT1] at hBelow1; cases hBelow1
      refine ⟨(getReply?_eq_some_iff _ _ _).mpr ?_, (getReply?_eq_some_iff _ _ _).mpr ?_⟩
      · rw [storeObject_objects_ne st1 st' caller.toObjId above.toObjId _ hNeAC hInv1 hStep]
        exact hAbove1
      · rw [storeObject_objects_ne st1 st' caller.toObjId below.toObjId _ hNeBC hInv1 hStep]
        exact hBelow1

open SeLe4n.Model.SystemState in
/-- **WS-HP HP10.9: removing the BOTTOM frame of a stack clears the downward link
of the frame above it** — the sever-direction sibling of
`removeCallerReplyFrame_breaks_chain`, and the structural half of the
depth-two accounting payoff.

Nothing sits below a bottom frame, so `cutFrameBelow?` answers `none`, the
splice degenerates to the sever (`cutReplyFrameOut_eq_sever_of_no_frame_below`),
and the frame above is left with `prev = none` — it *becomes* the bottom of the
stack.  That is the same value `severAtCut` wrote, which is precisely why HP6's
policy flip cannot reach this shape, and why the depth-two residue needs the
reservation's recorded **origin** rather than a further change to the removal.

Stated at `removeCallerReplyFrame` rather than at the splice, for the reason its
sibling is: the consume that follows writes the *cut* frame again, and a claim
about the splice alone would say nothing about whether that write disturbs the
frame it has just written.  It does not, and the argument needs no
key-distinctness hypothesis — a key at which the post-splice state holds a
`.reply` is one at which the consume's own TCB lookup fails, so the store it
would perform there never happens.

`above ≠ rid` is **derived** from `hBottom` rather than assumed: a frame that was
its own frame above would carry `prev = some rid`, and a bottom frame carries no
`prev` at all.  `hAN` — the frame above does not also name the cut frame by its
`next` — is assumed: it holds of every state the chain invariant holds of, and a
frame above that heads a context (the consumer's case) satisfies it outright. -/
theorem removeCallerReplyFrame_clears_prev_of_bottom_frame (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid above : SeLe4n.ReplyId) (r a : Reply)
    (hObjInv : st.objects.invExt)
    (hR : st.getReply? rid = some r) (hN : r.next = some (.frame above))
    (hBottom : r.prev = none)
    (hA : st.getReply? above = some a) (hP : a.prev = some rid)
    (hAN : a.next ≠ some (.frame rid))
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    st'.getReply? above = some { a with prevCode := 0 } := by
  -- Nothing below a bottom frame.
  have hBelow : cutFrameBelow? st rid r above = none := by
    unfold cutFrameBelow?; rw [hBottom]
  -- The frame above is not the cut frame itself: it links down to it, and a
  -- bottom frame links down to nothing.
  have hNeAR : above ≠ rid := by
    intro hEq
    rw [hEq, hR] at hA
    have hra : r = a := by injection hA
    rw [← hra, hBottom] at hP
    exact absurd hP (by simp)
  -- The splice ran: `rid` resolves, names a frame above, and that frame links back.
  have hStores : cutReplyFrameStores st rid above r a
      = .ok (cutReplyFrameOutOrSelf st rid) := by
    obtain ⟨s', hS⟩ := cutReplyFrameStores_isOk st rid above r a
    have hOut : cutReplyFrameOut st rid = .ok s' := by
      unfold cutReplyFrameOut
      rw [hR]
      simp only [hN, hA, hP, bne_self_eq_false, Bool.false_eq_true, ite_false]
      exact hS
    have hFold : cutReplyFrameOutOrSelf st rid = s' := by
      unfold cutReplyFrameOutOrSelf; rw [hOut]
    rw [hFold]; exact hS
  -- The post-splice value at the frame above: its `prev` is the frame below,
  -- which there is none of.
  have hAboveVal := cutReplyFrameStores_getReply?_above hObjInv hR hN hA hP hNeAR hStores
  dsimp -failIfUnchanged only at hAboveVal
  rw [Reply.unlinkedFrom_of_next_ne hAN] at hAboveVal
  have hInvSp : (cutReplyFrameOutOrSelf st rid).objects.invExt :=
    cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv
  rw [removeCallerReplyFrame_eq] at hStep
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid (cutReplyFrameOutOrSelf st rid) with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    -- The consume's first leg writes the cut frame alone.
    have hFrame1 : ∀ x : SeLe4n.ObjId, x ≠ rid.toObjId →
        st1.objects[x]? = (cutReplyFrameOutOrSelf st rid).objects[x]? := by
      intro x hx
      unfold consumeReply at hCons
      cases hGetR : (cutReplyFrameOutOrSelf st rid).getReply? rid with
      | none => rw [hGetR] at hCons; cases hCons; rfl
      | some r0 =>
        rw [hGetR] at hCons
        exact storeObject_objects_ne _ st1 rid.toObjId x _ hx hInvSp hCons
    have hAbove1 : st1.objects[above.toObjId]? = some (.reply { a with prevCode := 0 }) := by
      rw [hFrame1 above.toObjId (fun hx => hNeAR (SeLe4n.ReplyId.toObjId_injective _ _ hx))]
      exact (getReply?_eq_some_iff _ _ _).mp hAboveVal
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]
      exact (getReply?_eq_some_iff _ _ _).mpr hAbove1
    | some tcb =>
      simp only [hT] at hStep
      have hT1 : st1.objects[caller.toObjId]? = some (.tcb tcb) :=
        (getTcb?_eq_some_iff _ _ _).mp hT
      have hInv1 := consumeReply_preserves_objects_invExt _ st1 rid hInvSp hCons
      -- A key holding a `.reply` is not the key the TCB store writes.
      have hNeAC : above.toObjId ≠ caller.toObjId := by
        intro hx; rw [hx, hT1] at hAbove1; cases hAbove1
      refine (getReply?_eq_some_iff _ _ _).mpr ?_
      rw [storeObject_objects_ne st1 st' caller.toObjId above.toObjId _ hNeAC hInv1 hStep]
      exact hAbove1

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.11: the consume writes no scheduling context.**

Extracted from `removeCallerReplyFrame_getSchedContext?_eq`, which had this
argument inlined as a local `have`: the cancellation teardown needs the same fact
about the same step, and a second copy of a two-store case analysis is the
duplication this project spends its length retiring.

Each of the two stores writes a kind that is not `.schedContext`, and at a key
where the context's id *is* the reply's or the caller's both readings are `none` —
which is why it takes no distinctness hypothesis: `ReplyId.toObjId`,
`ThreadId.toObjId` and `SchedContextId.toObjId` are three wrappers over one
`ObjId`, so only the store's contents rule a collision out. -/
theorem consumeCallerReply_getSchedContext?_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st'))
    (scId : SeLe4n.SchedContextId) :
    st'.getSchedContext? scId = st.getSchedContext? scId := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hMid : st1.getSchedContext? scId = st.getSchedContext? scId := by
      unfold consumeReply at hCons
      cases hG : st.getReply? rid with
      | none => rw [hG] at hCons; cases hCons; rfl
      | some r0 =>
        rw [hG] at hCons
        by_cases hk : scId.toObjId = rid.toObjId
        · have hPre : st.objects[scId.toObjId]? = some (.reply r0) := by
            rw [hk]; exact (getReply?_eq_some_iff _ _ _).mp hG
          have hPost : st1.objects[scId.toObjId]? = some (.reply r0.consumed) := by
            rw [hk]; exact storeObject_objects_eq' st _ _ _ hObjInv hCons
          unfold SystemState.getSchedContext?; rw [hPre, hPost]
        · unfold SystemState.getSchedContext?
          rw [storeObject_objects_ne st st1 rid.toObjId scId.toObjId _ hk hObjInv hCons]
    have hInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact hMid
    | some tcb =>
      simp only [hT] at hStep
      rw [← hMid]
      by_cases hk : scId.toObjId = caller.toObjId
      · have hPre : st1.objects[scId.toObjId]? = some (.tcb tcb) := by
          rw [hk]; exact (getTcb?_eq_some_iff _ _ _).mp hT
        have hPost : st'.objects[scId.toObjId]?
            = some (.tcb { tcb with replyObjectCode := 0 }) := by
          rw [hk]; exact storeObject_objects_eq' st1 _ _ _ hInv1 hStep
        unfold SystemState.getSchedContext?; rw [hPre, hPost]
      · unfold SystemState.getSchedContext?
        rw [storeObject_objects_ne st1 st' caller.toObjId scId.toObjId _ hk hInv1 hStep]

/-- **WS-RR RR8.11: the splice writes no scheduling context.**  Extracted beside
`consumeCallerReply_getSchedContext?_eq` for the same reason: the splice's own
rewrite lemma answers at every key with no distinctness condition — either the
objects agree, or both sides hold a Reply — and the cancellation teardown asks the
same question of the same step. -/
theorem cutReplyFrameOutOrSelf_getSchedContext?_eq (st : SystemState)
    (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (scId : SeLe4n.SchedContextId) :
    (cutReplyFrameOutOrSelf st rid).getSchedContext? scId = st.getSchedContext? scId := by
  rcases cutReplyFrameOutOrSelf_objects_rewrite st rid hObjInv scId.toObjId with
    h | ⟨_, _, hPre, hPost, _⟩
  · unfold SystemState.getSchedContext?; rw [h]
  · unfold SystemState.getSchedContext?; rw [hPre, hPost]

/-- **WS-HP HP6.9: the removal moves no scheduling context.**

Every key the removal writes holds an object of the kind it wrote there — the
splice writes three `.reply`s over three `.reply`s, the consume a `.reply` over a
`.reply` and a `.tcb` over a `.tcb` — so at a key holding a `.schedContext` the
removal is the identity, and at a key it *does* write both readings are `none`.

Stated with **no** distinctness hypothesis, which is the point: `ReplyId.toObjId`,
`ThreadId.toObjId` and `SchedContextId.toObjId` are three wrappers over one
`ObjId`, so a numerical collision is representable and only the store's *contents*
rule it out.  A caller forced to supply the distinctness would have to reconstruct
that argument at every site; this is the argument, once.

It is what lets `middleRemoval_atCallDepthThree_severs` resolve the head on
the post-removal state from the *pre-state* `SchedContext`: `donationHeadOf?` takes
the context record as an argument and reads only the Reply out of the state, so the
pop after a middle removal is resolved against the same context the stack was built
under. -/
theorem removeCallerReplyFrame_getSchedContext?_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st'))
    (scId : SeLe4n.SchedContextId) :
    st'.getSchedContext? scId = st.getSchedContext? scId := by
  -- WS-RR RR8.11: the two legs are the two extracted lemmas above, which the
  -- cancellation teardown reads as well; this composes them.
  rw [removeCallerReplyFrame_eq] at hStep
  rw [consumeCallerReply_getSchedContext?_eq _ st' caller rid
      (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv) hStep scId,
    cutReplyFrameOutOrSelf_getSchedContext?_eq st rid hObjInv scId]

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (PR #822 review): the success preconditions of `linkCallerReply`:
the reply was **free** (`st.getReply? rid = some r0`, `r0.caller = none`) and the
caller held **no** reply object (`tcbC.replyObject = none`). Both are the
single-use barriers `linkReply` / the caller-side guard enforce; the
`replyCallerLinkage` establishment reads them to rule out a pre-existing link to
`rid` or from `caller`. -/
theorem linkCallerReply_pre (st st' : SystemState) (caller : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    (∃ r0, st.getReply? rid = some r0 ∧ r0.caller = none) ∧
    (∃ tcbC, st.getTcb? caller = some tcbC ∧ tcbC.replyObject = none) := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    -- (1) reply free, extracted from `linkReply`'s success branch.
    -- **WS-OD OD5.1**: the guard is a conjunction now, and both halves are
    -- consequences of the link succeeding.
    obtain ⟨r0, hGetR, hIsFree⟩ :
        ∃ r0, st.getReply? rid = some r0 ∧ (r0.isFree && !rid.isReserved) = true := by
      unfold linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hLink; simp at hLink
      | some r0 =>
        simp only [hGetR] at hLink
        split at hLink
        · rename_i hF
          exact ⟨r0, rfl, hF⟩
        · simp at hLink
    have hFree : r0.caller = none :=
      ((SeLe4n.Kernel.Reply.isFree_iff r0).mp ((Bool.and_eq_true _ _).mp hIsFree).1).1
    -- `linkReply` post: `rid` now holds `r0` with `caller := some caller`.
    have hR1 : st1.getReply? rid = some { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) } :=
      linkReply_getReply?_caller_some st rid caller r0 hObjInv hGetR st1 hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · rename_i hRepNone
        -- the caller slot (a TCB) is distinct from the reply slot, so it framed
        -- past the `linkReply` store unchanged: `st.getTcb? caller = some tcb`.
        have hNe : caller.toObjId ≠ rid.toObjId :=
          getTcb?_getReply?_slot_ne st1 caller rid tcb _ hT hR1
        have hFrame : st1.objects[caller.toObjId]? = st.objects[caller.toObjId]? := by
          unfold linkReply at hLink
          simp only [hGetR] at hLink
          rw [ite_eq_left hIsFree] at hLink
          exact storeObject_objects_ne st st1 rid.toObjId caller.toObjId _ hNe hObjInv hLink
        have hT0 : st.getTcb? caller = some tcb := by
          rw [getTcb?_eq_some_iff] at hT ⊢; rw [← hFrame]; exact hT
        exact ⟨⟨r0, hGetR, hFree⟩, ⟨tcb, hT0, by simpa using hRepNone⟩⟩
      · simp at hStep

-- ============================================================================
-- IPC de-threading D2 — `blockedOnReplyHasReplyObject` frame family
--
-- The third clause of `replyCallerLinkage` reads only each TCB's `(ipcState,
-- replyObject)` pair. The keystone below frames it through a single `storeObject`;
-- every IPC step (queue-link writes, ready stores, the endpoint store) is a
-- `storeObject` and reuses it, so the folded transitions can *establish* the third
-- clause concretely instead of threading it.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2 (keystone): a single `storeObject` preserves
`blockedOnReplyHasReplyObject` provided the stored object does not introduce a
`.blockedOnReply` TCB lacking a `replyObject` (`hNew`). Every TCB other than the
stored slot is framed (`storeObject_objects_ne`); the stored slot is discharged by
`hNew`. All the per-step frames (`storeTcbQueueLinks`, ready stores, the endpoint
store) instantiate this with an `hNew` discharged from the input invariant. -/
theorem storeObject_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (oid : SeLe4n.ObjId) (o : KernelObject)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hNew : ∀ (t : TCB) (ep : SeLe4n.ObjId),
        o = .tcb t → t.ipcState = .blockedOnReply ep → ∃ rid, t.replyObject = some rid)
    (hStep : storeObject oid o st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  intro tid tcb ep hTcb hBlk
  by_cases h : tid.toObjId = oid
  · have hLook : st'.objects[oid]? = some o := by
      exact storeObject_inserted_object_lookup st oid o hObjInv st' hStep
    rw [h, hLook] at hTcb
    exact hNew tcb ep (Option.some.inj hTcb) hBlk
  · rw [storeObject_objects_ne st st' oid tid.toObjId o h hObjInv hStep] at hTcb
    exact hInv tid tcb ep hTcb hBlk

/-- IPC de-threading D2: any object-store-preserving step frames the third clause. -/
theorem blockedOnReplyHasReplyObject_of_objects_eq {st st' : SystemState}
    (hObjs : st'.objects = st.objects) (h : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject st' := by
  intro tid tcb ep hTcb hBlk
  rw [hObjs] at hTcb
  exact h tid tcb ep hTcb hBlk

/-- WS-ZA ZA4.5: a step writing only run-queue links frames the third clause. -/
theorem blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (hA : st'.objectsAgreeOffRunLinks st) (h : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject st' := by
  intro tid tcb ep hTcb hBlk
  run_links_back hA at tcb hTcb
  exact h tid tcb ep hTcb hBlk

theorem blockedOnReplyHasReplyObject_of_ntfnLinksRewritten {st st' : SystemState}
    (hA : ntfnLinksRewritten st st') (h : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject st' := by
  intro tid tcb ep hTcb hBlk
  ntfn_links_back hA at tcb hTcb
  exact h tid tcb ep hTcb hBlk

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: a `storeTcbIpcStateAndMessage` whose new `ipcState` is **not**
`.blockedOnReply` preserves the third clause — the stored TCB leaves the
`.blockedOnReply` domain (so `hNew` is vacuous) and every other TCB is framed. Covers
the receiver-`.ready` store of the Call/Receive rendezvous. -/
theorem storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hNotBlocked : ∀ (ep : SeLe4n.ObjId), ipc ≠ .blockedOnReply ep)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    blockedOnReplyHasReplyObject st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      refine storeObject_preserves_blockedOnReplyHasReplyObject st st'' tid.toObjId _ hObjInv hInv
        (fun t ep ho hb => ?_) hSO
      simp only [KernelObject.tcb.injEq] at ho
      subst ho
      exact absurd hb (by simpa using hNotBlocked ep)

/-- `storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_nonBlocked_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    blockedOnReplyHasReplyObject st' := by
  unfold storeTcbSignalWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      refine storeObject_preserves_blockedOnReplyHasReplyObject st st'' tid.toObjId _ hObjInv hInv
        (fun t ep ho hb => ?_) hSO
      simp only [KernelObject.tcb.injEq] at ho
      subst ho
      simp [TCB.signalWoken] at hb

open SeLe4n.Model.SystemState in
/-- Finding F-1: `storeTcbReceiveComplete` preserves the third clause — the stored
TCB is `.ready`, never `.blockedOnReply`, so the keystone discharge is automatic (no
`hNotBlocked` hypothesis needed). Mirror of
`storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject`. -/
theorem storeTcbReceiveComplete_nonBlocked_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    blockedOnReplyHasReplyObject st' := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      refine storeObject_preserves_blockedOnReplyHasReplyObject st st'' tid.toObjId _ hObjInv hInv
        (fun t ep ho hb => ?_) hSO
      simp only [KernelObject.tcb.injEq] at ho
      subst ho
      simp at hb

/-- `storeTcbReceiveComplete_nonBlocked_preserves_blockedOnReplyHasReplyObject` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_nonBlocked_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    blockedOnReplyHasReplyObject st' := by
  unfold storeTcbSignalBoundWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalBoundWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      refine storeObject_preserves_blockedOnReplyHasReplyObject st st'' tid.toObjId _ hObjInv hInv
        (fun t ep ho hb => ?_) hSO
      simp only [KernelObject.tcb.injEq] at ho
      subst ho
      simp [TCB.signalBoundWoken] at hb

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: the `storeTcbIpcState` analogue of the non-blocked frame — a
single `{tcb with ipcState := ipc}` store whose new `ipcState` is not `.blockedOnReply`.
Covers the receiver's `.blockedOnReceive` store on `endpointReceiveDual`'s block path. -/
theorem storeTcbIpcState_nonBlocked_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hNotBlocked : ∀ (ep : SeLe4n.ObjId), ipc ≠ .blockedOnReply ep)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    blockedOnReplyHasReplyObject st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      refine storeObject_preserves_blockedOnReplyHasReplyObject st st'' tid.toObjId _ hObjInv hInv
        (fun t ep ho hb => ?_) hSO
      simp only [KernelObject.tcb.injEq] at ho
      subst ho
      exact absurd hb (by simpa using hNotBlocked ep)

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: storing an **endpoint** object frames the third clause — no TCB
is written, so the keystone `hNew` is vacuous (`.endpoint ≠ .tcb`). Covers the endpoint
store inside `endpointQueuePopHead` / `endpointQueueEnqueue`. -/
theorem storeObject_endpoint_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : storeObject oid (.endpoint ep) st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' :=
  storeObject_preserves_blockedOnReplyHasReplyObject st st' oid (.endpoint ep) hObjInv hInv
    (fun _ _ ho _ => by cases ho) hStep

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `pair`-shaped endpoint-store frame, mirroring
`storeObject_preserves_objects_invExt'` so it threads the success branch of
`endpointQueuePopHead` (which keeps the `pair : Unit × SystemState` intact). -/
theorem storeObject_endpoint_preserves_blockedOnReplyHasReplyObject'
    (st : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint) (pair : Unit × SystemState)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStore : storeObject oid (.endpoint ep) st = .ok pair) :
    blockedOnReplyHasReplyObject pair.2 := by
  obtain ⟨⟨⟩, st'⟩ := pair
  exact storeObject_endpoint_preserves_blockedOnReplyHasReplyObject st st' oid ep hObjInv hInv hStore

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointQueuePopHead` frames the third clause. The dequeue is
one endpoint store (no TCB written — `.endpoint` helper) followed by one or two
`storeTcbQueueLinks` (queue-link frame: `ipcState`/`replyObject` untouched). Navigation
mirrors `endpointQueuePopHead_preserves_objects_invExt` line-for-line, threading the
predicate alongside `invExt`. -/
theorem endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (rTid : SeLe4n.ThreadId) (rTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (rTid, rTcb, st')) :
    blockedOnReplyHasReplyObject st' :=
  (endpointQueuePopHead_ringWrite hStep).blockedOnReplyHasReplyObject hObjInv hInv

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointQueueEnqueue` frames the third clause — one endpoint
store (no TCB written) plus one or two `storeTcbQueueLinks` (queue-link frame).
Navigation mirrors `endpointQueueEnqueue_preserves_objects_invExt`. -/
theorem endpointQueueEnqueue_preserves_blockedOnReplyHasReplyObject
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    blockedOnReplyHasReplyObject st' :=
  (endpointQueueEnqueue_ringWrite hStep).blockedOnReplyHasReplyObject hObjInv hInv

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: a `storeTcbIpcStateAndMessage` on `self` frames the third clause
for **every TCB other than `self`** — only `self`'s slot is written, so any `tid ≠ self`
is preserved. Used for the caller's `.blockedOnReply` store inside `endpointCall`, where
the full clause is momentarily false at `self` (no reply linked yet) but holds elsewhere. -/
theorem storeTcbIpcStateAndMessage_off_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (self : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : storeTcbIpcStateAndMessage st self ipc msg = .ok st') :
    ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (ep : SeLe4n.ObjId),
      tid ≠ self →
      st'.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState = .blockedOnReply ep →
      ∃ ridv, tcb.replyObject = some ridv := by
  intro tid tcb ep hNe hTcb hBlk
  have hFrame : st'.objects[tid.toObjId]? = st.objects[tid.toObjId]? :=
    storeTcbIpcStateAndMessage_preserves_objects_ne st st' self ipc msg tid.toObjId
      (fun h => hNe (ThreadId.toObjId_injective tid self h)) hObjInv hStep
  rw [hFrame] at hTcb
  exact hInv tid tcb ep hTcb hBlk

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `linkCallerReply` **establishes** the third clause from the
weaker `hThirdExc` (every TCB *other than* `caller` already carries a reply). The link
sets `caller.replyObject := some rid`, so the caller's own obligation is discharged; every
other TCB is framed past `linkCallerReply`'s two writes (`caller`, `rid`). This is the
third-clause-only companion of `linkCallerReply_establishes_replyCallerLinkage` (no
reciprocal hypothesis needed), the seam the `endpointCall` fold composes. -/
theorem linkCallerReply_establishes_blockedOnReplyHasReplyObject (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hThirdExc : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
        (ep : SeLe4n.ObjId),
        tid ≠ caller →
        st.objects[tid.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .blockedOnReply ep →
        ∃ ridv, tcb.replyObject = some ridv)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  obtain ⟨tcbC', hGetC', hRepC'⟩ :=
    linkCallerReply_replyObject_some st caller rid hObjInv st' hStep
  have hCallerObj' : st'.objects[caller.toObjId]? = some (.tcb tcbC') :=
    (getTcb?_eq_some_iff st' caller tcbC').mp hGetC'
  obtain ⟨⟨r0, hGetR, hFree⟩, _⟩ :=
    linkCallerReply_pre st st' caller rid hObjInv hStep
  have hR1' : st'.getReply? rid = some { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) } :=
    linkCallerReply_getReply?_caller_some st caller rid r0 hObjInv hGetR st' hStep
  have hReplyObj' : st'.objects[rid.toObjId]? = some (.reply { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) :=
    (getReply?_eq_some_iff st' rid _).mp hR1'
  have hFrame : ∀ x, x ≠ rid.toObjId → x ≠ caller.toObjId →
      st'.objects[x]? = st.objects[x]? :=
    fun x hxR hxC => linkCallerReply_objects_frame st st' caller rid hObjInv hStep x hxR hxC
  intro tid tcb ep hTcb hBlk
  by_cases hTC : tid = caller
  · subst hTC
    have htcb : tcbC' = tcb := by
      have := hCallerObj'.symm.trans hTcb; simpa using this
    subst htcb
    exact ⟨rid, hRepC'⟩
  · have htid_ne_caller : tid.toObjId ≠ caller.toObjId :=
      fun h => hTC (ThreadId.toObjId_injective tid caller h)
    have htid_ne_rid : tid.toObjId ≠ rid.toObjId := by
      intro h; rw [h, hReplyObj'] at hTcb; cases hTcb
    rw [hFrame tid.toObjId htid_ne_rid htid_ne_caller] at hTcb
    exact hThirdExc tid tcb ep hTC hTcb hBlk

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `linkServerStashedReply` **establishes** the third clause from
`hThirdExc`. It is `linkCallerReply caller rid` (which discharges the caller's obligation
— `linkCallerReply_establishes_blockedOnReplyHasReplyObject`) followed by the server's
stash-clear store, which writes only `server.pendingReceiveReply` (leaving every TCB's
`ipcState`/`replyObject` intact), so the keystone frames it: any `.blockedOnReply` server
in the post-link state already carries a reply by the clause `linkCallerReply` just
established. The composition seam for `endpointCall`'s server-waiting rendezvous. -/
theorem linkServerStashedReply_establishes_blockedOnReplyHasReplyObject
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hThirdExc : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
        (ep : SeLe4n.ObjId),
        tid ≠ caller →
        st.objects[tid.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .blockedOnReply ep →
        ∃ ridv, tcb.replyObject = some ridv)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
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
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      have hThird1 : blockedOnReplyHasReplyObject st1 :=
        linkCallerReply_establishes_blockedOnReplyHasReplyObject st st1 caller rid hObjInv hThirdExc hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hThird1
      | some sTcb =>
        simp only [hT] at hStep
        have hServerObj : st1.objects[server.toObjId]? = some (.tcb sTcb) :=
          (getTcb?_eq_some_iff st1 server sTcb).mp hT
        refine storeObject_preserves_blockedOnReplyHasReplyObject st1 st' server.toObjId _
          hObjInv1 hThird1 (fun t ep ho hb => ?_) hStep
        simp only [KernelObject.tcb.injEq] at ho
        subst ho
        exact hThird1 server sTcb ep hServerObj (by simpa using hb)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointCall` **establishes** the third clause of
`replyCallerLinkage` (`blockedOnReply ⇒ replyObject`) — concretely, no threaded
post-state hypothesis. Rendezvous branch: pop (frame) → receiver `.ready` store
(non-blocked frame) → `ensureRunnable` (objects frame) → caller `.blockedOnReply` store
(breaks the clause *only* for `caller`, leaving `hThirdExc`) → `linkServerStashedReply`
(re-establishes it for `caller`, the link is *atomic* with the block) → `removeRunnable`
(objects frame). Blocking branch: the caller becomes `.blockedOnCall` (never
`.blockedOnReply`), so the clause is framed throughout. Closes the #7.4 origin gap at the
transition boundary: `endpointCall` cannot strand a `.blockedOnReply` caller without a
backing reply. -/
theorem endpointCall_establishes_blockedOnReplyHasReplyObject
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : blockedOnReplyHasReplyObject st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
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
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hP1 := endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              have hP2 := storeTcbReceiveComplete_nonBlocked_preserves_blockedOnReplyHasReplyObject
                pair.2.2 st2 pair.1 (some (sendPayloadMessage st caller payload)) hObjInv1 hP1 hMsg
              exact blockedOnReplyHasReplyObject_of_readViewAgreement
                (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                  (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _
                    (storeTcbReceiveComplete_preserves_objects_invExt _ _ _ _ (by assumption) hMsg))))
                (blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks
                  ((removeRunnable_objectsAgreeOffRunLinks _ caller).trans
                    (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1)) hP2)
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hP1 : blockedOnReplyHasReplyObject pair.2.2 :=
            endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg
            have hP2 : blockedOnReplyHasReplyObject st2 :=
              storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
                pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObjInv1 hP1 (by simp) hMsg
            have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
            have hP3 : blockedOnReplyHasReplyObject (ensureRunnable st2 pair.1) :=
              blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1) hP2
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt (ensureRunnable st2 pair.1) st4 caller (.blockedOnReply endpointId) none hObjInvEns hIpc
              have hThirdExc4 := storeTcbIpcStateAndMessage_off_preserves_blockedOnReplyHasReplyObject
                (ensureRunnable st2 pair.1) st4 caller (.blockedOnReply endpointId) none hObjInvEns hP3 hIpc
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hP5 : blockedOnReplyHasReplyObject st5 :=
                  linkServerStashedReply_establishes_blockedOnReplyHasReplyObject st4 st5 caller pair.1 hObjInv4 hThirdExc4 hLink
                refine ?_
                exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st5 caller) hP5
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
          have hP1 : blockedOnReplyHasReplyObject st1 :=
            endpointQueueEnqueue_preserves_blockedOnReplyHasReplyObject endpointId false caller st st1 hObjInv hInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hP2 : blockedOnReplyHasReplyObject st2 :=
              storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
                st1 st2 caller (.blockedOnCall endpointId) none hObjInv1 hP1 (by simp) hMsg
            exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 caller) hP2

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointReceiveDual` **establishes** the third clause of
`replyCallerLinkage`. Call path (a `.blockedOnCall` sender dequeued): pop (frame) → sender
`.blockedOnReply` store (breaks the clause only for the sender) → `linkCallerReply`
(re-establishes it for the sender, *atomically*) → receiver `.ready` store (frame). Send
path: sender/receiver both go `.ready` — framed throughout. Block path (no sender):
cleanup (frame) → enqueue (frame) → receiver `.blockedOnReceive` store (frame) → stash
store (keystone; the receiver is not `.blockedOnReply`) → `removeRunnable` (frame). No
branch strands a `.blockedOnReply` thread without a reply. -/
theorem endpointReceiveDual_establishes_blockedOnReplyHasReplyObject
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : blockedOnReplyHasReplyObject st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    blockedOnReplyHasReplyObject st' := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.sendHead with
      | some _ =>
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hHead, hPop] at hStep
        | ok pair =>
          simp only [hHead, hPop] at hStep
          have hObjInvPop : pair.2.2.objects.invExt :=
            endpointQueuePopHead_preserves_objects_invExt endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop
          have hP1 : blockedOnReplyHasReplyObject pair.2.2 :=
            endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hInv hPop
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
                have hObjInvMsg : st2.objects.invExt :=
                  storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
                have hP2 : blockedOnReplyHasReplyObject st2 :=
                  storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
                    pair.2.2 st2 pair.1 .ready none hObjInvPop hP1 (by simp) hMsg
                have hObjInvEns : (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)).objects.invExt := SystemState.updateTcb_preserves_objects_invExt st2 pair.1 ((TCB.inactiveAfterCall true))
                      (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)
                have hP3 : blockedOnReplyHasReplyObject (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) :=
                  blockedOnReplyHasReplyObject_of_readViewAgreement (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)) hP2
                revert hStep
                cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready _ with
                | ok st4 =>
                  exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                    storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
                      (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) st4 receiver .ready _ hObjInvEns hP3 (by simp) hPend
                | error _ => simp
            rw [ite_eq_left hLk] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 (.blockedOnReply endpointId) none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hThirdExc : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (ep' : SeLe4n.ObjId),
                  tid ≠ pair.1 → st2.objects[tid.toObjId]? = some (.tcb tcb) →
                  tcb.ipcState = .blockedOnReply ep' → ∃ ridv, tcb.replyObject = some ridv :=
                storeTcbIpcStateAndMessage_off_preserves_blockedOnReplyHasReplyObject
                  pair.2.2 st2 pair.1 (.blockedOnReply endpointId) none hObjInvPop hP1 hMsg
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
                  have hPLink : blockedOnReplyHasReplyObject stLinked :=
                    linkCallerReply_establishes_blockedOnReplyHasReplyObject st2 stLinked pair.1 rid hObjInvMsg hThirdExc hLink
                  revert hStep
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready _ with
                  | ok st4 =>
                    exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                      storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
                        stLinked st4 receiver .ready _ hObjInvLink hPLink (by simp) hPend
                  | error _ => simp
          | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnReply _ =>
            simp only [hSenderIpc] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hP2 : blockedOnReplyHasReplyObject st2 :=
                storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
                  pair.2.2 st2 pair.1 .ready none hObjInvPop hP1 (by simp) hMsg
              have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
              have hP3 : blockedOnReplyHasReplyObject (ensureRunnable st2 pair.1) :=
                blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1) hP2
              revert hStep
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready _ with
              | ok st4 =>
                exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                  storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
                    (ensureRunnable st2 pair.1) st4 receiver .ready _ hObjInvEns hP3 (by simp) hPend
              | error _ => simp
      | none =>
        cases hChecked : cleanupPreReceiveDonationChecked st receiver with
        | error _ => simp [hHead, hChecked] at hStep
        | ok stClean =>
          have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
            (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
          simp only [hHead, hChecked] at hStep
          rw [hBridge] at hStep
          have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hPClean : blockedOnReplyHasReplyObject (cleanupPreReceiveDonation st receiver) :=
            cleanupPreReceiveDonation_preserves_blockedOnReplyHasReplyObject st receiver hObjInv hInv
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hObjInvEnq : st1.objects.invExt :=
              endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
            have hP1 : blockedOnReplyHasReplyObject st1 :=
              endpointQueueEnqueue_preserves_blockedOnReplyHasReplyObject endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hPClean hEnq
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hObjInv2 : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnq hIpc
              have hP2 : blockedOnReplyHasReplyObject st2 :=
                storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject st1 st2 receiver _ none hObjInvEnq hP1 (by simp) hIpc
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 receiver) hP2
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
                cases hStash : storeObject receiver.toObjId (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId }) (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => simp [hStash] at hStep
                | ok pStash =>
                  obtain ⟨_, stStashed⟩ := pStash
                  simp only [hStash, Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  have hRecvObj : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
                    (getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
                  have hRecvObjR := (SystemState.recordReplyStasher_getElem?_tcb_iff st2
                    (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2).mpr hRecvObj
                  have hPStash : blockedOnReplyHasReplyObject stStashed := by
                    refine storeObject_preserves_blockedOnReplyHasReplyObject _ stStashed receiver.toObjId _
                      hObjInv2r (recordReplyStasher_preserves_blockedOnReplyHasReplyObject hObjInv2 hP2) (fun t ep' ho hb => ?_) hStash
                    simp only [KernelObject.tcb.injEq] at ho
                    subst ho
                    exact hP2 receiver rTcb ep' hRecvObj (by simpa using hb)
                  exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks stStashed receiver) hPStash

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: `linkCallerReply` **establishes** `replyCallerLinkageReciprocal`.

The reciprocal half of `linkCallerReply_establishes_replyCallerLinkage`, split out
because that is the half the endpoint transitions need: the third clause carries
its own `hThirdExc` obligation, and a transition that only has to re-establish
reciprocity should not have to discharge it. The full theorem below is this plus
the third clause, so there is one proof of each direction, not two. -/
theorem linkCallerReply_establishes_replyCallerLinkageReciprocal (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hc : caller ≠ ⟨0⟩)
    (hRecip : replyCallerLinkageReciprocal st) (hObjInv : st.objects.invExt)
    (hCallerBlk : ∀ tc, st.getTcb? caller = some tc →
      ∃ (ep : SeLe4n.ObjId), tc.ipcState = .blockedOnReply ep)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
  obtain ⟨⟨r0, hGetR, hFree⟩, tcbC, hGetC, hCFree⟩ :=
    linkCallerReply_pre st st' caller rid hObjInv hStep
  obtain ⟨tcbC', hGetC', hRepC'⟩ :=
    linkCallerReply_replyObject_some st caller rid hObjInv st' hStep
  have hR1' : st'.getReply? rid = some { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) } :=
    linkCallerReply_getReply?_caller_some st caller rid r0 hObjInv hGetR st' hStep
  have hCallerObj' : st'.objects[caller.toObjId]? = some (.tcb tcbC') :=
    (getTcb?_eq_some_iff st' caller tcbC').mp hGetC'
  have hReplyObj' : st'.objects[rid.toObjId]? = some (.reply { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) :=
    (getReply?_eq_some_iff st' rid _).mp hR1'
  have hCallerObj : st.objects[caller.toObjId]? = some (.tcb tcbC) :=
    (getTcb?_eq_some_iff st caller tcbC).mp hGetC
  have hReplyObj : st.objects[rid.toObjId]? = some (.reply r0) :=
    (getReply?_eq_some_iff st rid r0).mp hGetR
  have hFrame : ∀ x, x ≠ rid.toObjId → x ≠ caller.toObjId →
      st'.objects[x]? = st.objects[x]? :=
    fun x hxR hxC => linkCallerReply_objects_frame st st' caller rid hObjInv hStep x hxR hxC
  refine ⟨?fwd, ?bwd⟩
  · -- forward: a TCB pointing at a reply finds it reciprocating.
    intro tid tcb ridv hTcb hRep
    by_cases hTC : tid = caller
    · subst hTC
      have htcb : tcbC' = tcb := by
        have := hCallerObj'.symm.trans hTcb; simpa using this
      subst htcb
      rw [hRepC'] at hRep
      have : ridv = rid := by simpa using hRep.symm
      subst this
      exact ⟨_, hReplyObj', by simp [hc]⟩
    · have htid_ne_caller : tid.toObjId ≠ caller.toObjId :=
        fun h => hTC (ThreadId.toObjId_injective tid caller h)
      have htid_ne_rid : tid.toObjId ≠ rid.toObjId := by
        intro h; rw [h, hReplyObj'] at hTcb; cases hTcb
      rw [hFrame tid.toObjId htid_ne_rid htid_ne_caller] at hTcb
      obtain ⟨r, hr, hrc⟩ := hRecip.1 tid tcb ridv hTcb hRep
      have hridv_ne_rid : ridv.toObjId ≠ rid.toObjId := by
        intro h; rw [h, hReplyObj] at hr
        simp only [Option.some.injEq, KernelObject.reply.injEq] at hr
        subst hr; rw [hFree] at hrc; cases hrc
      have hridv_ne_caller : ridv.toObjId ≠ caller.toObjId := by
        intro h; rw [h, hCallerObj] at hr; cases hr
      rw [← hFrame ridv.toObjId hridv_ne_rid hridv_ne_caller] at hr
      exact ⟨r, hr, hrc⟩
  · -- backward: a reply naming a thread finds the thread pointing back.
    intro ridv r tid hRep hCaller
    by_cases hRR : ridv = rid
    · subst hRR
      rw [hReplyObj'] at hRep
      simp only [Option.some.injEq, KernelObject.reply.injEq] at hRep
      subst hRep
      try simp only at hCaller
      have : tid = caller := by simpa [hc] using hCaller.symm
      subst this
      -- the linked caller is `blockedOnReply` (precondition + ipcState preserved).
      obtain ⟨ep, hBlk⟩ := hCallerBlk tcbC hGetC
      have hIpc : tcbC'.ipcState = tcbC.ipcState :=
        linkCallerReply_caller_ipcState_preserved st tid ridv tcbC hObjInv hGetC st' tcbC' hStep hGetC'
      exact ⟨tcbC', hCallerObj', hRepC', ep, by rw [hIpc]; exact hBlk⟩
    · have hridv_ne_rid : ridv.toObjId ≠ rid.toObjId :=
        fun h => hRR (SeLe4n.ReplyId.toObjId_injective ridv rid h)
      have hridv_ne_caller : ridv.toObjId ≠ caller.toObjId := by
        intro h; rw [h, hCallerObj'] at hRep; cases hRep
      rw [hFrame ridv.toObjId hridv_ne_rid hridv_ne_caller] at hRep
      obtain ⟨tcb, ht, htr, hBlk⟩ := hRecip.2 ridv r tid hRep hCaller
      have htid_ne_caller : tid.toObjId ≠ caller.toObjId := by
        intro h; rw [h, hCallerObj] at ht
        simp only [Option.some.injEq, KernelObject.tcb.injEq] at ht
        subst ht; rw [hCFree] at htr; cases htr
      have htid_ne_rid : tid.toObjId ≠ rid.toObjId := by
        intro h; rw [h, hReplyObj] at ht; cases ht
      rw [← hFrame tid.toObjId htid_ne_rid htid_ne_caller] at ht
      exact ⟨tcb, ht, htr, hBlk⟩

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (PR #822 review): `linkCallerReply` **establishes**
`replyCallerLinkage`. On success the only changed slots are the linked reply
(`rid`, now `caller := some caller`) and the linking caller (`caller`, now
`replyObject := some rid`) — mutually reciprocal — while every other TCB/Reply is
framed past unchanged. The success preconditions (`linkCallerReply_pre`: the reply
was free, the caller held no reply) rule out a pre-existing link to `rid` or from
`caller`, so the bidirectional invariant re-establishes from `replyCallerLinkage st`. -/
theorem linkCallerReply_establishes_replyCallerLinkage (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hc : caller ≠ ⟨0⟩)
    (hRecip : replyCallerLinkageReciprocal st) (hObjInv : st.objects.invExt)
    (hCallerBlk : ∀ tc, st.getTcb? caller = some tc →
      ∃ (ep : SeLe4n.ObjId), tc.ipcState = .blockedOnReply ep)
    -- WS-SM SM6.D (#7.4): every OTHER `.blockedOnReply` TCB already carries a reply.
    -- `caller` is excluded: at the link site it is `.blockedOnReply` but not-yet-linked
    -- (`replyObject = none`), so the full third clause is momentarily false there — the
    -- link this step performs is exactly what restores it for `caller`.
    (hThirdExc : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
        (ep : SeLe4n.ObjId),
        tid ≠ caller →
        st.objects[tid.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .blockedOnReply ep →
        ∃ ridv, tcb.replyObject = some ridv)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    replyCallerLinkage st' := by
  obtain ⟨⟨r0, hGetR, hFree⟩, tcbC, hGetC, hCFree⟩ :=
    linkCallerReply_pre st st' caller rid hObjInv hStep
  obtain ⟨tcbC', hGetC', hRepC'⟩ :=
    linkCallerReply_replyObject_some st caller rid hObjInv st' hStep
  have hR1' : st'.getReply? rid = some { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) } :=
    linkCallerReply_getReply?_caller_some st caller rid r0 hObjInv hGetR st' hStep
  have hCallerObj' : st'.objects[caller.toObjId]? = some (.tcb tcbC') :=
    (getTcb?_eq_some_iff st' caller tcbC').mp hGetC'
  have hReplyObj' : st'.objects[rid.toObjId]? = some (.reply { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) :=
    (getReply?_eq_some_iff st' rid _).mp hR1'
  have hFrame : ∀ x, x ≠ rid.toObjId → x ≠ caller.toObjId →
      st'.objects[x]? = st.objects[x]? :=
    fun x hxR hxC => linkCallerReply_objects_frame st st' caller rid hObjInv hStep x hxR hxC
  refine ⟨linkCallerReply_establishes_replyCallerLinkageReciprocal st st' caller rid hc hRecip
    hObjInv hCallerBlk hStep, ?third⟩
  -- third (#7.4): every `.blockedOnReply` TCB at `st'` carries a `replyObject`.
  intro tid tcb ep hTcb hBlk
  by_cases hTC : tid = caller
  · -- the just-linked caller now carries `replyObject = some rid`.
    subst hTC
    have htcb : tcbC' = tcb := by
      have := hCallerObj'.symm.trans hTcb; simpa using this
    subst htcb
    exact ⟨rid, hRepC'⟩
  · -- a different TCB is framed past unchanged ⇒ already `.blockedOnReply` at `st`.
    have htid_ne_caller : tid.toObjId ≠ caller.toObjId :=
      fun h => hTC (ThreadId.toObjId_injective tid caller h)
    have htid_ne_rid : tid.toObjId ≠ rid.toObjId := by
      intro h; rw [h, hReplyObj'] at hTcb; cases hTcb
    rw [hFrame tid.toObjId htid_ne_rid htid_ne_caller] at hTcb
    exact hThirdExc tid tcb ep hTC hTcb hBlk

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (PR #822 review / #7.4): `consumeCallerReply` **preserves**
`replyCallerLinkageReciprocal` when invoked on a *mutually linked* pair
(`r0.caller = some caller`). It clears both halves (`rid.caller := none`,
`caller.replyObject := none`); by reciprocity the back-link is reciprocal
(`caller.replyObject = some rid`), so clearing the pair removes exactly one consistent
edge and frames the rest.

This is deliberately the **reciprocal** half of `replyCallerLinkage`, not the full
invariant: standalone `consumeCallerReply` clears the caller's `replyObject` **without**
unblocking it, so on a still-`.blockedOnReply` caller it would *strand* the third clause
(`blockedOnReply ⇒ replyObject`). The live `.reply` path unblocks the caller (it leaves
`.blockedOnReply` for `.ready`) **before** the link is torn down, so the fused
reply transition — not this primitive — re-establishes the third clause (the unblocked
caller no longer constrains it). `consumeCallerReply` is reply-path prep awaiting that
fusion; this lemma carries the part it genuinely preserves on its own. -/
theorem consumeCallerReply_closes_replyCallerLinkageExcept (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (r0 : SeLe4n.Kernel.Reply)
    (hRecip : replyCallerLinkageExcept st caller) (hObjInv : st.objects.invExt)
    (hGetR : st.getReply? rid = some r0) (hLinked : r0.caller = some caller)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
  have hReplyObj : st.objects[rid.toObjId]? = some (.reply r0) :=
    (getReply?_eq_some_iff st rid r0).mp hGetR
  -- mutual link: the caller points back at `rid` (reciprocity from `hRecip`).
  obtain ⟨tcbC, hCallerObj, hCallerRep, _⟩ := hRecip.1.2 rid r0 caller hReplyObj hLinked
  have hC_ne : caller.toObjId ≠ rid.toObjId :=
    getTcb?_getReply?_slot_ne st caller rid tcbC r0
      ((getTcb?_eq_some_iff st caller tcbC).mpr hCallerObj) hGetR
  -- the caller TCB survives the consume (reply-less); used to exclude a reply at
  -- the caller slot in the backward direction.
  have hCallerTcb' : ∃ t, st'.objects[caller.toObjId]? = some (.tcb t) := by
    have hStep2 := hStep
    unfold consumeCallerReply at hStep2
    cases hCons : consumeReply rid st with
    | error e => rw [hCons] at hStep2; simp at hStep2
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hCons] at hStep2
      have hObjInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
      have hT1 : st1.getTcb? caller = some tcbC := by
        rw [getTcb?_eq_some_iff]
        have hfr : st1.objects[caller.toObjId]? = st.objects[caller.toObjId]? := by
          unfold consumeReply at hCons
          cases hGetR2 : st.getReply? rid with
          | none => rw [hGetR2] at hCons; cases hCons; rfl
          | some r2 =>
            rw [hGetR2] at hCons
            exact storeObject_objects_ne st st1 rid.toObjId caller.toObjId _ hC_ne hObjInv hCons
        rw [hfr]; exact hCallerObj
      rw [hT1] at hStep2
      refine ⟨{ tcbC with replyObjectCode := 0 }, ?_⟩
      have hLook := storeObject_inserted_object_lookup st1 caller.toObjId
        (.tcb { tcbC with replyObjectCode := 0 }) hObjInv1 st' hStep2
      exact hLook
  -- post-conditions: `rid` now caller-less; any surviving caller TCB reply-less.
  have hR1' : st'.getReply? rid = some r0.consumed :=
    consumeCallerReply_getReply?_caller_none st caller rid r0 hObjInv hGetR st' hStep
  have hReplyObj' : st'.objects[rid.toObjId]? = some (.reply r0.consumed) :=
    (getReply?_eq_some_iff st' rid _).mp hR1'
  have hCallerNone' : ∀ tcb', st'.objects[caller.toObjId]? = some (.tcb tcb') →
      tcb'.replyObject = none := by
    intro tcb' hObj
    exact consumeCallerReply_replyObject_none st caller rid hObjInv st' tcb' hStep
      ((getTcb?_eq_some_iff st' caller tcb').mpr hObj)
  have hFrame : ∀ x, x ≠ rid.toObjId → x ≠ caller.toObjId →
      st'.objects[x]? = st.objects[x]? :=
    fun x hxR hxC => consumeCallerReply_objects_frame st st' caller rid hObjInv hStep x hxR hxC
  refine ⟨?fwd, ?bwd⟩
  · intro tid tcb ridv hTcb hRep
    by_cases hTC : tid = caller
    · subst hTC; rw [hCallerNone' tcb hTcb] at hRep; cases hRep
    · have htid_ne_caller : tid.toObjId ≠ caller.toObjId :=
        fun h => hTC (ThreadId.toObjId_injective tid caller h)
      have htid_ne_rid : tid.toObjId ≠ rid.toObjId := by
        intro h; rw [h, hReplyObj'] at hTcb; cases hTcb
      rw [hFrame tid.toObjId htid_ne_rid htid_ne_caller] at hTcb
      obtain ⟨r, hr, hrc⟩ := hRecip.1.1 tid tcb ridv hTcb hRep
      have hridv_ne_rid : ridv.toObjId ≠ rid.toObjId := by
        intro h; rw [h, hReplyObj] at hr
        simp only [Option.some.injEq, KernelObject.reply.injEq] at hr
        subst hr; rw [hLinked] at hrc
        simp only [Option.some.injEq] at hrc; exact hTC hrc.symm
      have hridv_ne_caller : ridv.toObjId ≠ caller.toObjId := by
        intro h; rw [h, hCallerObj] at hr; cases hr
      rw [← hFrame ridv.toObjId hridv_ne_rid hridv_ne_caller] at hr
      exact ⟨r, hr, hrc⟩
  · intro ridv r tid hRep hCaller
    by_cases hRR : ridv = rid
    · subst hRR; rw [hReplyObj'] at hRep
      simp only [Option.some.injEq, KernelObject.reply.injEq] at hRep
      subst hRep; rw [Reply.consumed_caller] at hCaller; cases hCaller
    · have hridv_ne_rid : ridv.toObjId ≠ rid.toObjId :=
        fun h => hRR (SeLe4n.ReplyId.toObjId_injective ridv rid h)
      have hridv_ne_caller : ridv.toObjId ≠ caller.toObjId := by
        intro h; obtain ⟨t, ht⟩ := hCallerTcb'; rw [h, ht] at hRep; cases hRep
      rw [hFrame ridv.toObjId hridv_ne_rid hridv_ne_caller] at hRep
      obtain ⟨tcb, ht, htr, hCase⟩ := hRecip.1.2 ridv r tid hRep hCaller
      have htid_ne_caller : tid.toObjId ≠ caller.toObjId := by
        intro h; rw [h, hCallerObj] at ht
        simp only [Option.some.injEq, KernelObject.tcb.injEq] at ht
        rw [ht] at hCallerRep; rw [hCallerRep] at htr
        simp only [Option.some.injEq] at htr; exact hRR htr.symm
      -- WS-RR RR8.7: the relaxation is at `caller` alone, and this Reply does not
      -- name it -- `caller`'s single `replyObject` already names `rid`, which this
      -- branch has excluded -- so the blocking clause is available after all.
      have hBlk : ∃ (ep : SeLe4n.ObjId),
          tcb.ipcState = .blockedOnReply ep := by
        rcases hCase with hEq | hB
        · exact absurd (congrArg SeLe4n.ThreadId.toObjId hEq) htid_ne_caller
        · exact hB
      have htid_ne_rid : tid.toObjId ≠ rid.toObjId := by
        intro h; rw [h, hReplyObj] at ht; cases ht
      rw [← hFrame tid.toObjId htid_ne_rid htid_ne_caller] at ht
      exact ⟨tcb, ht, htr, hBlk⟩

-- NOTE: `linkCallerReply_preserves_ipcInvariantFull` and
-- `consumeCallerReply_establishes_ipcInvariantFull_of_exceptReplyLinkage` are
-- defined further down, after the D3 `pendingReceiveReplyWellFormed` frame
-- family, so their de-threaded forms can derive the 17th conjunct via
-- `linkCallerReply_preserves_pendingReceiveReplyWellFormed` and
-- `consumeCallerReply_preserves_pendingReceiveReplyWellFormed` respectively.
-- WS-RR RR8.7 renamed the second: it takes the RELAXED pre-state
-- `ipcInvariantFullExceptReplyLinkage`, because its `_preserves_` spelling asked
-- for the full bundle of a state whose answered caller is already woken, which
-- reciprocity's second direction refutes -- so it was vacuous.

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointSendDual` **preserves** the third clause — it never sets
any TCB to `.blockedOnReply` (rendezvous: receiver `.ready`; blocking: sender
`.blockedOnSend`) and never touches `replyObject`, so the clause is framed throughout.
A preserve case (the `.blockedOnReply` set is never grown), not an establish. -/
theorem endpointSendDual_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : blockedOnReplyHasReplyObject st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping. It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hHead, hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hHead, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hHead, hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hP1 := endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hP2 := storeTcbReceiveComplete_nonBlocked_preserves_blockedOnReplyHasReplyObject
              pair.2.2 st2 pair.1 (some (sendPayloadMessage st sender payload)) hObjInv1 hP1 hMsg
            exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1) hP2
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender st st1 hObjInv hEnq
          have hP1 := endpointQueueEnqueue_preserves_blockedOnReplyHasReplyObject endpointId false sender st st1 hObjInv hInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hP2 := storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
              st1 st2 sender (.blockedOnSend endpointId) none hObjInv1 hP1 (by simp) hMsg
            exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 sender) hP2

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: storing any **non-TCB** object frames the third clause — the
keystone `hNew` is vacuous since the stored object is never a `.tcb`. Generalises the
`.endpoint` helper; used by the notification transitions (`.notification` stores). -/
theorem storeObject_nonTcb_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hNonTcb : ∀ tcb, obj ≠ .tcb tcb)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st'))
    (hInv : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject st' :=
  storeObject_preserves_blockedOnReplyHasReplyObject st st' id obj hObjInv hInv
    (fun t _ ho _ => absurd ho (hNonTcb t)) hStore

-- ============================================================================
-- WS-RR RR3.7: the `replyLinkageFrame` primitive family.
--
-- `replyCallerLinkageReciprocal` was the last conjunct with no per-transition
-- establisher, so every `ipcInvariantFull` bundle threaded it. These are the
-- store-level frames the seven transitions compose, in the same shape as the
-- `donationOwnerFrame` / `timeoutBudgetFrame` families beside them: a
-- reflexive, transitive relation, one lemma per primitive, and the folded
-- transition's frame is the chain.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: a TCB store frames the reply linkage when it preserves the
written thread's `replyObject` and — when that thread is linked — its
`.blockedOnReply`-ness. The generic store-level lemma the primitive frames below
all reduce to. -/
theorem storeObject_modifiedTcb_replyLinkageFrame
    (st st' : SystemState) (id : SeLe4n.ObjId) (origTcb newTcb : TCB)
    (hOrig : st.objects[id]? = some (.tcb origTcb))
    (hReplyEq : newTcb.replyObject = origTcb.replyObject)
    (hLinkedState : (∃ rid, origTcb.replyObject = some rid) →
      ∀ (ep : SeLe4n.ObjId),
        origTcb.ipcState = .blockedOnReply ep →
        ∃ (ep' : SeLe4n.ObjId),
          newTcb.ipcState = .blockedOnReply ep')
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id (.tcb newTcb) st = .ok ((), st')) :
    replyLinkageFrame st st' := by
  have hStored : st'.objects[id]? = some (.tcb newTcb) :=
    storeObject_objects_eq st st' id _ hObjInv hStore
  refine ⟨replyLinkageFrame.callerAgree_of_objectAgree (fun rid r => ?_),
    fun tid tcb' hTcb' => ?_, fun tid tcb rid hTcb hRO => ?_⟩
  · by_cases hEq : rid.toObjId = id
    · rw [hEq, hStored, hOrig]; simp
    · rw [storeObject_objects_ne st st' id rid.toObjId _ hEq hObjInv hStore]
  · by_cases hEq : tid.toObjId = id
    · rw [hEq, hStored] at hTcb'
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb'.symm)
      exact ⟨origTcb, by rw [hEq]; exact hOrig, hReplyEq⟩
    · rw [storeObject_objects_ne st st' id tid.toObjId _ hEq hObjInv hStore] at hTcb'
      exact ⟨tcb', hTcb', rfl⟩
  · by_cases hEq : tid.toObjId = id
    · rw [hEq, hOrig] at hTcb
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb.symm)
      exact ⟨newTcb, by rw [hEq]; exact hStored, hReplyEq, hLinkedState ⟨rid, hRO⟩⟩
    · refine ⟨tcb, ?_, rfl, fun ep hb => ⟨ep, hb⟩⟩
      rw [storeObject_objects_ne st st' id tid.toObjId _ hEq hObjInv hStore]; exact hTcb

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: a `storeObject` that replaces one **non-TCB, non-Reply** object
with another frames the reply linkage — the endpoint and notification stores
every IPC transition makes.

The *pre*-state object's shape is a hypothesis, not an afterthought: a store that
overwrote a Reply would destroy a back-link, and one that overwrote a TCB would
destroy a forward link, and neither is visible from the written object alone.
Every call site has the pre-state lookup to hand. -/
theorem storeObject_nonTcbNonReply_replyLinkageFrame
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj origObj : KernelObject)
    (hOrig : st.objects[id]? = some origObj)
    (hNonTcb : ∀ tcb, obj ≠ .tcb tcb)
    (hNonReply : ∀ r, obj ≠ .reply r)
    (hOrigNonTcb : ∀ tcb, origObj ≠ .tcb tcb)
    (hOrigNonReply : ∀ r, origObj ≠ .reply r)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    replyLinkageFrame st st' := by
  have hStored : st'.objects[id]? = some obj :=
    storeObject_objects_eq st st' id _ hObjInv hStore
  refine ⟨replyLinkageFrame.callerAgree_of_objectAgree (fun rid r => ?_),
    fun tid tcb' hTcb' => ?_, fun tid tcb rid hTcb hRO => ?_⟩
  · by_cases hEq : rid.toObjId = id
    · rw [hEq, hStored, hOrig]
      exact ⟨fun h => absurd (Option.some.inj h) (hNonReply r),
             fun h => absurd (Option.some.inj h) (hOrigNonReply r)⟩
    · rw [storeObject_objects_ne st st' id rid.toObjId _ hEq hObjInv hStore]
  · by_cases hEq : tid.toObjId = id
    · rw [hEq, hStored] at hTcb'
      exact absurd (Option.some.inj hTcb') (hNonTcb tcb')
    · rw [storeObject_objects_ne st st' id tid.toObjId _ hEq hObjInv hStore] at hTcb'
      exact ⟨tcb', hTcb', rfl⟩
  · by_cases hEq : tid.toObjId = id
    · rw [hEq, hOrig] at hTcb
      exact absurd (Option.some.inj hTcb) (hOrigNonTcb tcb)
    · refine ⟨tcb, ?_, rfl, fun ep hb => ⟨ep, hb⟩⟩
      rw [storeObject_objects_ne st st' id tid.toObjId _ hEq hObjInv hStore]; exact hTcb

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.16: a `.reply` store that keeps the stored Reply's `caller` frames
the reply linkage.**  The member of this family the reply-stack writers need: the
splice's three stores and the donation pop's two rewrite `prev` / `next`, which
the linkage reads nowhere, and leave `caller` exactly where it was.

Its neighbour `storeObject_nonTcbNonReply_replyLinkageFrame` excludes a Reply on
purpose — a store that *overwrote* one would destroy a back-link, and nothing
about the written object says otherwise — so a Reply store states the agreement it
genuinely has (`hCaller`) rather than being left outside the family.  That is the
whole reason `storeObject_reply_stackLinks_preserves_ipcInvariantFull` used to
re-derive the linkage by hand instead of composing a frame, and with it the
relaxed twin beside that theorem is the same composition one strength down. -/
theorem storeObject_reply_caller_replyLinkageFrame
    (st st' : SystemState) (rid : SeLe4n.ReplyId) (r r' : Reply)
    (hOrig : st.objects[rid.toObjId]? = some (.reply r))
    (hCaller : r'.caller = r.caller)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject rid.toObjId (.reply r') st = .ok ((), st')) :
    replyLinkageFrame st st' := by
  have hStored : st'.objects[rid.toObjId]? = some (.reply r') :=
    storeObject_objects_eq st st' rid.toObjId _ hObjInv hStore
  refine ⟨fun q c => ?_, fun tid tcb' hTcb' => ?_, fun tid tcb q hTcb hRO => ?_⟩
  · by_cases hEq : q.toObjId = rid.toObjId
    · rw [hEq, hStored, hOrig]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨r0, h0, hc0⟩ := h
        refine ⟨r, rfl, ?_⟩
        rw [← hc0, ← KernelObject.reply.inj (Option.some.inj h0), hCaller]
      · obtain ⟨r0, h0, hc0⟩ := h
        refine ⟨r', rfl, ?_⟩
        rw [← hc0, ← KernelObject.reply.inj (Option.some.inj h0), hCaller]
    · rw [storeObject_objects_ne st st' rid.toObjId q.toObjId _ hEq hObjInv hStore]
  · by_cases hEq : tid.toObjId = rid.toObjId
    · rw [hEq, hStored] at hTcb'; cases hTcb'
    · rw [storeObject_objects_ne st st' rid.toObjId tid.toObjId _ hEq hObjInv hStore] at hTcb'
      exact ⟨tcb', hTcb', rfl⟩
  · by_cases hEq : tid.toObjId = rid.toObjId
    · rw [hEq, hOrig] at hTcb; cases hTcb
    · refine ⟨tcb, ?_, rfl, fun ep hb => ⟨ep, hb⟩⟩
      rw [storeObject_objects_ne st st' rid.toObjId tid.toObjId _ hEq hObjInv hStore]
      exact hTcb

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: an endpoint store frames the reply linkage. -/
theorem storeObject_endpoint_replyLinkageFrame
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ep0 ep : Endpoint)
    (hOrig : st.objects[oid]? = some (.endpoint ep0))
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok ((), st')) :
    replyLinkageFrame st st' :=
  storeObject_nonTcbNonReply_replyLinkageFrame st st' oid (.endpoint ep) (.endpoint ep0) hOrig
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) hObjInv hStore

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: the `pair`-shaped endpoint-store frame, so it threads the
success branch of `endpointQueuePopHead` / `endpointQueueEnqueue`. -/
theorem storeObject_endpoint_replyLinkageFrame'
    (st : SystemState) (oid : SeLe4n.ObjId) (ep0 ep : Endpoint) (pair : Unit × SystemState)
    (hOrig : st.objects[oid]? = some (.endpoint ep0))
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok pair) :
    replyLinkageFrame st pair.2 := by
  obtain ⟨⟨⟩, st'⟩ := pair
  exact storeObject_endpoint_replyLinkageFrame st st' oid ep0 ep hOrig hObjInv hStore

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: a notification store frames the reply linkage. -/
theorem storeObject_notification_replyLinkageFrame
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ntfn0 ntfn : Notification)
    (hOrig : st.objects[oid]? = some (.notification ntfn0))
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.notification ntfn) st = .ok ((), st')) :
    replyLinkageFrame st st' :=
  storeObject_nonTcbNonReply_replyLinkageFrame st st' oid (.notification ntfn)
    (.notification ntfn0) hOrig (fun _ => by simp) (fun _ => by simp)
    (fun _ => by simp) (fun _ => by simp) hObjInv hStore

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: an `ipcState` (+ message) write on an **unlinked** thread frames
the reply linkage. The unlinked premise is what the conjunct actually needs:
a thread carrying no reply object is invisible to both clauses, so its state may
change freely. Callers derive it from their `hSenderNotReply`-shaped side
condition via `replyCallerLinkageReciprocal.unlinkedOfNotBlockedOnReply`. -/
theorem storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hUnlinked : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    replyLinkageFrame st st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok pr =>
      obtain ⟨⟨⟩, st''⟩ := pr
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_replyLinkageFrame st st'' tid.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg } ipc) hOrig rfl
        (fun ⟨rid, hRid⟩ => absurd hRid (by rw [hUnlinked tcb hOrig]; simp)) hObjInv hSO

/-- `storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_replyLinkageFrame_of_unlinked
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (hUnlinked : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    replyLinkageFrame st st' := by
  unfold storeTcbSignalWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok pr =>
      obtain ⟨⟨⟩, st''⟩ := pr
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_replyLinkageFrame st st'' tid.toObjId tcb
        (TCB.signalWoken badge tcb) hOrig rfl
        (fun ⟨rid, hRid⟩ => absurd hRid (by rw [hUnlinked tcb hOrig]; simp)) hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: the `_fromTcb` form of the store above. -/
theorem storeTcbIpcStateAndMessage_fromTcb_replyLinkageFrame_of_unlinked
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hOrig : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hUnlinked : tcb.replyObject = none)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage_fromTcb st tid tcb ipc msg = .ok st') :
    replyLinkageFrame st st' := by
  unfold storeTcbIpcStateAndMessage_fromTcb at hStep
  cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
  | error e => simp [hSO] at hStep
  | ok pr =>
    obtain ⟨⟨⟩, st''⟩ := pr
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    exact storeObject_modifiedTcb_replyLinkageFrame st st'' tid.toObjId tcb
      (TCB.setIpcState { tcb with pendingMessage := msg } ipc) hOrig rfl
      (fun ⟨rid, hRid⟩ => absurd hRid (by rw [hUnlinked]; simp)) hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: an `ipcState`-only write on an **unlinked** thread frames it. -/
theorem storeTcbIpcState_replyLinkageFrame_of_unlinked
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hUnlinked : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    replyLinkageFrame st st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hSO] at hStep
    | ok pr =>
      obtain ⟨⟨⟩, st''⟩ := pr
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_replyLinkageFrame st st'' tid.toObjId tcb
        (tcb.setIpcState ipc) hOrig rfl
        (fun ⟨rid, hRid⟩ => absurd hRid (by rw [hUnlinked tcb hOrig]; simp)) hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: the receive-completion write on an **unlinked** thread frames it.
`storeTcbReceiveComplete` sets `.ready`, the delivered message and clears the
server-first stash — `replyObject` is untouched. -/
theorem storeTcbReceiveComplete_replyLinkageFrame_of_unlinked
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hUnlinked : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    replyLinkageFrame st st' := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId
        (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hSO] at hStep
    | ok pr =>
      obtain ⟨⟨⟩, st''⟩ := pr
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_replyLinkageFrame st st'' tid.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)
        hOrig rfl
        (fun ⟨rid, hRid⟩ => absurd hRid (by rw [hUnlinked tcb hOrig]; simp)) hObjInv hSO

/-- `storeTcbReceiveComplete_replyLinkageFrame_of_unlinked` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_replyLinkageFrame_of_unlinked
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hUnlinked : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    replyLinkageFrame st st' := by
  unfold storeTcbSignalBoundWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId
        (.tcb (TCB.signalBoundWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok pr =>
      obtain ⟨⟨⟩, st''⟩ := pr
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_replyLinkageFrame st st'' tid.toObjId tcb
        (TCB.signalBoundWoken badge tcb)
        hOrig rfl
        (fun ⟨rid, hRid⟩ => absurd hRid (by rw [hUnlinked tcb hOrig]; simp)) hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: `endpointQueuePopHead` frames the reply linkage. One endpoint
store followed by one or two queue-link writes — neither touches `replyObject`,
`ipcState` or any Reply. Navigation mirrors
`endpointQueuePopHead_preserves_blockedOnReplyHasReplyObject` line for line. -/
theorem endpointQueuePopHead_replyLinkageFrame
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (rTid : SeLe4n.ThreadId) (rTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (rTid, rTcb, st')) :
    replyLinkageFrame st st' :=
  (endpointQueuePopHead_ringWrite hStep).replyLinkageFrame hObjInv

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: `endpointQueueEnqueue` frames the reply linkage — one endpoint
store plus one or two queue-link writes. -/
theorem endpointQueueEnqueue_replyLinkageFrame
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    replyLinkageFrame st st' :=
  (endpointQueueEnqueue_ringWrite hStep).replyLinkageFrame hObjInv

open SeLe4n.Model.SystemState in
/-- WS-OD OD3.2: the donation return's reply-stack head clear frames the reply
linkage.  It resets the popped Reply's `next` and `prev` and leaves its
`caller` — the only Reply field this frame is about — and it writes no TCB, so
both link directions carry unchanged. -/
theorem storeDonationHeadClear_replyLinkageFrame
    {head? : Option SeLe4n.ReplyId} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : storeDonationHeadClear head? st = .ok st') :
    replyLinkageFrame st st' := by
  refine ⟨?_,
    fun tid tcb' hTcb' =>
      ⟨tcb', storeDonationHeadClear_tcb_backward hObjInv h tid.toObjId tcb' hTcb', rfl⟩,
    fun tid tcb rid' hTcb hRO =>
      ⟨tcb, storeDonationHeadClear_tcb_eq hObjInv h tid.toObjId tcb hTcb, rfl,
        fun ep hb => ⟨ep, hb⟩⟩⟩
  rcases storeDonationHeadClear_cases h with rfl | ⟨rid, r, _, hRead, hS⟩
  · exact fun _ _ => Iff.rfl
  · intro rid' c
    by_cases hEq : rid'.toObjId = rid.toObjId
    · rw [hEq, storeObject_objects_eq' st rid.toObjId _ _ hObjInv hS, hRead]
      simp
    · rw [storeObject_objects_ne st st' rid.toObjId rid'.toObjId _ hEq hObjInv hS]

open SeLe4n.Model.SystemState in
/-- `v0.35.4`: the pop's re-head of the frame below frames the reply linkage —
one Reply store that rewrites `next` and leaves `caller`, and no TCB. -/
theorem storeReplyReHead_replyLinkageFrame
    {scId : SeLe4n.SchedContextId} {head? : Option SeLe4n.ReplyId} {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : storeReplyReHead scId head? st = .ok st') :
    replyLinkageFrame st st' := by
  refine ⟨?_,
    fun tid tcb' hTcb' =>
      ⟨tcb', storeReplyReHead_tcb_backward hObjInv h tid.toObjId tcb' hTcb', rfl⟩,
    fun tid tcb rid' hTcb hRO =>
      ⟨tcb, storeReplyReHead_tcb_eq hObjInv h tid.toObjId tcb hTcb, rfl,
        fun ep hb => ⟨ep, hb⟩⟩⟩
  rcases storeReplyReHead_cases h with rfl | ⟨rid, r, _, hRead, hS⟩
  · exact fun _ _ => Iff.rfl
  · intro rid' c
    by_cases hEq : rid'.toObjId = rid.toObjId
    · rw [hEq, storeObject_objects_eq' st rid.toObjId _ _ hObjInv hS, hRead]
      simp
    · rw [storeObject_objects_ne st st' rid.toObjId rid'.toObjId _ hEq hObjInv hS]

open SeLe4n.Model.SystemState in
/-- `v0.35.4`: the whole pop frames the reply linkage — its two Reply stores
composed; the identity at `none`. -/
theorem storeDonationHeadPop_replyLinkageFrame
    {scId : SeLe4n.SchedContextId} {head? : Option StackFrame}
    {st st' : SystemState}
    (hObjInv : st.objects.invExt)
    (h : storeDonationHeadPop scId head? st = .ok st') :
    replyLinkageFrame st st' := by
  rcases storeDonationHeadPop_cases h with ⟨_, rfl⟩ | ⟨rid, r, s1, _, hClear, hReHead⟩
  · exact storeDonationHeadClear_replyLinkageFrame hObjInv (head? := none) rfl
  · exact (storeDonationHeadClear_replyLinkageFrame hObjInv hClear).trans
      (storeReplyReHead_replyLinkageFrame
        (storeDonationHeadClear_preserves_objects_invExt hObjInv hClear) hReHead)

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: the donation hand-back frames the reply linkage — it rewrites a
SchedContext, the two threads' `schedContextBinding`, and (WS-OD OD3.2) the
popped Reply's *stack* links, none of which is a caller back-link or a
`replyObject`. -/
theorem returnDonatedSchedContext_replyLinkageFrame
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (hStep : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    replyLinkageFrame st st' := by
  -- WS-OD OD3.2: composed off the operation's own store chain, so the pop's
  -- fourth write is one extra `.trans` rather than a fourth arm in a copy of the
  -- operation's case analysis.
  obtain ⟨sc, head?, clientTcb, serverTcb, s1, s2, s3, s4,
    hSc, _, _, _hHead, hS1, hClear, hL1, hS3, hL2, hS4, hEq⟩ :=
    returnDonatedSchedContext_ok_storeChain st st' serverTid scId originalOwner newOwner? hStep
  have hInv1 : s1.objects.invExt := storeObject_preserves_objects_invExt st s1 _ _ hObjInv hS1
  have hInv2 : s2.objects.invExt := storeDonationHeadPop_preserves_objects_invExt hInv1 hClear
  have hInv3 : s3.objects.invExt := storeObject_preserves_objects_invExt s2 s3 _ _ hInv2 hS3
  have hF1 : replyLinkageFrame st s1 :=
    storeObject_nonTcbNonReply_replyLinkageFrame st s1 scId.toObjId _ _ hSc
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      hObjInv hS1
  have hF2 := hF1.trans (storeDonationHeadPop_replyLinkageFrame hInv1 hClear)
  have hF3 := hF2.trans (storeObject_modifiedTcb_replyLinkageFrame s2 s3
    originalOwner.toObjId clientTcb
    { clientTcb with scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (donationReturnBinding scId newOwner?), scBindingOwnerCode := SeLe4n.Kernel.SchedContextBinding.ownerCode (donationReturnBinding scId newOwner?) }
    (lookupTcb_some_objects s2 originalOwner clientTcb hL1) rfl
    (fun _ ep hb => ⟨ep, hb⟩) hInv2 hS3)
  have hF4 := hF3.trans (storeObject_modifiedTcb_replyLinkageFrame s3 s4
    serverTid.toObjId serverTcb { serverTcb with scBindingScCode := 0, scBindingOwnerCode := 0 }
    (lookupTcb_some_objects s3 serverTid serverTcb hL2) rfl
    (fun _ ep hb => ⟨ep, hb⟩) hInv3 hS4)
  exact hF4.trans (replyLinkageFrame.of_objects_eq (by rw [hEq]))

open SeLe4n.Model.SystemState in
/-- The held pop frames the reply linkage: a context store, the head pop, and
one thread's binding codes. -/
theorem keepDonatedSchedContext_replyLinkageFrame {st st' : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {newOwner? : Option SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt)
    (hStep : keepDonatedSchedContext st holder scId newOwner? = .ok st') :
    replyLinkageFrame st st' := by
  obtain ⟨sc, head?, ht, s1, s2, hSc, _, _, _, hS1, hS2, hL, hS3⟩ :=
    keepDonatedSchedContext_ok_storeChain hStep
  have hInv1 : s1.objects.invExt := storeObject_preserves_objects_invExt st s1 _ _ hObjInv hS1
  have hInv2 : s2.objects.invExt := storeDonationHeadPop_preserves_objects_invExt hInv1 hS2
  have hF1 : replyLinkageFrame st s1 :=
    storeObject_nonTcbNonReply_replyLinkageFrame st s1 scId.toObjId _ _ hSc
      (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      hObjInv hS1
  have hF2 := hF1.trans (storeDonationHeadPop_replyLinkageFrame hInv1 hS2)
  exact hF2.trans (storeObject_modifiedTcb_replyLinkageFrame s2 st'
    holder.toObjId ht
    { ht with
        scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode
          (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)),
        scBindingOwnerCode := SeLe4n.Kernel.SchedContextBinding.ownerCode
          (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)) }
    (lookupTcb_some_objects s2 holder ht hL) rfl
    (fun _ ep hb => ⟨ep, hb⟩) hInv2 hS3)

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.7: the pre-receive donation cleanup frames the reply linkage — it is
either a no-op or one `returnDonatedSchedContext`. -/
theorem cleanupPreReceiveDonation_replyLinkageFrame
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) :
    replyLinkageFrame st (cleanupPreReceiveDonation st receiver) :=
  cleanupPreReceiveDonation_elimPops (P := fun s => replyLinkageFrame st s)
    (replyLinkageFrame.refl st)
    (fun scId originalOwner newOwner? st' hRet =>
      returnDonatedSchedContext_replyLinkageFrame st st' receiver scId originalOwner hObjInv
        newOwner? hRet)
    (fun _ _ _ hK => keepDonatedSchedContext_replyLinkageFrame hObjInv hK)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: a `storeTcbIpcState_fromTcb` whose new `ipcState` is not
`.blockedOnReply` frames the third clause (single `{tcb with ipcState := ipc}` store).
Covers the `.blockedOnNotification` block-path store on `notificationWait`. -/
theorem storeTcbIpcState_fromTcb_nonBlocked_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hNotBlocked : ∀ (ep : SeLe4n.ObjId), ipc ≠ .blockedOnReply ep)
    (hStep : storeTcbIpcState_fromTcb st tid tcb ipc = .ok st') :
    blockedOnReplyHasReplyObject st' := by
  unfold storeTcbIpcState_fromTcb at hStep
  cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    refine storeObject_preserves_blockedOnReplyHasReplyObject st st'' tid.toObjId _ hObjInv hInv
      (fun t ep ho hb => ?_) hSO
    simp only [KernelObject.tcb.injEq] at ho
    subst ho
    exact absurd hb (by simpa using hNotBlocked ep)

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.5: the `storeTcbIpcStateAndMessage_fromTcb` twin of the frame above.
`notificationWait`'s block path now writes `ipcState` and `pendingMessage` in one
store, and the third clause reads neither `pendingMessage` nor anything the extra
field touches. -/
theorem storeTcbIpcStateAndMessage_fromTcb_nonBlocked_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hNotBlocked : ∀ (ep : SeLe4n.ObjId), ipc ≠ .blockedOnReply ep)
    (hStep : storeTcbIpcStateAndMessage_fromTcb st tid tcb ipc msg = .ok st') :
    blockedOnReplyHasReplyObject st' := by
  unfold storeTcbIpcStateAndMessage_fromTcb at hStep
  cases hSO : storeObject tid.toObjId
      (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    refine storeObject_preserves_blockedOnReplyHasReplyObject st st'' tid.toObjId _ hObjInv hInv
      (fun t ep ho hb => ?_) hSO
    simp only [KernelObject.tcb.injEq] at ho
    subst ho
    exact absurd hb (by simpa using hNotBlocked ep)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `notificationSignal` **preserves** the third clause — it never
sets any TCB to `.blockedOnReply` (the woken waiter goes `.ready`) and the notification
stores are non-TCB, so the clause is framed. Mirrors
`notificationSignal_preserves_blockedThreadsPendingMessageConsistent`. -/
theorem notificationSignal_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      simp only [hWaiters] at hStep
      -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
        (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hInv1 := storeObject_nonTcb_preserves_blockedOnReplyHasReplyObject
          _ st1 notificationId (.notification _) (fun tcb => by simp) hD.2.1 hSO (blockedOnReplyHasReplyObject_of_ntfnLinksRewritten hD hInv)
        have hObjInv1 := storeObject_preserves_objects_invExt _ st1 notificationId _ hD.2.1 hSO
        split at hStep
        next => contradiction
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          have hInv2 := storeTcbSignalWoken_nonBlocked_preserves_blockedOnReplyHasReplyObject
            st1 st2 waiter _ hObjInv1 hInv1 hSM
          exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks _ waiter)
            hInv2
    | none =>
      simp only [hWaiters] at hStep
      split at hStep
      all_goals
        exact storeObject_nonTcb_preserves_blockedOnReplyHasReplyObject
          st st' notificationId (.notification _) (fun tcb => by simp) hObjInv hStep hInv
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `notificationWait` **preserves** the third clause — deliver path
sets the waiter `.ready`, block path sets it `.blockedOnNotification` (neither
`.blockedOnReply`), and the notification stores are non-TCB. Mirrors
`notificationWaitPark_preserves_blockedThreadsPendingMessageConsistent`'s split structure. -/
theorem notificationWaitPark_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    blockedOnReplyHasReplyObject st' := by
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    split at hStep
    · -- deliver: pendingBadge = some
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hInv1 := storeObject_nonTcb_preserves_blockedOnReplyHasReplyObject
          st st1 notificationId (.notification _) (fun tcb => by simp) hObjInv hSO hInv
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact storeTcbIpcState_nonBlocked_preserves_blockedOnReplyHasReplyObject
            st1 st2 waiter .ready hObjInv1 hInv1 (by simp) hSI
    · -- block: pendingBadge = none
      split at hStep
      · contradiction
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction
        · split at hStep
          next => contradiction
          next st1 hSO =>
            have hInv1 := storeObject_nonTcb_preserves_blockedOnReplyHasReplyObject
              st st1 notificationId (.notification _) (fun tcb => by simp) hObjInv hSO hInv
            have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
            split at hStep
            next => contradiction
            next st2 hSI =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 waiter)
                (storeTcbIpcStateAndMessage_fromTcb_nonBlocked_preserves_blockedOnReplyHasReplyObject
                  st1 st2 waiter waiterTcb (.blockedOnNotification notificationId) none hObjInv1 hInv1
                  (by simp) hSI)
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointReply` **preserves** the third clause — it only *unblocks*
the replied-to target (`.blockedOnReply → .ready`) and never sets any TCB to
`.blockedOnReply`, so the `.blockedOnReply` set shrinks and the clause is framed. (It does
not consume the reply object — that is `consumeCallerReply`.) -/
theorem endpointReply_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hMsg] at hStep
      | ok st'' =>
        simp only [hMsg] at hStep
        have hP := storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
          st st'' target .ready (some msg) hObjInv hInv (by simp) hMsg
        have hMid : blockedOnReplyHasReplyObject (ensureRunnable st'' target) :=
          blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st'' target) hP
        have hObjInvMid : (ensureRunnable st'' target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st'' target .ready (some msg) hObjInv hMsg
        -- PR #827 #3 fold: peel the atomic consume. The consumed caller
        -- (the reply `target`) was just stored `.ready`, so the frame's
        -- non-`.blockedOnReply` side condition discharges structurally.
        have hCallerNotBlocked : ∀ (t : TCB),
            (ensureRunnable st'' target).objects[target.toObjId]? = some (.tcb t) →
            ∀ ep, t.ipcState ≠ .blockedOnReply ep := by
          intro t hT ep hBad
          run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at t hT
          have hReady := storeTcbIpcStateAndMessage_ipcState_eq st st'' target .ready (some msg) hObjInv hMsg t hT
          rw [hReady] at hBad
          cases hBad
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]
          exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact removeCallerReplyFrame_preserves_blockedOnReplyHasReplyObject _ _ target rid
              hObjInvMid hMid hCallerNotBlocked hRm

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointReplyRecv` **preserves** the third clause — it unblocks
the reply target (`.ready`, framed) then runs `endpointReceiveDual`, which *establishes*
the clause (`endpointReceiveDual_establishes_blockedOnReplyHasReplyObject`). Composes the
unblock frame with the receive-leg establish. -/
theorem endpointReplyRecv_preserves_blockedOnReplyHasReplyObject
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    blockedOnReplyHasReplyObject st' := by
  unfold endpointReplyRecv at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      revert hStep
      cases hMsg : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp
      | ok stReplied =>
        simp only
        have hObjInvR := storeTcbIpcStateAndMessage_preserves_objects_invExt st stReplied replyTarget _ _ hObjInv hMsg
        have hPR := storeTcbIpcStateAndMessage_nonBlocked_preserves_blockedOnReplyHasReplyObject
          st stReplied replyTarget .ready (some msg) hObjInv hInv (by simp) hMsg
        have hObjInvE : (ensureRunnable stReplied replyTarget).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
        have hPE : blockedOnReplyHasReplyObject (ensureRunnable stReplied replyTarget) :=
          blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks stReplied replyTarget) hPR
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only
          cases hRecv : endpointReceiveDual endpointId receiver replyId
                ((ensureRunnable stReplied replyTarget)) with
          | error e => simp
          | ok pair =>
            intro hStep
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            exact endpointReceiveDual_establishes_blockedOnReplyHasReplyObject
              ((ensureRunnable stReplied replyTarget)) pair.2 endpointId receiver pair.1 replyId (hPE) (hObjInvE) hRecv
        | some rid =>
          cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable stReplied replyTarget) with
          | error e => simp [hCons]
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons]
            -- The consumed caller (the reply target) was just stored `.ready`.
            have hCallerNotBlocked : ∀ (t : TCB),
                (ensureRunnable stReplied replyTarget).objects[replyTarget.toObjId]? = some (.tcb t) →
                ∀ ep, t.ipcState ≠ .blockedOnReply ep := by
              intro t hT ep hBad
              run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at t hT
              have hReady := storeTcbIpcStateAndMessage_ipcState_eq st stReplied replyTarget .ready (some msg) hObjInv hMsg t hT
              rw [hReady] at hBad
              cases hBad
            have hP3 : blockedOnReplyHasReplyObject st3 :=
              removeCallerReplyFrame_preserves_blockedOnReplyHasReplyObject _ _ replyTarget rid
                hObjInvE hPE hCallerNotBlocked hCons
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInvE hCons
            cases hRecv : endpointReceiveDual endpointId receiver replyId
                (st3) with
            | error e => simp
            | ok pair =>
              intro hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact endpointReceiveDual_establishes_blockedOnReplyHasReplyObject
                (st3) pair.2 endpointId receiver pair.1 replyId (hP3) (hObjInv3) hRecv

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `ipcUnwrapCaps` (the IPC cap-transfer step) **preserves** the
third clause. It never creates a TCB — it writes only the receive slot's CNode, and only as a CNode
— so every `.tcb` in the post-state maps back to the same `.tcb` in the pre-state
(`ipcUnwrapCaps_tcb_backward`); the clause then transports unchanged. -/
theorem ipcUnwrapCaps_preserves_blockedOnReplyHasReplyObject
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st
             = .ok (summary, st')) :
    blockedOnReplyHasReplyObject st' := by
  intro tid tcb ep hTcb hBlk
  obtain ⟨t0, h0, hw⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot? st st'
    summary tid.toObjId tcb hObjInv hStep hTcb
  revert hBlk
  exact TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) (hInv tid t0 ep h0)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointCallWithCaps` **establishes** the third clause — the base
`endpointCall` establishes it, and the optional `ipcUnwrapCaps` cap-transfer frames it. -/
theorem endpointCallWithCaps_establishes_blockedOnReplyHasReplyObject
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : blockedOnReplyHasReplyObject st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    blockedOnReplyHasReplyObject st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hPMid := endpointCall_establishes_blockedOnReplyHasReplyObject st stMid endpointId caller payload hInv hObjInv hCall
    have hObjInvMid : stMid.objects.invExt := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks hAR hPMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_blockedOnReplyHasReplyObject _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointReceiveDualWithCaps` **establishes** the third clause —
base `endpointReceiveDual` establishes it; the optional `ipcUnwrapCaps` frames it. -/
theorem endpointReceiveDualWithCaps_establishes_blockedOnReplyHasReplyObject
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hInv : blockedOnReplyHasReplyObject st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    blockedOnReplyHasReplyObject st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hPMid := endpointReceiveDual_establishes_blockedOnReplyHasReplyObject st stMid endpointId receiver sid replyId hInv hObjInv hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    -- PR #873 round 8: a receive that dequeued nothing returns the bare
    -- transition's post-state, so the clause is the one it already gives.
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hPMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      have hMidR := blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks hAR hPMid
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hMidR
      · exact ipcUnwrapCaps_preserves_blockedOnReplyHasReplyObject _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2: `endpointSendDualWithCaps` **preserves** the third clause — base
`endpointSendDual` preserves it; the optional `ipcUnwrapCaps` frames it. -/
theorem endpointSendDualWithCaps_preserves_blockedOnReplyHasReplyObject
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : blockedOnReplyHasReplyObject st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    blockedOnReplyHasReplyObject st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hPMid := endpointSendDual_preserves_blockedOnReplyHasReplyObject st stMid endpointId sender payload hInv hObjInv hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := blockedOnReplyHasReplyObject_of_objectsAgreeOffRunLinks hAR hPMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_blockedOnReplyHasReplyObject _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

-- ============================================================================
-- IPC de-threading D6: `sameSchedContextBindings` store-op family
--
-- These mirror the `blockedOnReplyHasTarget` op-lemmas below but track the
-- binding-preservation needed by `donationBudgetTransfer_of_sameSchedContextBindings`.
-- Every core IPC store op writes a TCB only through `storeObject id (.tcb {orig with
-- <non-binding fields>})`, so the binding is preserved at the written slot and framed
-- everywhere else.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- D6 (foundational): storing a TCB that differs from a pre-state TCB at the same slot
only in non-binding fields preserves every TCB's `schedContextBinding`. -/
theorem storeObject_modifiedTcb_sameSchedContextBindings
    (st st' : SystemState) (id : SeLe4n.ObjId) (origTcb newTcb : TCB)
    (hOrig : st.objects[id]? = some (.tcb origTcb))
    (hBindEq : newTcb.schedContextBinding = origTcb.schedContextBinding)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id (.tcb newTcb) st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  intro y tcY hY
  by_cases hYid : y.toObjId = id
  · have hStored : st'.objects[id]? = some (.tcb newTcb) :=
      storeObject_objects_eq st st' id _ hObjInv hStore
    rw [hYid, hStored] at hY
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hY)
    exact ⟨origTcb, by rw [hYid]; exact hOrig, hBindEq.symm⟩
  · have hFrame : st'.objects[y.toObjId]? = st.objects[y.toObjId]? :=
      storeObject_objects_ne st st' id y.toObjId _ hYid hObjInv hStore
    rw [hFrame] at hY
    exact ⟨tcY, hY, rfl⟩

open SeLe4n.Model.SystemState in
/-- D6: a `storeObject` of a **non-TCB** object preserves every TCB's binding. -/
theorem storeObject_nonTcb_sameSchedContextBindings
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hNonTcb : ∀ tcb, obj ≠ .tcb tcb)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  intro y tcY hY
  by_cases hYid : y.toObjId = id
  · have hStored : st'.objects[id]? = some obj :=
      storeObject_objects_eq st st' id _ hObjInv hStore
    rw [hYid, hStored] at hY
    exact absurd (Option.some.inj hY) (hNonTcb tcY)
  · have hFrame : st'.objects[y.toObjId]? = st.objects[y.toObjId]? :=
      storeObject_objects_ne st st' id y.toObjId _ hYid hObjInv hStore
    rw [hFrame] at hY
    exact ⟨tcY, hY, rfl⟩

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbIpcState` preserves every TCB's binding. -/
theorem storeTcbIpcState_sameSchedContextBindings
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    sameSchedContextBindings st st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_sameSchedContextBindings st st'' tid.toObjId tcb
        (tcb.setIpcState ipc) (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbIpcState_fromTcb` preserves every TCB's binding (the pre-state slot
holds the supplied `tcb`, supplied via `hOrig`). -/
theorem storeTcbIpcState_fromTcb_sameSchedContextBindings
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (hOrig : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState_fromTcb st tid tcb ipc = .ok st') :
    sameSchedContextBindings st st' := by
  unfold storeTcbIpcState_fromTcb at hStep
  cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    exact storeObject_modifiedTcb_sameSchedContextBindings st st'' tid.toObjId tcb
      (tcb.setIpcState ipc) hOrig rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.5: the `storeTcbIpcStateAndMessage_fromTcb` twin of the frame above —
`schedContextBinding` is untouched by either written field. -/
theorem storeTcbIpcStateAndMessage_fromTcb_sameSchedContextBindings
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (msg : Option IpcMessage)
    (hOrig : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage_fromTcb st tid tcb ipc msg = .ok st') :
    sameSchedContextBindings st st' := by
  unfold storeTcbIpcStateAndMessage_fromTcb at hStep
  cases hSO : storeObject tid.toObjId
      (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    exact storeObject_modifiedTcb_sameSchedContextBindings st st'' tid.toObjId tcb
      (TCB.setIpcState { tcb with pendingMessage := msg } ipc) hOrig rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbIpcStateAndMessage` preserves every TCB's binding. -/
theorem storeTcbIpcStateAndMessage_sameSchedContextBindings
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    sameSchedContextBindings st st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_sameSchedContextBindings st st'' tid.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg } ipc) (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

/-- `storeTcbIpcStateAndMessage_sameSchedContextBindings` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_sameSchedContextBindings
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    sameSchedContextBindings st st' := by
  unfold storeTcbSignalWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_sameSchedContextBindings st st'' tid.toObjId tcb
        (TCB.signalWoken badge tcb) (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbReceiveComplete` preserves every TCB's binding. -/
theorem storeTcbReceiveComplete_sameSchedContextBindings
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    sameSchedContextBindings st st' := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_sameSchedContextBindings st st'' tid.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)
        (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

/-- `storeTcbReceiveComplete_sameSchedContextBindings` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_sameSchedContextBindings
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    sameSchedContextBindings st st' := by
  unfold storeTcbSignalBoundWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalBoundWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_sameSchedContextBindings st st'' tid.toObjId tcb
        (TCB.signalBoundWoken badge tcb)
        (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- D6: `pair`-shaped endpoint-store frame for `sameSchedContextBindings` (the endpoint is a
non-TCB object, so every TCB binding is framed). -/
theorem storeObject_endpoint_sameSchedContextBindings'
    (st : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint) (pair : Unit × SystemState)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok pair) :
    sameSchedContextBindings st pair.2 := by
  obtain ⟨⟨⟩, st'⟩ := pair
  exact storeObject_nonTcb_sameSchedContextBindings st st' oid (.endpoint ep)
    (fun _ => by simp) hObjInv hStore

open SeLe4n.Model.SystemState in
/-- D5: a `storeObject` rewriting a TCB whose `timeoutBudget` is preserved (`hBudgetEq`) frames
`timeoutBudgetFrame` — the rewritten slot pulls back to the pre-state TCB with the same budget,
every other slot is untouched. (Every IPC TCB store satisfies `hBudgetEq` by `rfl`: none writes
`timeoutBudget`.) -/
theorem storeObject_modifiedTcb_timeoutBudgetFrame
    (st st' : SystemState) (id : SeLe4n.ObjId) (origTcb newTcb : TCB)
    (hOrig : st.objects[id]? = some (.tcb origTcb))
    (hBudgetEq : newTcb.timeoutBudget = origTcb.timeoutBudget)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id (.tcb newTcb) st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  intro tid tcb' hTcb'
  by_cases hEq : tid.toObjId = id
  · rw [hEq, storeObject_objects_eq st st' id (.tcb newTcb) hObjInv hStore] at hTcb'
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb')
    exact ⟨origTcb, hEq ▸ hOrig, hBudgetEq.symm⟩
  · rw [storeObject_objects_ne st st' id tid.toObjId (.tcb newTcb) hEq hObjInv hStore] at hTcb'
    exact ⟨tcb', hTcb', rfl⟩

open SeLe4n.Model.SystemState in
/-- D5: a `storeObject` of a **non-TCB** object frames `timeoutBudgetFrame` — no TCB slot changes,
so every post-state TCB pulls back to the same pre-state TCB. -/
theorem storeObject_nonTcb_timeoutBudgetFrame
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hNewNonTcb : ∀ t, obj ≠ .tcb t)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  intro tid tcb' hTcb'
  by_cases hEq : tid.toObjId = id
  · rw [hEq, storeObject_objects_eq st st' id obj hObjInv hStore] at hTcb'
    exact absurd (Option.some.inj hTcb') (hNewNonTcb tcb')
  · rw [storeObject_objects_ne st st' id tid.toObjId obj hEq hObjInv hStore] at hTcb'
    exact ⟨tcb', hTcb', rfl⟩

open SeLe4n.Model.SystemState in
/-- D5: `storeTcbReceiveComplete` frames `timeoutBudgetFrame` (rewrites only ipcState/message). -/
theorem storeTcbReceiveComplete_timeoutBudgetFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    timeoutBudgetFrame st st' := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_timeoutBudgetFrame st st'' tid.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)
        (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

/-- `storeTcbReceiveComplete_timeoutBudgetFrame` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_timeoutBudgetFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    timeoutBudgetFrame st st' := by
  unfold storeTcbSignalBoundWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalBoundWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_timeoutBudgetFrame st st'' tid.toObjId tcb
        (TCB.signalBoundWoken badge tcb)
        (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- D5: `pair`-shaped endpoint-store frame for `timeoutBudgetFrame`. -/
theorem storeObject_endpoint_timeoutBudgetFrame'
    (st : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint) (pair : Unit × SystemState)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok pair) :
    timeoutBudgetFrame st pair.2 := by
  obtain ⟨⟨⟩, st'⟩ := pair
  exact storeObject_nonTcb_timeoutBudgetFrame st st' oid (.endpoint ep)
    (fun _ => by simp) hObjInv hStore

-- ============================================================================
-- D6: `donationOwnerFrame` store-op family (the forward SchedContext/owner half)
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- D6: a `storeObject` whose **old** slot is neither a SchedContext nor a TCB frames the
SchedContext/owner side forward. `storeObject` overwrites the key unconditionally, so the
only way the store could disturb a SchedContext witness (or an owner TCB witness) is by
landing on that very key — ruled out here because the old object at `id` is a notification /
endpoint / reply, disjoint in kind from both a SchedContext and a TCB. -/
theorem storeObject_oldNonScNonTcb_donationOwnerFrame
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hOldNonSc : ∀ sc, st.objects[id]? ≠ some (.schedContext sc))
    (hOldNonTcb : ∀ t, st.objects[id]? ≠ some (.tcb t))
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  constructor
  · intro scId sc hSc
    by_cases h : scId.toObjId = id
    · exact absurd (h ▸ hSc) (hOldNonSc sc)
    · rw [storeObject_objects_ne st st' id scId.toObjId obj h hObjInv hStore]; exact ⟨sc, hSc, rfl⟩
  · intro owner ownerTcb hOwner hU hR
    by_cases h : owner.toObjId = id
    · exact absurd (h ▸ hOwner) (hOldNonTcb ownerTcb)
    · exact ⟨ownerTcb,
        by rw [storeObject_objects_ne st st' id owner.toObjId obj h hObjInv hStore]; exact hOwner,
        hU, hR⟩

open SeLe4n.Model.SystemState in
/-- D6: a `storeObject` that rewrites a TCB **whose pre-state `ipcState` is not
`.blockedOnReply`** frames the SchedContext/owner side forward. The store cannot disturb a
SchedContext witness (the old slot is a TCB, kind-disjoint from a SchedContext), and it
cannot disturb an owner witness: an owner is `.blockedOnReply` in the pre-state, whereas the
rewritten thread is not, so the two keys differ. -/
theorem storeObject_modifiedTcb_donationOwnerFrame
    (st st' : SystemState) (id : SeLe4n.ObjId) (origTcb newTcb : TCB)
    (hOrig : st.objects[id]? = some (.tcb origTcb))
    (hPreNotReply : ∀ ep, origTcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id (.tcb newTcb) st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  constructor
  · intro scId sc hSc
    by_cases h : scId.toObjId = id
    · rw [h, hOrig] at hSc; simp at hSc
    · rw [storeObject_objects_ne st st' id scId.toObjId _ h hObjInv hStore]; exact ⟨sc, hSc, rfl⟩
  · intro owner ownerTcb hOwner hU hR
    obtain ⟨ep, hRR⟩ := hR
    by_cases h : owner.toObjId = id
    · rw [h, hOrig] at hOwner
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hOwner)
      exact absurd hRR (hPreNotReply ep)
    · exact ⟨ownerTcb,
        by rw [storeObject_objects_ne st st' id owner.toObjId _ h hObjInv hStore]; exact hOwner,
        hU, ⟨ep, hRR⟩⟩

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbIpcState_fromTcb` frames the owner side forward, given the rewritten
thread's pre-state is not `.blockedOnReply` (`hPreNotReply`). -/
theorem storeTcbIpcState_fromTcb_donationOwnerFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (hOrig : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hPreNotReply : ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState_fromTcb st tid tcb ipc = .ok st') :
    donationOwnerFrame st st' := by
  unfold storeTcbIpcState_fromTcb at hStep
  cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    exact storeObject_modifiedTcb_donationOwnerFrame st st'' tid.toObjId tcb
      (tcb.setIpcState ipc) hOrig hPreNotReply hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.5: the `storeTcbIpcStateAndMessage_fromTcb` twin of the frame above. -/
theorem storeTcbIpcStateAndMessage_fromTcb_donationOwnerFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (msg : Option IpcMessage)
    (hOrig : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hPreNotReply : ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage_fromTcb st tid tcb ipc msg = .ok st') :
    donationOwnerFrame st st' := by
  unfold storeTcbIpcStateAndMessage_fromTcb at hStep
  cases hSO : storeObject tid.toObjId
      (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    exact storeObject_modifiedTcb_donationOwnerFrame st st'' tid.toObjId tcb
      (TCB.setIpcState { tcb with pendingMessage := msg } ipc) hOrig hPreNotReply hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbIpcState` frames the owner side forward (pre-state not `.blockedOnReply`). -/
theorem storeTcbIpcState_donationOwnerFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hPreNotReply : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    donationOwnerFrame st st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_donationOwnerFrame st st'' tid.toObjId tcb
        (tcb.setIpcState ipc) hOrig (hPreNotReply tcb hOrig) hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbIpcStateAndMessage` frames the owner side forward (pre-state not
`.blockedOnReply`). -/
theorem storeTcbIpcStateAndMessage_donationOwnerFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hPreNotReply : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    donationOwnerFrame st st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_donationOwnerFrame st st'' tid.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg } ipc) hOrig (hPreNotReply tcb hOrig) hObjInv hSO

/-- `storeTcbIpcStateAndMessage_donationOwnerFrame` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_donationOwnerFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hPreNotReply : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    donationOwnerFrame st st' := by
  unfold storeTcbSignalWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_donationOwnerFrame st st'' tid.toObjId tcb
        (TCB.signalWoken badge tcb) hOrig (hPreNotReply tcb hOrig) hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D6: `storeTcbReceiveComplete` frames the owner side forward (it sets the rewritten thread
`.ready` — given that thread's pre-state is not `.blockedOnReply`, no owner witness is lost). -/
theorem storeTcbReceiveComplete_donationOwnerFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hPreNotReply : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    donationOwnerFrame st st' := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_donationOwnerFrame st st'' tid.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)
        hOrig (hPreNotReply tcb hOrig) hObjInv hSO

/-- `storeTcbReceiveComplete_donationOwnerFrame` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_donationOwnerFrame
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hPreNotReply : ∀ (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    donationOwnerFrame st st' := by
  unfold storeTcbSignalBoundWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalBoundWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOrig := lookupTcb_some_objects st tid tcb hL
      exact storeObject_modifiedTcb_donationOwnerFrame st st'' tid.toObjId tcb
        (TCB.signalBoundWoken badge tcb)
        hOrig (hPreNotReply tcb hOrig) hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D6: a `storeObject` that rewrites a TCB to a new value **preserving its `ipcState` and
`schedContextBinding`** frames the SchedContext/owner side forward *unconditionally* — even when
the rewritten thread is itself a `.blockedOnReply` owner, because the owner witness (binding +
`.blockedOnReply` state) survives the rewrite. This is the frame for queue-link rewrites
(`tcbWithQueueLinks`), which touch only the `queuePrev`/`queuePPrev`/`queueNext` fields. -/
theorem storeObject_modifiedTcbPreservingOwner_donationOwnerFrame
    (st st' : SystemState) (id : SeLe4n.ObjId) (origTcb newTcb : TCB)
    (hOrig : st.objects[id]? = some (.tcb origTcb))
    (hIpcEq : newTcb.ipcState = origTcb.ipcState)
    (hBindEq : newTcb.schedContextBinding = origTcb.schedContextBinding)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id (.tcb newTcb) st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  constructor
  · intro scId sc hSc
    by_cases h : scId.toObjId = id
    · rw [h, hOrig] at hSc; simp at hSc
    · rw [storeObject_objects_ne st st' id scId.toObjId _ h hObjInv hStore]; exact ⟨sc, hSc, rfl⟩
  · intro owner ownerTcb hOwner hU hR
    by_cases h : owner.toObjId = id
    · rw [h, hOrig] at hOwner
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hOwner)
      obtain ⟨ep, hRR⟩ := hR
      refine ⟨newTcb, by rw [h]; exact storeObject_objects_eq st st' id _ hObjInv hStore, ?_,
        ⟨ep, by rw [hIpcEq]; exact hRR⟩⟩
      rw [hBindEq]; exact hU
    · exact ⟨ownerTcb,
        by rw [storeObject_objects_ne st st' id owner.toObjId _ h hObjInv hStore]; exact hOwner,
        hU, hR⟩

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- D6: pair-shaped endpoint-store frame for `donationOwnerFrame`. The store overwrites the
endpoint at `oid` (old slot a `.endpoint`, kind-disjoint from a SchedContext and a TCB), so it
disturbs neither witness. -/
theorem storeObject_endpoint_donationOwnerFrame'
    (st : SystemState) (oid : SeLe4n.ObjId) (epOld : Endpoint) (obj : KernelObject)
    (pair : Unit × SystemState)
    (hOld : st.objects[oid]? = some (.endpoint epOld))
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid obj st = .ok pair) :
    donationOwnerFrame st pair.2 := by
  obtain ⟨⟨⟩, st'⟩ := pair
  exact storeObject_oldNonScNonTcb_donationOwnerFrame st st' oid obj
    (fun sc => by rw [hOld]; simp) (fun t => by rw [hOld]; simp) hObjInv hStore

-- ============================================================================
-- D5 `blockedThreadTimeoutConsistent` store-op frame family
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- D5: `storeTcbIpcState` frames `timeoutBudgetFrame` (the rewrite touches only `ipcState`). -/
theorem storeTcbIpcState_timeoutBudgetFrame
    (st st' : SystemState) (tid0 : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid0 ipc = .ok st') :
    timeoutBudgetFrame st st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hL : lookupTcb st tid0 with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid0.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_timeoutBudgetFrame st st'' tid0.toObjId tcb
        (tcb.setIpcState ipc) (lookupTcb_some_objects st tid0 tcb hL) rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D5: `storeTcbIpcState_fromTcb` frames `timeoutBudgetFrame`. -/
theorem storeTcbIpcState_fromTcb_timeoutBudgetFrame
    (st st' : SystemState) (tid0 : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (hOrig : st.objects[tid0.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState_fromTcb st tid0 tcb ipc = .ok st') :
    timeoutBudgetFrame st st' := by
  unfold storeTcbIpcState_fromTcb at hStep
  cases hSO : storeObject tid0.toObjId (.tcb (tcb.setIpcState ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    exact storeObject_modifiedTcb_timeoutBudgetFrame st st'' tid0.toObjId tcb
      (tcb.setIpcState ipc) hOrig rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.5: the `storeTcbIpcStateAndMessage_fromTcb` twin of the frame above. -/
theorem storeTcbIpcStateAndMessage_fromTcb_timeoutBudgetFrame
    (st st' : SystemState) (tid0 : SeLe4n.ThreadId) (tcb : TCB) (ipc : ThreadIpcState)
    (msg : Option IpcMessage)
    (hOrig : st.objects[tid0.toObjId]? = some (.tcb tcb))
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage_fromTcb st tid0 tcb ipc msg = .ok st') :
    timeoutBudgetFrame st st' := by
  unfold storeTcbIpcStateAndMessage_fromTcb at hStep
  cases hSO : storeObject tid0.toObjId
      (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
  | error e => simp [hSO] at hStep
  | ok p =>
    obtain ⟨_, st''⟩ := p
    simp only [hSO, Except.ok.injEq] at hStep
    subst hStep
    exact storeObject_modifiedTcb_timeoutBudgetFrame st st'' tid0.toObjId tcb
      (TCB.setIpcState { tcb with pendingMessage := msg } ipc) hOrig rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- D5: `storeTcbIpcStateAndMessage` frames `timeoutBudgetFrame`. -/
theorem storeTcbIpcStateAndMessage_timeoutBudgetFrame
    (st st' : SystemState) (tid0 : SeLe4n.ThreadId) (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid0 ipc msg = .ok st') :
    timeoutBudgetFrame st st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid0 with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid0.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_timeoutBudgetFrame st st'' tid0.toObjId tcb
        (TCB.setIpcState { tcb with pendingMessage := msg } ipc) (lookupTcb_some_objects st tid0 tcb hL) rfl hObjInv hSO

/-- `storeTcbIpcStateAndMessage_timeoutBudgetFrame` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_timeoutBudgetFrame
    (st st' : SystemState) (tid0 : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid0 badge = .ok st') :
    timeoutBudgetFrame st st' := by
  unfold storeTcbSignalWoken modifyTcb at hStep
  cases hL : lookupTcb st tid0 with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid0.toObjId (.tcb (TCB.signalWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_modifiedTcb_timeoutBudgetFrame st st'' tid0.toObjId tcb
        (TCB.signalWoken badge tcb) (lookupTcb_some_objects st tid0 tcb hL) rfl hObjInv hSO

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- D6: `endpointQueuePopHead` preserves every TCB's binding (it rewrites the endpoint
metadata and the popped/neighbour queue links — never a `schedContextBinding`). -/
theorem endpointQueuePopHead_sameSchedContextBindings
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (rTid : SeLe4n.ThreadId) (rTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (rTid, rTcb, st')) :
    sameSchedContextBindings st st' :=
  (endpointQueuePopHead_ringWrite hStep).sameSchedContextBindings hObjInv

open SeLe4n.Model.SystemState in
/-- D6: `endpointQueueEnqueue` preserves every TCB's binding (endpoint metadata + tail-link
rewrite only — never a `schedContextBinding`). -/
theorem endpointQueueEnqueue_sameSchedContextBindings
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    sameSchedContextBindings st st' :=
  (endpointQueueEnqueue_ringWrite hStep).sameSchedContextBindings hObjInv

open SeLe4n.Model.SystemState in
/-- D5: `endpointQueuePopHead` frames `timeoutBudgetFrame` (endpoint metadata + queue-link
rewrites only). -/
theorem endpointQueuePopHead_timeoutBudgetFrame
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (rTid : SeLe4n.ThreadId) (rTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (rTid, rTcb, st')) :
    timeoutBudgetFrame st st' :=
  (endpointQueuePopHead_ringWrite hStep).timeoutBudgetFrame hObjInv

open SeLe4n.Model.SystemState in
/-- D5: `endpointQueueEnqueue` frames `timeoutBudgetFrame` (endpoint metadata + tail-link rewrite
only). -/
theorem endpointQueueEnqueue_timeoutBudgetFrame
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    timeoutBudgetFrame st st' :=
  (endpointQueueEnqueue_ringWrite hStep).timeoutBudgetFrame hObjInv

open SeLe4n.Model.SystemState in
/-- D6: `endpointQueuePopHead` frames the SchedContext/owner side forward — it stores the
endpoint (non-Sc/non-TCB) and rewrites only queue-link fields (`storeTcbQueueLinks`), preserving
every TCB's `ipcState` and binding, hence every donation owner witness. -/
theorem endpointQueuePopHead_donationOwnerFrame
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (rTid : SeLe4n.ThreadId) (rTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (rTid, rTcb, st')) :
    donationOwnerFrame st st' :=
  (endpointQueuePopHead_ringWrite hStep).donationOwnerFrame hObjInv

open SeLe4n.Model.SystemState in
/-- D6: `endpointQueueEnqueue` frames the SchedContext/owner side forward — endpoint store +
tail/new-thread queue-link rewrites only, preserving every TCB's `ipcState` and binding. -/
theorem endpointQueueEnqueue_donationOwnerFrame
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    donationOwnerFrame st st' :=
  (endpointQueueEnqueue_ringWrite hStep).donationOwnerFrame hObjInv

open SeLe4n.Model.SystemState in
/-- D6: `linkReply` preserves every TCB's binding (it stores a `.reply` object — non-TCB). -/
theorem linkReply_sameSchedContextBindings
    (st st' : SystemState) (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkReply rid caller st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  unfold SystemState.linkReply at hStep
  cases hR : st.getReply? rid with
  | none => simp [hR] at hStep
  | some r =>
    simp only [hR] at hStep
    split at hStep
    · exact storeObject_nonTcb_sameSchedContextBindings st st' rid.toObjId _ (fun _ => by simp) hObjInv hStep
    · simp at hStep

open SeLe4n.Model.SystemState in
/-- D6: `linkCallerReply` preserves every TCB's binding (reply store + caller `replyObject`
write — never a `schedContextBinding`). -/
theorem linkCallerReply_sameSchedContextBindings
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hS1 := linkReply_sameSchedContextBindings st st1 rid caller hObjInv hLink
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact hS1.trans (storeObject_modifiedTcb_sameSchedContextBindings st1 st' caller.toObjId tcb
          { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } ((getTcb?_eq_some_iff st1 caller tcb).mp hT) rfl hObjInv1 hStep)
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- D6: `linkServerStashedReply` preserves every TCB's binding (`linkCallerReply` + the
server stash-clear store — never a `schedContextBinding`). -/
theorem linkServerStashedReply_sameSchedContextBindings
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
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
      have hS1 := linkCallerReply_sameSchedContextBindings st st1 caller rid hObjInv hLink
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, rfl⟩ := hStep; exact hS1
      | some sTcb =>
        simp only [hT] at hStep
        exact hS1.trans (storeObject_modifiedTcb_sameSchedContextBindings st1 st' server.toObjId sTcb
          { sTcb with pendingReceiveReplyCode := 0 } ((getTcb?_eq_some_iff st1 server sTcb).mp hT) rfl hObjInv1 hStep)

open SeLe4n.Model.SystemState in
/-- D5: `linkReply` frames `timeoutBudgetFrame` (stores a `.reply` object — non-TCB). -/
theorem linkReply_timeoutBudgetFrame
    (st st' : SystemState) (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkReply rid caller st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  unfold SystemState.linkReply at hStep
  cases hR : st.getReply? rid with
  | none => simp [hR] at hStep
  | some r =>
    simp only [hR] at hStep
    split at hStep
    · exact storeObject_nonTcb_timeoutBudgetFrame st st' rid.toObjId _ (fun _ => by simp) hObjInv hStep
    · simp at hStep

open SeLe4n.Model.SystemState in
/-- D5: `linkCallerReply` frames `timeoutBudgetFrame` (reply store + caller `replyObject` write). -/
theorem linkCallerReply_timeoutBudgetFrame
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hS1 := linkReply_timeoutBudgetFrame st st1 rid caller hObjInv hLink
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact hS1.trans (storeObject_modifiedTcb_timeoutBudgetFrame st1 st' caller.toObjId tcb
          { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } ((getTcb?_eq_some_iff st1 caller tcb).mp hT) rfl hObjInv1 hStep)
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- D5: `linkServerStashedReply` frames `timeoutBudgetFrame` (`linkCallerReply` + the server
stash-clear store). -/
theorem linkServerStashedReply_timeoutBudgetFrame
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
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
      have hS1 := linkCallerReply_timeoutBudgetFrame st st1 caller rid hObjInv hLink
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, rfl⟩ := hStep; exact hS1
      | some sTcb =>
        simp only [hT] at hStep
        exact hS1.trans (storeObject_modifiedTcb_timeoutBudgetFrame st1 st' server.toObjId sTcb
          { sTcb with pendingReceiveReplyCode := 0 } ((getTcb?_eq_some_iff st1 server sTcb).mp hT) rfl hObjInv1 hStep)

open SeLe4n.Model.SystemState in
/-- D5: `cleanupPreReceiveDonation` frames `timeoutBudgetFrame` — the donation-return rebinds two
TCBs' `schedContextBinding` and the SchedContext's `boundThread`, never a `timeoutBudget`; the
no-donation branches leave the state unchanged. -/
theorem cleanupPreReceiveDonation_timeoutBudgetFrame
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) :
    timeoutBudgetFrame st (cleanupPreReceiveDonation st receiver) := by
  refine cleanupPreReceiveDonation_elimFrame (P := fun s => timeoutBudgetFrame st s) hObjInv
    (timeoutBudgetFrame.refl st) fun st' hF => ?_
  intro tid tcb' hTcb'
  obtain ⟨tcb, hPre, _, _, rfl⟩ := hF.tcbBack tid.toObjId tcb' hTcb'
  exact ⟨tcb, hPre, rfl⟩
open SeLe4n.Model.SystemState in
/-- D6: `linkReply` frames the SchedContext/owner side forward — it stores only the `.reply`
object at `rid` (non-Sc/non-TCB), disturbing neither witness. -/
theorem linkReply_donationOwnerFrame
    (st st' : SystemState) (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkReply rid caller st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  unfold SystemState.linkReply at hStep
  cases hR : st.getReply? rid with
  | none => simp [hR] at hStep
  | some r =>
    simp only [hR] at hStep
    have hOld : st.objects[rid.toObjId]? = some (.reply r) := (getReply?_eq_some_iff st rid r).mp hR
    split at hStep
    · exact storeObject_oldNonScNonTcb_donationOwnerFrame st st' rid.toObjId _
        (fun sc => by rw [hOld]; simp) (fun t => by rw [hOld]; simp) hObjInv hStep
    · simp at hStep

open SeLe4n.Model.SystemState in
/-- D6: `linkCallerReply` frames the owner side forward — `linkReply` (reply store) + the caller
`replyObject` write, which preserves `ipcState`/binding (so even a `.blockedOnReply` owner survives). -/
theorem linkCallerReply_donationOwnerFrame
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hF1 := linkReply_donationOwnerFrame st st1 rid caller hObjInv hLink
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact hF1.trans (storeObject_modifiedTcbPreservingOwner_donationOwnerFrame st1 st' caller.toObjId tcb
          { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } ((getTcb?_eq_some_iff st1 caller tcb).mp hT) rfl rfl hObjInv1 hStep)
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- D6: `linkServerStashedReply` frames the owner side forward — `linkCallerReply` + the server
stash-clear write, which preserves `ipcState`/binding. -/
theorem linkServerStashedReply_donationOwnerFrame
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    donationOwnerFrame st st' := by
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
      have hF1 := linkCallerReply_donationOwnerFrame st st1 caller rid hObjInv hLink
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, rfl⟩ := hStep; exact hF1
      | some sTcb =>
        simp only [hT] at hStep
        exact hF1.trans (storeObject_modifiedTcbPreservingOwner_donationOwnerFrame st1 st' server.toObjId sTcb
          { sTcb with pendingReceiveReplyCode := 0 } ((getTcb?_eq_some_iff st1 server sTcb).mp hT) rfl rfl hObjInv1 hStep)

open SeLe4n.Model.SystemState in
/-- D6: `consumeReply` preserves every TCB's binding (it stores only the `.reply` object — clearing
its `caller` — or no-ops). -/
theorem consumeReply_sameSchedContextBindings
    (st st' : SystemState) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeReply rid st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  unfold consumeReply at hStep
  cases hR : st.getReply? rid with
  | none =>
    simp only [hR, Except.ok.injEq, Prod.mk.injEq] at hStep
    obtain ⟨_, rfl⟩ := hStep; exact sameSchedContextBindings.refl st
  | some r =>
    simp only [hR] at hStep
    exact storeObject_nonTcb_sameSchedContextBindings st st' rid.toObjId _ (fun _ => by simp) hObjInv hStep

open SeLe4n.Model.SystemState in
/-- D6: `consumeCallerReply` preserves every TCB's binding (`consumeReply` + the caller
`replyObject := none` write — never a `schedContextBinding`). -/
theorem consumeCallerReply_sameSchedContextBindings
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hS1 := consumeReply_sameSchedContextBindings st st1 rid hObjInv hCons
    have hObjInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, rfl⟩ := hStep; exact hS1
    | some tcb =>
      simp only [hT] at hStep
      exact hS1.trans (storeObject_modifiedTcb_sameSchedContextBindings st1 st' caller.toObjId tcb
        { tcb with replyObjectCode := 0 } ((getTcb?_eq_some_iff st1 caller tcb).mp hT) rfl hObjInv1 hStep)

/-- D6: `ipcUnwrapCaps` preserves every TCB's binding — it only writes CNode caps, leaving
every TCB slot byte-identical (`ipcUnwrapCaps_tcb_backward` pulls each post-state TCB back to
the *same* pre-state TCB). -/
theorem ipcUnwrapCaps_sameSchedContextBindings
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    sameSchedContextBindings st st' :=
  fun y tcY hY => ((ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
    st st' summary y.toObjId tcY hObjInv hStep hY).elim fun t0 ⟨h0, hw⟩ => ⟨t0, h0, TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) rfl⟩)

open SeLe4n.Model.SystemState in
/-- `ipcUnwrapCaps` keeps every slot's notification-binding codes: it writes the
receive slot's CNode only, and a thread's derivation links at most. -/
theorem ipcUnwrapCaps_sameNotificationBindings
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    sameNotificationBindings st st' := by
  apply sameNotificationBindings.of_map_bindingCodes
  intro k
  rcases ipcUnwrapCaps_object_cases caps endpointId rtcb slot? st st' summary k hObjInv hStep
    with h | ⟨_, -, -, ⟨cn, hc⟩, ⟨cn', hc'⟩⟩
  · exact h.bindingCodes
  · rw [hc', hc]; rfl
open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the removal's frame — the splice's composed with the
consume's. -/
theorem removeCallerReplyFrame_sameSchedContextBindings
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  rw [removeCallerReplyFrame_eq] at hStep
  exact (sameSchedContextBindings.trans (cutReplyFrameOutOrSelf_sameSchedContextBindings st rid hObjInv)
    (consumeCallerReply_sameSchedContextBindings _ st' caller rid
      (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv) hStep))

open SeLe4n.Model.SystemState in
/-- D5: `ipcUnwrapCaps` frames `timeoutBudgetFrame` — it writes only CNode caps at the receive slot's CNode,
so every TCB object survives byte-identical (`ipcUnwrapCaps_tcb_backward`). -/
theorem ipcUnwrapCaps_timeoutBudgetFrame
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    timeoutBudgetFrame st st' :=
  fun y tcY hY => ((ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
    st st' summary y.toObjId tcY hObjInv hStep hY).elim fun t0 ⟨h0, hw⟩ => ⟨t0, h0, TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) rfl⟩)

open SeLe4n.Model.SystemState in
/-- D6: `ipcUnwrapCaps` frames the SchedContext/owner side forward — it writes only CNode caps
at the receive slot's CNode, so every SchedContext object (`ipcUnwrapCaps_preserves_schedContext_objects`)
and every TCB object (`ipcUnwrapCaps_preserves_tcb_objects`) survives byte-identical. -/
theorem ipcUnwrapCaps_donationOwnerFrame
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    donationOwnerFrame st st' :=
  ⟨fun scId sc hSc => ⟨sc, ipcUnwrapCaps_preserves_schedContext_objects caps endpointId
     rtcb slot? st st' summary scId.toObjId sc hSc hObjInv hStep, rfl⟩,
   fun owner ownerTcb hOwner hU hR =>
     let ⟨t1, h1, hw⟩ := ipcUnwrapCaps_preserves_tcb_objects caps endpointId rtcb slot?
       st st' summary owner.toObjId ownerTcb hOwner hObjInv hStep
     ⟨t1, h1, TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) hU,
       TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) hR⟩⟩

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.12 Cut C1 (register row 55)**: a receive that succeeds found an
endpoint — the presence fact the two frames below branch on, read off the operation's
own refusal arms rather than assumed. -/
theorem endpointReceiveDual_ok_getEndpoint?
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver senderId : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    ∃ ep, st.getEndpoint? endpointId = some ep := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep => exact ⟨ep, (getEndpoint?_eq_some_iff st endpointId ep).mpr hObj⟩

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.12 Cut C1 (register row 55): the receive leg's binding frame, on the
rendezvous path.**

Extracted from `endpointReceiveDual_preserves_donationBudgetTransfer` and
`endpointReceiveDual_preserves_donationOwnerUnique`, each of which inlined this whole
composition — a de-duplication, and the evidence the frame was missing rather than
merely unnamed.  The rendezvous is a queue pop, two `ipcState` / `pendingMessage`
stores and, on a `Call`, a reply link (on a plain `Send`, an `ensureRunnable`, which
writes no object); every step is one of the per-primitive frames above, chained by
`sameSchedContextBindings.trans`.  What consumes it besides those two is the
`.receive` arm's replenish segment, which reads `callDonationSchedContext?` on the
pre-state and needs its answer transported to the state the donation runs on
(`callDonationSchedContext?_none_of_sameSchedContextBindings`); the cross-core leg the
live arm runs has its own copy of this frame in `IPC/CrossCore/EndpointReply.lean`,
composed from the same primitives. -/
theorem endpointReceiveDual_sameSchedContextBindings_of_rendezvous
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver senderId : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (ep : Endpoint) (sender : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hEp : st.getEndpoint? endpointId = some ep) (hHead : ep.sendHead = some sender)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    sameSchedContextBindings st st' := by
  have hObj : st.objects[endpointId]? = some (.endpoint ep) :=
    (getEndpoint?_eq_some_iff st endpointId ep).mp hEp
  unfold endpointReceiveDual SystemState.getObject? at hStep
  simp only [hObj, hHead] at hStep
  cases hPop : endpointQueuePopHead endpointId false st with
  | error e => simp [hPop] at hStep
  | ok pair =>
    simp only [hPop] at hStep
    have hObjInvPop : pair.2.2.objects.invExt :=
      endpointQueuePopHead_preserves_objects_invExt endpointId false st pair.2.2 pair.1 pair.2.1
        hObjInv hPop
    have hS1 : sameSchedContextBindings st pair.2.2 :=
      endpointQueuePopHead_sameSchedContextBindings endpointId false st pair.2.2 pair.1 pair.2.1
        hObjInv hPop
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
          have hObjInvMsg : st2.objects.invExt :=
            storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none
              hObjInvPop hMsg
          have hS2 : sameSchedContextBindings st st2 :=
            hS1.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings pair.2.2 st2 pair.1
              .ready none hObjInvPop hMsg)
          have hObjInvEns : (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)).objects.invExt := by
            exact SystemState.updateTcb_preserves_objects_invExt st2 pair.1 ((TCB.inactiveAfterCall true))
                      (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)
          have hS3 : sameSchedContextBindings st (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) :=
            hS2.trans (sameSchedContextBindings.of_updateTcb pair.1 ((TCB.inactiveAfterCall true)) (fun _ => rfl) hObjInvMsg)
          revert hStep
          cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready _ with
          | ok st4 =>
            exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
              hS3.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings
                (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) st4 receiver .ready _ hObjInvEns hPend)
          | error _ => simp
      rw [ite_eq_left hLk] at hStep
      cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1
          (.blockedOnReply endpointId) none with
      | error e => simp [hMsg] at hStep
      | ok st2 =>
        simp only [hMsg] at hStep
        have hObjInvMsg : st2.objects.invExt :=
          storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none
            hObjInvPop hMsg
        have hS2 : sameSchedContextBindings st st2 :=
          hS1.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings pair.2.2 st2 pair.1
            (.blockedOnReply endpointId) none hObjInvPop hMsg)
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
            have hS3 : sameSchedContextBindings st stLinked :=
              hS2.trans (linkCallerReply_sameSchedContextBindings st2 stLinked pair.1 rid
                hObjInvMsg hLink)
            revert hStep
            cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready _ with
            | ok st4 =>
              exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                hS3.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings stLinked st4
                  receiver .ready _ hObjInvLink hPend)
            | error _ => simp
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnReply _ =>
      simp only [hSenderIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
      | error e => simp [hMsg] at hStep
      | ok st2 =>
        simp only [hMsg] at hStep
        have hObjInvMsg : st2.objects.invExt :=
          storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none
            hObjInvPop hMsg
        have hS2 : sameSchedContextBindings st st2 :=
          hS1.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings pair.2.2 st2 pair.1
            .ready none hObjInvPop hMsg)
        have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := by
          exact ensureRunnable_objects_invExt _ _ (by assumption)
        have hS3 : sameSchedContextBindings st (ensureRunnable st2 pair.1) :=
          hS2.trans (sameSchedContextBindings.of_objectsAgreeOffRunLinks
            (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
        revert hStep
        cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready _ with
        | ok st4 =>
          exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
            hS3.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings
              (ensureRunnable st2 pair.1) st4 receiver .ready _ hObjInvEns hPend)
        | error _ => simp

open SeLe4n.Model.SystemState in
/-- The receive's rendezvous leg is a `kindPreservingWrite`. -/
theorem endpointReceiveDual_kindPreservingWrite_of_rendezvous
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver senderId : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (ep : Endpoint) (sender : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hEp : st.getEndpoint? endpointId = some ep) (hHead : ep.sendHead = some sender)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    kindPreservingWrite st st' := by
  have hObj : st.objects[endpointId]? = some (.endpoint ep) :=
    (getEndpoint?_eq_some_iff st endpointId ep).mp hEp
  unfold endpointReceiveDual SystemState.getObject? at hStep
  simp only [hObj, hHead] at hStep
  cases hPop : endpointQueuePopHead endpointId false st with
  | error e => simp [hPop] at hStep
  | ok pair =>
    simp only [hPop] at hStep
    have hObjInvPop : pair.2.2.objects.invExt :=
      endpointQueuePopHead_preserves_objects_invExt endpointId false st pair.2.2 pair.1 pair.2.1
        hObjInv hPop
    have hS1 : kindPreservingWrite st pair.2.2 :=
      endpointQueuePopHead_kindPreservingWrite hObjInv hPop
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
          have hObjInvMsg : st2.objects.invExt :=
            storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none
              hObjInvPop hMsg
          have hS2 : kindPreservingWrite st st2 :=
            hS1.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvPop hMsg)
          have hObjInvEns : (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)).objects.invExt := by
            exact SystemState.updateTcb_preserves_objects_invExt st2 pair.1 ((TCB.inactiveAfterCall true))
                      (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)
          have hS3 : kindPreservingWrite st (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) :=
            hS2.trans (SystemState.updateTcb_kindPreservingWrite st2 pair.1 _ hObjInvMsg)
          revert hStep
          cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready _ with
          | ok st4 =>
            exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
              hS3.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvEns hPend)
          | error _ => simp
      rw [ite_eq_left hLk] at hStep
      cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1
          (.blockedOnReply endpointId) none with
      | error e => simp [hMsg] at hStep
      | ok st2 =>
        simp only [hMsg] at hStep
        have hObjInvMsg : st2.objects.invExt :=
          storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none
            hObjInvPop hMsg
        have hS2 : kindPreservingWrite st st2 :=
          hS1.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvPop hMsg)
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
            have hS3 : kindPreservingWrite st stLinked :=
              hS2.trans (SystemState.linkCallerReply_kindPreservingWrite st2 stLinked pair.1 rid hObjInvMsg hLink)
            revert hStep
            cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready _ with
            | ok st4 =>
              exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                (hS3.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvLink hPend))
            | error _ => simp
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnReply _ =>
      simp only [hSenderIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
      | error e => simp [hMsg] at hStep
      | ok st2 =>
        simp only [hMsg] at hStep
        have hObjInvMsg : st2.objects.invExt :=
          storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none
            hObjInvPop hMsg
        have hS2 : kindPreservingWrite st st2 :=
          hS1.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvPop hMsg)
        have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := by
          exact ensureRunnable_objects_invExt _ _ (by assumption)
        have hS3 : kindPreservingWrite st (ensureRunnable st2 pair.1) :=
          hS2.trans ((ensureRunnable_kindPreservingWrite st2 pair.1))
        revert hStep
        cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready _ with
        | ok st4 =>
          exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
            hS3.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvEns hPend)
        | error _ => simp

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.12 Cut C1 (register row 55): the receive leg's binding frame, on the
block path — stated from the state the pre-receive cleanup leaves.**

The block path is not a binding frame from the pre-state: it begins with
`cleanupPreReceiveDonationChecked`, which *returns* the receiver's own donation and so
rewrites bindings.  Everything after it — the enqueue, the `.blockedOnReceive` store,
the server-first stash and the run-queue removal — writes none, so the leg frames the
cleaned state, and a consumer composes whatever the cleanup preserves
(`cleanupPreReceiveDonation_preserves_donationBudgetTransfer`,
`cleanupPreReceiveDonation_preserves_donationOwnerUnique`) with this. -/
theorem endpointReceiveDual_sameSchedContextBindings_of_blocked
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver senderId : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hEp : st.getEndpoint? endpointId = some ep) (hHead : ep.sendHead = none)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    sameSchedContextBindings (cleanupPreReceiveDonation st receiver) st' := by
  have hObj : st.objects[endpointId]? = some (.endpoint ep) :=
    (getEndpoint?_eq_some_iff st endpointId ep).mp hEp
  unfold endpointReceiveDual SystemState.getObject? at hStep
  simp only [hObj, hHead] at hStep
  cases hChecked : cleanupPreReceiveDonationChecked st receiver with
  | error _ => simp [hChecked] at hStep
  | ok stClean =>
    have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
      (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
    simp only [hChecked] at hStep
    rw [hBridge] at hStep
    have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
    cases hEnq : endpointQueueEnqueue endpointId true receiver
        (cleanupPreReceiveDonation st receiver) with
    | error e => simp [hEnq] at hStep
    | ok st1 =>
      simp only [hEnq] at hStep
      have hObjInvEnq : st1.objects.invExt :=
        endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver
          (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
      have hS1 : sameSchedContextBindings (cleanupPreReceiveDonation st receiver) st1 :=
        endpointQueueEnqueue_sameSchedContextBindings endpointId true receiver
          (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
      cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
      | error e => simp [hIpc] at hStep
      | ok st2 =>
        simp only [hIpc] at hStep
        have hObjInv2 : st2.objects.invExt :=
          storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnq hIpc
        have hS2 : sameSchedContextBindings (cleanupPreReceiveDonation st receiver) st2 :=
          hS1.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings st1 st2 receiver _ none
            hObjInvEnq hIpc)
        cases hGetR : st2.getTcb? receiver with
        | none =>
          simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, hEq⟩ := hStep; subst hEq
          exact hS2.trans (sameSchedContextBindings.of_objectsAgreeOffRunLinks
            (removeRunnable_objectsAgreeOffRunLinks st2 receiver))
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
            have hRecvObj : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
              (getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
            have hRecvObjR := (SystemState.recordReplyStasher_getElem?_tcb_iff st2
              (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2).mpr hRecvObj
            have hS3 : sameSchedContextBindings (cleanupPreReceiveDonation st receiver) stStashed :=
              hS2.trans ((recordReplyStasher_sameSchedContextBindings hObjInv2).trans
                (storeObject_modifiedTcb_sameSchedContextBindings _ stStashed
                receiver.toObjId rTcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId } hRecvObjR rfl
                hObjInv2r hStash))
            exact hS3.trans (sameSchedContextBindings.of_objectsAgreeOffRunLinks
              (removeRunnable_objectsAgreeOffRunLinks stStashed receiver))

open SeLe4n.Model.SystemState in
/-- The receive's block leg is a `kindPreservingWrite` from the state the pre-receive
cleanup leaves. -/
theorem endpointReceiveDual_kindPreservingWrite_of_blocked
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver senderId : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hEp : st.getEndpoint? endpointId = some ep) (hHead : ep.sendHead = none)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    kindPreservingWrite (cleanupPreReceiveDonation st receiver) st' := by
  have hObj : st.objects[endpointId]? = some (.endpoint ep) :=
    (getEndpoint?_eq_some_iff st endpointId ep).mp hEp
  unfold endpointReceiveDual SystemState.getObject? at hStep
  simp only [hObj, hHead] at hStep
  cases hChecked : cleanupPreReceiveDonationChecked st receiver with
  | error _ => simp [hChecked] at hStep
  | ok stClean =>
    have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
      (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
    simp only [hChecked] at hStep
    rw [hBridge] at hStep
    have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
    cases hEnq : endpointQueueEnqueue endpointId true receiver
        (cleanupPreReceiveDonation st receiver) with
    | error e => simp [hEnq] at hStep
    | ok st1 =>
      simp only [hEnq] at hStep
      have hObjInvEnq : st1.objects.invExt :=
        endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver
          (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
      have hS1 : kindPreservingWrite (cleanupPreReceiveDonation st receiver) st1 :=
        endpointQueueEnqueue_kindPreservingWrite hObjInvClean hEnq
      cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
      | error e => simp [hIpc] at hStep
      | ok st2 =>
        simp only [hIpc] at hStep
        have hObjInv2 : st2.objects.invExt :=
          storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnq hIpc
        have hS2 : kindPreservingWrite (cleanupPreReceiveDonation st receiver) st2 :=
          hS1.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvEnq hIpc)
        cases hGetR : st2.getTcb? receiver with
        | none =>
          simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, hEq⟩ := hStep; subst hEq
          exact hS2.trans ((removeRunnable_kindPreservingWrite st2 receiver))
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
            have hRecvObj : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
              (getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
            have hRecvObjR := (SystemState.recordReplyStasher_getElem?_tcb_iff st2
              (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2).mpr hRecvObj
            have hS3 : kindPreservingWrite (cleanupPreReceiveDonation st receiver) stStashed :=
              hS2.trans ((SystemState.recordReplyStasher_kindPreservingWrite st2 _ receiver
                hObjInv2).trans
                (storeObject_kindPreservingWrite hObjInv2r hStash hRecvObjR rfl
                  (by simp [KernelObject.objectType])))
            exact hS3.trans ((removeRunnable_kindPreservingWrite stStashed receiver))

open SeLe4n.Model.SystemState in
/-- **`endpointReceiveDual` is a `kindPreservingWrite`**: the rendezvous leg is one,
and the block leg is one from the cleanup's state, which is itself one
(`cleanupPreReceiveDonation_kindPreservingWrite`). -/
theorem endpointReceiveDual_kindPreservingWrite
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver senderId : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    kindPreservingWrite st st' := by
  have hStep' := hStep
  unfold endpointReceiveDual SystemState.getObject? at hStep'
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep'
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep'
    | endpoint ep =>
      have hEp : st.getEndpoint? endpointId = some ep :=
        (getEndpoint?_eq_some_iff st endpointId ep).mpr hObj
      cases hHead : ep.sendHead with
      | some sender =>
        exact endpointReceiveDual_kindPreservingWrite_of_rendezvous st st' endpointId receiver
          senderId replyId ep sender hObjInv hEp hHead hStep
      | none =>
        exact (cleanupPreReceiveDonation_kindPreservingWrite st receiver hObjInv).trans
          (endpointReceiveDual_kindPreservingWrite_of_blocked st st' endpointId receiver senderId
            replyId ep hObjInv hEp hHead hStep)
open SeLe4n.Model.SystemState in
/-- D6: `endpointReceiveDual` preserves `donationBudgetTransfer`.  The rendezvous path
is a binding frame (`endpointReceiveDual_sameSchedContextBindings_of_rendezvous`); the
block path begins with `cleanupPreReceiveDonation`, which preserves the conjunct via
the donation return, and is a binding frame from there
(`endpointReceiveDual_sameSchedContextBindings_of_blocked`).  **WS-RR RR8.12 Cut C1**:
both frames were inlined here, and again in `…_donationOwnerUnique`, until
`v0.35.160`. -/
theorem endpointReceiveDual_preserves_donationBudgetTransfer
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : donationBudgetTransfer st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    donationBudgetTransfer st' := by
  obtain ⟨ep, hEp⟩ :=
    endpointReceiveDual_ok_getEndpoint? st st' endpointId receiver senderId replyId hStep
  cases hHead : ep.sendHead with
  | some sender =>
    exact donationBudgetTransfer_of_sameSchedContextBindings
      (endpointReceiveDual_sameSchedContextBindings_of_rendezvous st st' endpointId receiver
        senderId replyId ep sender hObjInv hEp hHead hStep) hInv
  | none =>
    exact donationBudgetTransfer_of_sameSchedContextBindings
      (endpointReceiveDual_sameSchedContextBindings_of_blocked st st' endpointId receiver
        senderId replyId ep hObjInv hEp hHead hStep)
      (cleanupPreReceiveDonation_preserves_donationBudgetTransfer st receiver hObjInv hInv)

open SeLe4n.Model.SystemState in
/-- D6: `endpointReceiveDual` preserves `donationOwnerUnique` — the rendezvous path is
`sameSchedContextBindings`-clean, the blocking path runs `cleanupPreReceiveDonation` (which only
*removes* a donation) and is `sameSchedContextBindings`-clean from there, so post-state
donations inject backward into pre-state donations.  Mirror of
`endpointReceiveDual_preserves_donationBudgetTransfer`, over the same two frames. -/
theorem endpointReceiveDual_preserves_donationOwnerUnique
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : donationOwnerUnique st)
    (hObjInv : st.objects.invExt)
    -- WS-OD OD4.4: the no-sender arm's pre-receive cleanup pops the receiver's
    -- donation, and at reply-stack depth ≥ 2 that pop hands the context to the
    -- outer caller the stack names.  This is what says that thread is a proper
    -- waiting donor nobody else owns; vacuous on every state whose context heads
    -- no stack.
    (hStackValid : cleanupDonationStackValid st receiver)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    donationOwnerUnique st' := by
  obtain ⟨ep, hEp⟩ :=
    endpointReceiveDual_ok_getEndpoint? st st' endpointId receiver senderId replyId hStep
  cases hHead : ep.sendHead with
  | some sender =>
    exact donationOwnerUnique_of_sameSchedContextBindings
      (endpointReceiveDual_sameSchedContextBindings_of_rendezvous st st' endpointId receiver
        senderId replyId ep sender hObjInv hEp hHead hStep) hInv
  | none =>
    exact donationOwnerUnique_of_sameSchedContextBindings
      (endpointReceiveDual_sameSchedContextBindings_of_blocked st st' endpointId receiver
        senderId replyId ep hObjInv hEp hHead hStep)
      (cleanupPreReceiveDonation_preserves_donationOwnerUnique st receiver hObjInv hStackValid
        hInv)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D6: `endpointReceiveDual` preserves `donationOwnerValid`.

Rendezvous (sendQ head present): pop the sender + set it `.blockedOnReply` (Call leg) or
`.ready` (Send leg) + complete the receiver `.ready`. Both rewritten threads are framed by
`donationOwnerFrame`: the sender is the sendQ **head**, hence `.blockedOnSend`/`.blockedOnCall`
by `hQHBC` (never a `.blockedOnReply` owner), and the running `receiver` is `.ready`
(`hReceiverReady`) — so it is neither the dequeued sender (ruling out the Call-leg corner where
the receiver-store would overwrite a just-set `.blockedOnReply`) nor a pre-existing owner.

Blocking (no sender): `cleanupPreReceiveDonation` returns the receiver's *own* donation — handled
by `cleanupPreReceiveDonation_preserves_donationOwnerValid` (needs `donationOwnerUnique`) — then
enqueue + block `.blockedOnReceive` + optional stash, all `donationOwnerFrame` steps. -/
theorem endpointReceiveDual_preserves_donationOwnerValid
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : donationOwnerValid st)
    (hUnique : donationOwnerUnique st)
    -- WS-OD OD4.4: see `endpointReceiveDual_preserves_donationOwnerUnique`.
    (hStackValid : cleanupDonationStackValid st receiver)
    (hQHBC : queueHeadBlockedConsistent st)
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    donationOwnerValid st' := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.sendHead with
      | some _ =>
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hHead, hPop] at hStep
        | ok pair =>
          simp only [hHead, hPop] at hStep
          have hObjInvPop : pair.2.2.objects.invExt :=
            endpointQueuePopHead_preserves_objects_invExt endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop
          have hHeadObj : st.objects[pair.1.toObjId]? = some (.tcb pair.2.1) :=
            endpointQueuePopHead_returns_pre_tcb endpointId false st ep pair.1 pair.2.1 pair.2.2 hObj hPop
          have hHeadEq : ep.sendHead = some pair.1 := by
            exact endpointQueuePopHead_returns_head endpointId false st ep pair.1 pair.2.2 hObj hPop
          have hHeadBlk := (hQHBC endpointId ep pair.1 pair.2.1 hObj hHeadObj).2 hHeadEq
          -- The sender (`pair.1`) is the sendQ head, hence `.blockedOnSend`/`.blockedOnCall`,
          -- never `.blockedOnReply` — so the sender-store frames the owner side.
          have hSenderNotReplyPop : ∀ (tcb : TCB), pair.2.2.objects[pair.1.toObjId]? = some (.tcb tcb) →
              ∀ ep', tcb.ipcState ≠ .blockedOnReply ep' := by
            intro tcb hTcb ep'
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st
              pair.2.2 pair.1 pair.1 tcb hObjInv hPop hTcb
            rw [hHeadObj] at hTcb0; obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb0)
            intro hc
            rcases hHeadBlk with hb | hb <;> · rw [hIpc0, hc] at hb; cases hb
          have hD1 := donationOwnerValid_of_frames
            (endpointQueuePopHead_sameSchedContextBindings endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop)
            (endpointQueuePopHead_donationOwnerFrame endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop) hInv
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
                have hObjInvMsg : st2.objects.invExt :=
                  storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
                have hD2 := donationOwnerValid_of_frames
                  (storeTcbIpcStateAndMessage_sameSchedContextBindings pair.2.2 st2 pair.1 .ready none hObjInvPop hMsg)
                  (storeTcbIpcStateAndMessage_donationOwnerFrame pair.2.2 st2 pair.1 .ready none hSenderNotReplyPop hObjInvPop hMsg) hD1
                have hObjInvEns : (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)).objects.invExt := SystemState.updateTcb_preserves_objects_invExt st2 pair.1 ((TCB.inactiveAfterCall true))
                      (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)
                have hD3 := donationOwnerValid_of_frames
                  (sameSchedContextBindings.of_updateTcb pair.1 ((TCB.inactiveAfterCall true)) (fun _ => rfl) hObjInvMsg)
                  (donationOwnerFrame.of_readViewAgreement
                    (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true hObjInvMsg)) hD2
                revert hStep
                cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready _ with
                | ok st4 =>
                  intro h
                  obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                  refine donationOwnerValid_of_frames
                    (storeTcbIpcStateAndMessage_sameSchedContextBindings (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) st4 receiver .ready _ hObjInvEns hPend)
                    (storeTcbIpcStateAndMessage_donationOwnerFrame (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) st4 receiver .ready _ ?_ hObjInvEns hPend) hD3
                  intro tcb hTcb ep'
                  run_links_back (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)) at tcb hTcb
                  have hTcbEns : st2.objects[receiver.toObjId]? = some (.tcb tcb) := hTcb
                  by_cases hRS : receiver = pair.1
                  · -- receiver = dequeued sender: the sender-store left it `.ready`.
                    have hReadyVal : tcb.ipcState = .ready :=
                      storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1 .ready none hObjInvPop hMsg tcb (hRS ▸ hTcbEns)
                    intro hc; rw [hReadyVal] at hc; cases hc
                  · intro hc
                    have hNeObj : receiver.toObjId ≠ pair.1.toObjId :=
                      fun h => hRS (ThreadId.toObjId_injective receiver pair.1 h)
                    have hTcbPop : pair.2.2.objects[receiver.toObjId]? = some (.tcb tcb) := by
                      rwa [storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ none receiver.toObjId hNeObj hObjInvPop hMsg] at hTcbEns
                    obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st pair.2.2 pair.1 receiver tcb hObjInv hPop hTcbPop
                    have hReady := hReceiverReady tcb0 hTcb0
                    rw [hReady, hc] at hIpc0; cases hIpc0
                | error _ => simp
            rw [ite_eq_left hLk] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 (.blockedOnReply endpointId) none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hD2 := donationOwnerValid_of_frames
                (storeTcbIpcStateAndMessage_sameSchedContextBindings pair.2.2 st2 pair.1 (.blockedOnReply endpointId) none hObjInvPop hMsg)
                (storeTcbIpcStateAndMessage_donationOwnerFrame pair.2.2 st2 pair.1 (.blockedOnReply endpointId) none hSenderNotReplyPop hObjInvPop hMsg) hD1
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
                  have hD3 := donationOwnerValid_of_frames
                    (linkCallerReply_sameSchedContextBindings st2 stLinked pair.1 rid hObjInvMsg hLink)
                    (linkCallerReply_donationOwnerFrame st2 stLinked pair.1 rid hObjInvMsg hLink) hD2
                  revert hStep
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready _ with
                  | ok st4 =>
                    intro h
                    obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                    refine donationOwnerValid_of_frames
                      (storeTcbIpcStateAndMessage_sameSchedContextBindings stLinked st4 receiver .ready _ hObjInvLink hPend)
                      (storeTcbIpcStateAndMessage_donationOwnerFrame stLinked st4 receiver .ready _ ?_ hObjInvLink hPend) hD3
                    intro tcb hTcb ep'
                    by_cases hRS : receiver = pair.1
                    · -- receiver = dequeued sender is impossible: a running receiver is `.ready`,
                      -- the sendQ-head sender is `.blockedOnCall`.
                      exfalso
                      have hReady := hReceiverReady pair.2.1 (hRS ▸ hHeadObj)
                      rw [hSenderIpc] at hReady; cases hReady
                    · intro hc
                      obtain ⟨tcbL, hTcbL, hIpcL⟩ := linkCallerReply_tcb_ipcState_backward st2 stLinked pair.1 rid receiver tcb hObjInvMsg hLink hTcb
                      have hNeObj : receiver.toObjId ≠ pair.1.toObjId :=
                        fun h => hRS (ThreadId.toObjId_injective receiver pair.1 h)
                      have hTcbPop : pair.2.2.objects[receiver.toObjId]? = some (.tcb tcbL) := by
                        rwa [storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ none receiver.toObjId hNeObj hObjInvPop hMsg] at hTcbL
                      obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st pair.2.2 pair.1 receiver tcbL hObjInv hPop hTcbPop
                      have hReady := hReceiverReady tcb0 hTcb0
                      rw [hReady, hIpcL, hc] at hIpc0; cases hIpc0
                  | error _ => simp
          | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnReply _ =>
            simp only [hSenderIpc] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hD2 := donationOwnerValid_of_frames
                (storeTcbIpcStateAndMessage_sameSchedContextBindings pair.2.2 st2 pair.1 .ready none hObjInvPop hMsg)
                (storeTcbIpcStateAndMessage_donationOwnerFrame pair.2.2 st2 pair.1 .ready none hSenderNotReplyPop hObjInvPop hMsg) hD1
              have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
              have hD3 := donationOwnerValid_of_frames
                (sameSchedContextBindings.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
                (donationOwnerFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1)) hD2
              revert hStep
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready _ with
              | ok st4 =>
                intro h
                obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                refine donationOwnerValid_of_frames
                  (storeTcbIpcStateAndMessage_sameSchedContextBindings (ensureRunnable st2 pair.1) st4 receiver .ready _ hObjInvEns hPend)
                  (storeTcbIpcStateAndMessage_donationOwnerFrame (ensureRunnable st2 pair.1) st4 receiver .ready _ ?_ hObjInvEns hPend) hD3
                intro tcb hTcb ep'
                run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at tcb hTcb
                have hTcbEns : st2.objects[receiver.toObjId]? = some (.tcb tcb) := hTcb
                by_cases hRS : receiver = pair.1
                · -- receiver = dequeued sender: the sender-store left it `.ready`.
                  have hReadyVal : tcb.ipcState = .ready :=
                    storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1 .ready none hObjInvPop hMsg tcb (hRS ▸ hTcbEns)
                  intro hc; rw [hReadyVal] at hc; cases hc
                · intro hc
                  have hNeObj : receiver.toObjId ≠ pair.1.toObjId :=
                    fun h => hRS (ThreadId.toObjId_injective receiver pair.1 h)
                  have hTcbPop : pair.2.2.objects[receiver.toObjId]? = some (.tcb tcb) := by
                    rwa [storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ none receiver.toObjId hNeObj hObjInvPop hMsg] at hTcbEns
                  obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st pair.2.2 pair.1 receiver tcb hObjInv hPop hTcbPop
                  have hReady := hReceiverReady tcb0 hTcb0
                  rw [hReady, hc] at hIpc0; cases hIpc0
              | error _ => simp
      | none =>
        cases hChecked : cleanupPreReceiveDonationChecked st receiver with
        | error _ => simp [hHead, hChecked] at hStep
        | ok stClean =>
          have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
            (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
          simp only [hHead, hChecked] at hStep
          rw [hBridge] at hStep
          have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hDClean := cleanupPreReceiveDonation_preserves_donationOwnerValid st receiver
            hObjInv hUnique hStackValid hInv
          -- The receiver stays `.ready` across the donation-return (`cleanup` preserves ipcState).
          have hReceiverReadyClean : ∀ (tcb : TCB),
              (cleanupPreReceiveDonation st receiver).objects[receiver.toObjId]? = some (.tcb tcb) →
              tcb.ipcState = .ready := by
            intro tcb hTcb
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := cleanupPreReceiveDonation_tcb_ipcState_backward st receiver hObjInv receiver tcb hTcb
            rw [← hIpc0]; exact hReceiverReady tcb0 hTcb0
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hObjInvEnq : st1.objects.invExt :=
              endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
            have hD1 := donationOwnerValid_of_frames
              (endpointQueueEnqueue_sameSchedContextBindings endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq)
              (endpointQueueEnqueue_donationOwnerFrame endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq) hDClean
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hObjInv2 : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnq hIpc
              -- The receiver is `.ready` in `st1` (enqueue then cleanup preserve its ipcState).
              have hReceiverNotReplyEnq : ∀ (tcb : TCB), st1.objects[receiver.toObjId]? = some (.tcb tcb) →
                  ∀ ep', tcb.ipcState ≠ .blockedOnReply ep' := by
                intro tcb hTcb ep'
                obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueueEnqueue_tcb_ipcState_backward endpointId true receiver
                  (cleanupPreReceiveDonation st receiver) st1 receiver tcb hObjInvClean hEnq hTcb
                have hReady := hReceiverReadyClean tcb0 hTcb0
                intro hc; rw [hReady, hc] at hIpc0; cases hIpc0
              have hD2 := donationOwnerValid_of_frames
                (storeTcbIpcStateAndMessage_sameSchedContextBindings st1 st2 receiver _ none hObjInvEnq hIpc)
                (storeTcbIpcStateAndMessage_donationOwnerFrame st1 st2 receiver _ none hReceiverNotReplyEnq hObjInvEnq hIpc) hD1
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact donationOwnerValid_of_frames
                  (sameSchedContextBindings.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 receiver))
                  (donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 receiver)) hD2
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
                cases hStash : storeObject receiver.toObjId (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId }) (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => simp [hStash] at hStep
                | ok pStash =>
                  obtain ⟨_, stStashed⟩ := pStash
                  simp only [hStash, Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  have hRecvObj : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
                    (getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
                  have hRecvObjR := (SystemState.recordReplyStasher_getElem?_tcb_iff st2
                    (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2).mpr hRecvObj
                  have hDStash := donationOwnerValid_of_frames
                    (storeObject_modifiedTcb_sameSchedContextBindings _ stStashed receiver.toObjId rTcb
                      { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId } hRecvObjR rfl hObjInv2r hStash)
                    (storeObject_modifiedTcbPreservingOwner_donationOwnerFrame _ stStashed receiver.toObjId rTcb
                      { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId } hRecvObjR rfl rfl hObjInv2r hStash) (recordReplyStasher_preserves_donationOwnerValid hObjInv2 hD2)
                  exact donationOwnerValid_of_frames
                    (sameSchedContextBindings.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks stStashed receiver))
                    (donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks stStashed receiver)) hDStash

open SeLe4n.Model.SystemState in
/-- D5: `endpointReceiveDual` frames `timeoutBudgetFrame` — every store-op (queue pop/enqueue,
ipcState/message writes, the reply link, the pre-receive donation-return, the stash store) and the
scheduler steps preserve every TCB's `timeoutBudget`. -/
theorem endpointReceiveDual_timeoutBudgetFrame
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    timeoutBudgetFrame st st' := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.sendHead with
      | some _ =>
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hHead, hPop] at hStep
        | ok pair =>
          simp only [hHead, hPop] at hStep
          have hObjInvPop : pair.2.2.objects.invExt :=
            endpointQueuePopHead_preserves_objects_invExt endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop
          have hF1 := endpointQueuePopHead_timeoutBudgetFrame endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop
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
                have hObjInvMsg : st2.objects.invExt :=
                  storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
                have hF2 := hF1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame pair.2.2 st2 pair.1
                  .ready none hObjInvPop hMsg)
                have hObjInvEns : (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)).objects.invExt := SystemState.updateTcb_preserves_objects_invExt st2 pair.1 ((TCB.inactiveAfterCall true))
                      (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)
                have hF3 := hF2.trans (timeoutBudgetFrame.of_readViewAgreement (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true hObjInvMsg))
                revert hStep
                cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready _ with
                | ok st4 =>
                  intro h
                  obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                  exact hF3.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) st4
                    receiver .ready _ hObjInvEns hPend)
                | error _ => simp
            rw [ite_eq_left hLk] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 (.blockedOnReply endpointId) none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hF2 := hF1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame pair.2.2 st2 pair.1
                (.blockedOnReply endpointId) none hObjInvPop hMsg)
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
                  have hF3 := hF2.trans (linkCallerReply_timeoutBudgetFrame st2 stLinked pair.1 rid hObjInvMsg hLink)
                  revert hStep
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready _ with
                  | ok st4 =>
                    intro h
                    obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                    exact hF3.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame stLinked st4 receiver
                      .ready _ hObjInvLink hPend)
                  | error _ => simp
          | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnReply _ =>
            simp only [hSenderIpc] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hF2 := hF1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame pair.2.2 st2 pair.1
                .ready none hObjInvPop hMsg)
              have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
              have hF3 := hF2.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
              revert hStep
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready _ with
              | ok st4 =>
                intro h
                obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                exact hF3.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame (ensureRunnable st2 pair.1) st4
                  receiver .ready _ hObjInvEns hPend)
              | error _ => simp
      | none =>
        cases hChecked : cleanupPreReceiveDonationChecked st receiver with
        | error _ => simp [hHead, hChecked] at hStep
        | ok stClean =>
          have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
            (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
          simp only [hHead, hChecked] at hStep
          rw [hBridge] at hStep
          have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hFClean := cleanupPreReceiveDonation_timeoutBudgetFrame st receiver hObjInv
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hObjInvEnq : st1.objects.invExt :=
              endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
            have hF1 := hFClean.trans (endpointQueueEnqueue_timeoutBudgetFrame endpointId true receiver
              (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq)
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hObjInv2 : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnq hIpc
              have hF2 := hF1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame st1 st2 receiver (.blockedOnReceive endpointId) none hObjInvEnq hIpc)
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact hF2.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 receiver))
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
                cases hStash : storeObject receiver.toObjId (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId }) (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => simp [hStash] at hStep
                | ok pStash =>
                  obtain ⟨_, stStashed⟩ := pStash
                  simp only [hStash, Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  have hRecvObj : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
                    (getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
                  have hRecvObjR := (SystemState.recordReplyStasher_getElem?_tcb_iff st2
                    (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2).mpr hRecvObj
                  have hF3 := hF2.trans ((recordReplyStasher_timeoutBudgetFrame hObjInv2).trans (storeObject_modifiedTcb_timeoutBudgetFrame _ stStashed receiver.toObjId rTcb
                    { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId } hRecvObjR rfl hObjInv2r hStash))
                  exact hF3.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks stStashed receiver))

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointReceiveDual` preserves `blockedThreadTimeoutConsistent` from the
pre-state `allTimeoutBudgetsNone`. -/
theorem endpointReceiveDual_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointReceiveDual_timeoutBudgetFrame st st' endpointId receiver senderId replyId hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D6: `endpointReceiveDualWithCaps` preserves `donationBudgetTransfer` (`endpointReceiveDual`
preserves it; the trailing `ipcUnwrapCaps` is `sameSchedContextBindings`). -/
theorem endpointReceiveDualWithCaps_preserves_donationBudgetTransfer
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hInv : donationBudgetTransfer st) (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    donationBudgetTransfer st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hDMid := endpointReceiveDual_preserves_donationBudgetTransfer st stMid endpointId receiver sid replyId hInv hObjInv hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    -- PR #873 round 8: a receive that dequeued nothing returns the bare
    -- transition's post-state, so the clause is the one it already gives.
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hDMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact donationBudgetTransfer_of_sameSchedContextBindings (sameSchedContextBindings.of_objectsAgreeOffRunLinks hAR) hDMid
      · exact donationBudgetTransfer_of_sameSchedContextBindings ((sameSchedContextBindings.of_objectsAgreeOffRunLinks hAR).trans (ipcUnwrapCaps_sameSchedContextBindings _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)) hDMid

open SeLe4n.Model.SystemState in
/-- D6: `endpointReplyRecv` preserves `donationBudgetTransfer` (the reply leg unblocks the
target `.ready` + reschedules — `sameSchedContextBindings`; the receive leg is
`endpointReceiveDual`, which preserves the conjunct). -/
theorem endpointReplyRecv_preserves_donationBudgetTransfer
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : donationBudgetTransfer st)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    donationBudgetTransfer st' := by
  unfold endpointReplyRecv at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      revert hStep
      cases hMsg : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp
      | ok stReplied =>
        simp only
        have hObjInvR := storeTcbIpcStateAndMessage_preserves_objects_invExt st stReplied replyTarget _ _ hObjInv hMsg
        have hDR := donationBudgetTransfer_of_sameSchedContextBindings
          (storeTcbIpcStateAndMessage_sameSchedContextBindings st stReplied replyTarget .ready (some msg) hObjInv hMsg) hInv
        have hObjInvE : (ensureRunnable stReplied replyTarget).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
        have hDE := donationBudgetTransfer_of_sameSchedContextBindings
          (sameSchedContextBindings.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks stReplied replyTarget)) hDR
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only
          cases hRecv : endpointReceiveDual endpointId receiver replyId
                ((ensureRunnable stReplied replyTarget)) with
          | error e => simp
          | ok pair =>
            intro hStep
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            exact endpointReceiveDual_preserves_donationBudgetTransfer
              ((ensureRunnable stReplied replyTarget)) pair.2 endpointId receiver pair.1 replyId (hDE) (hObjInvE) hRecv
        | some rid =>
          cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable stReplied replyTarget) with
          | error e => simp [hCons]
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons]
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInvE hCons
            have hD3 := donationBudgetTransfer_of_sameSchedContextBindings
              (removeCallerReplyFrame_sameSchedContextBindings _ _ replyTarget rid hObjInvE hCons) hDE
            cases hRecv : endpointReceiveDual endpointId receiver replyId
                (st3) with
            | error e => simp
            | ok pair =>
              intro hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact endpointReceiveDual_preserves_donationBudgetTransfer
                (st3) pair.2 endpointId receiver pair.1 replyId (hD3) (hObjInv3) hRecv

open SeLe4n.Model.SystemState in
/-- D6: `endpointReceiveDualWithCaps` preserves `donationOwnerUnique` (`endpointReceiveDual`
preserves it; the trailing `ipcUnwrapCaps` is `sameSchedContextBindings`). -/
theorem endpointReceiveDualWithCaps_preserves_donationOwnerUnique
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hInv : donationOwnerUnique st) (hObjInv : st.objects.invExt)
    -- WS-OD OD4.4: carried through to `endpointReceiveDual`, whose no-sender arm
    -- pops the receiver's donation.
    (hStackValid : cleanupDonationStackValid st receiver)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    donationOwnerUnique st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hDMid := endpointReceiveDual_preserves_donationOwnerUnique st stMid endpointId receiver
      sid replyId hInv hObjInv hStackValid hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    -- PR #873 round 8: a receive that dequeued nothing returns the bare
    -- transition's post-state, so the clause is the one it already gives.
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hDMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact donationOwnerUnique_of_sameSchedContextBindings (sameSchedContextBindings.of_objectsAgreeOffRunLinks hAR) hDMid
      · exact donationOwnerUnique_of_sameSchedContextBindings ((sameSchedContextBindings.of_objectsAgreeOffRunLinks hAR).trans (ipcUnwrapCaps_sameSchedContextBindings _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)) hDMid

open SeLe4n.Model.SystemState in
/-- IPC de-threading D6: `endpointReceiveDualWithCaps` preserves `donationOwnerValid`
(`endpointReceiveDual` establishes it from the pre-state preconditions; the trailing
`ipcUnwrapCaps` writes only CNode caps, framing both the SchedContext and the owner side). -/
theorem endpointReceiveDualWithCaps_preserves_donationOwnerValid
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hInv : donationOwnerValid st)
    (hUnique : donationOwnerUnique st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hObjInv : st.objects.invExt)
    -- WS-OD OD4.4: see `endpointReceiveDualWithCaps_preserves_donationOwnerUnique`.
    (hStackValid : cleanupDonationStackValid st receiver)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    donationOwnerValid st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hDMid := endpointReceiveDual_preserves_donationOwnerValid st stMid endpointId receiver
      sid replyId hInv hUnique hStackValid hQHBC hReceiverReady hObjInv hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    -- PR #873 round 8: a receive that dequeued nothing returns the bare
    -- transition's post-state, so the clause is the one it already gives.
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hDMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact donationOwnerValid_of_frames (sameSchedContextBindings.of_objectsAgreeOffRunLinks hAR) (donationOwnerFrame.of_objectsAgreeOffRunLinks hAR) hDMid
      · exact donationOwnerValid_of_frames ((sameSchedContextBindings.of_objectsAgreeOffRunLinks hAR).trans (ipcUnwrapCaps_sameSchedContextBindings _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)) ((donationOwnerFrame.of_objectsAgreeOffRunLinks hAR).trans (ipcUnwrapCaps_donationOwnerFrame _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)) hDMid

open SeLe4n.Model.SystemState in
/-- D5: `endpointReceiveDualWithCaps` frames `timeoutBudgetFrame` (`endpointReceiveDual` +
`ipcUnwrapCaps`, neither touching any `timeoutBudget`). -/
theorem endpointReceiveDualWithCaps_timeoutBudgetFrame
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    timeoutBudgetFrame st st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hFMid := endpointReceiveDual_timeoutBudgetFrame st stMid endpointId receiver sid replyId hObjInv hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    -- PR #873 round 8: a receive that dequeued nothing returns the bare
    -- transition's post-state, so the clause is the one it already gives.
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hFMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hFMid.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAR)
      · exact (hFMid.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAR)).trans (ipcUnwrapCaps_timeoutBudgetFrame _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointReceiveDualWithCaps` preserves `blockedThreadTimeoutConsistent`. -/
theorem endpointReceiveDualWithCaps_preserves_blockedThreadTimeoutConsistent
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointReceiveDualWithCaps_timeoutBudgetFrame endpointId receiver replyId st st' senderId summary hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D5: `endpointReplyRecv` frames `timeoutBudgetFrame` — the reply leg (ipcState/message write +
reschedule) and the receive leg (`endpointReceiveDual`) both preserve every TCB's `timeoutBudget`. -/
theorem endpointReplyRecv_timeoutBudgetFrame
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  unfold endpointReplyRecv at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      revert hStep
      cases hMsg : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp
      | ok stReplied =>
        simp only
        have hObjInvR := storeTcbIpcStateAndMessage_preserves_objects_invExt st stReplied replyTarget _ _ hObjInv hMsg
        have hF1 := (storeTcbIpcStateAndMessage_timeoutBudgetFrame st stReplied replyTarget .ready (some msg)
          hObjInv hMsg).trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks stReplied replyTarget))
        have hObjInvE : (ensureRunnable stReplied replyTarget).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only
          cases hRecv : endpointReceiveDual endpointId receiver replyId
                ((ensureRunnable stReplied replyTarget)) with
          | error e => simp
          | ok pair =>
            intro hStep
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            exact hF1.trans (endpointReceiveDual_timeoutBudgetFrame
              ((ensureRunnable stReplied replyTarget)) pair.2 endpointId receiver pair.1 replyId
              (hObjInvE) hRecv)
        | some rid =>
          cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable stReplied replyTarget) with
          | error e => simp [hCons]
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons]
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInvE hCons
            have hF13 := hF1.trans (removeCallerReplyFrame_timeoutBudgetFrame _ _ replyTarget rid hObjInvE hCons)
            cases hRecv : endpointReceiveDual endpointId receiver replyId
                (st3) with
            | error e => simp
            | ok pair =>
              intro hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact hF13.trans (endpointReceiveDual_timeoutBudgetFrame
                (st3) pair.2 endpointId receiver pair.1 replyId
                (hObjInv3) hRecv)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointReplyRecv` preserves `blockedThreadTimeoutConsistent` from the
pre-state `allTimeoutBudgetsNone`. -/
theorem endpointReplyRecv_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointReplyRecv_timeoutBudgetFrame st st' endpointId receiver replyTarget msg replyId hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D6: `endpointCall` preserves every TCB's `schedContextBinding` (rendezvous: pop + wake +
block caller `.blockedOnReply` + `linkServerStashedReply` + deschedule; block: enqueue +
`.blockedOnCall` + deschedule — no binding write). Donation is a *separate* dispatch step
(`applyCallDonation`), not part of this core transition. -/
theorem endpointCall_sameSchedContextBindings
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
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
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hS1 := endpointQueuePopHead_sameSchedContextBindings endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              exact ((((hS1.trans (storeTcbReceiveComplete_sameSchedContextBindings pair.2.2 st2 pair.1 (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg)).trans
                (sameSchedContextBindings.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))).trans
                (sameSchedContextBindings.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks _ caller))).trans
                (sameSchedContextBindings.of_updateTcb caller ((TCB.inactiveAfterCall payload.rewindsCaller)) (fun _ => rfl)
                    (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _
                      (storeTcbReceiveComplete_preserves_objects_invExt _ _ _ _ hObjInv1 hMsg)))))
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hS1 := endpointQueuePopHead_sameSchedContextBindings endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObjInv1 hMsg
            have hS2 := storeTcbIpcStateAndMessage_sameSchedContextBindings pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg
            have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
            have hS3 := sameSchedContextBindings.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1)
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt (ensureRunnable st2 pair.1) st4 caller _ _ hObjInvEns hIpc
              have hS4 := storeTcbIpcStateAndMessage_sameSchedContextBindings (ensureRunnable st2 pair.1) st4 caller (.blockedOnReply endpointId) none hObjInvEns hIpc
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hS5 := linkServerStashedReply_sameSchedContextBindings st4 st5 caller pair.1 hObjInv4 hLink
                exact ((((hS1.trans hS2).trans hS3).trans hS4).trans hS5).trans
                  (sameSchedContextBindings.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st5 caller))
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
          have hS1 := endpointQueueEnqueue_sameSchedContextBindings endpointId false caller st st1 hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hS2 := storeTcbIpcStateAndMessage_sameSchedContextBindings st1 st2 caller (.blockedOnCall endpointId) none hObjInv1 hMsg
            exact (hS1.trans hS2).trans (((sameSchedContextBindings.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 caller)).trans (sameSchedContextBindings.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))))

open SeLe4n.Model.SystemState in
/-- `endpointCall` is a `kindPreservingWrite`, by the same chain as its binding frame. -/
theorem endpointCall_kindPreservingWrite
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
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
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hS1 := endpointQueuePopHead_kindPreservingWrite hObjInv hPop
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              exact ((((hS1.trans (storeTcbReceiveComplete_kindPreservingWrite hObjInv1 hMsg)).trans
                ((ensureRunnable_kindPreservingWrite st2 pair.1))).trans
                (removeRunnable_kindPreservingWrite _ caller)).trans
                (SystemState.updateTcb_kindPreservingWrite _ caller _
                    (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _
                      (storeTcbReceiveComplete_preserves_objects_invExt _ _ _ _ hObjInv1 hMsg)))))
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hS1 := endpointQueuePopHead_kindPreservingWrite hObjInv hPop
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObjInv1 hMsg
            have hS2 := storeTcbIpcStateAndMessage_kindPreservingWrite hObjInv1 hMsg
            have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
            have hS3 := (ensureRunnable_kindPreservingWrite st2 pair.1)
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt (ensureRunnable st2 pair.1) st4 caller _ _ hObjInvEns hIpc
              have hS4 := storeTcbIpcStateAndMessage_kindPreservingWrite hObjInvEns hIpc
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hS5 := SystemState.linkServerStashedReply_kindPreservingWrite st4 st5 caller pair.1 hObjInv4 hLink
                refine (show kindPreservingWrite _ _ from ?_)
                exact ((((hS1.trans hS2).trans hS3).trans hS4).trans hS5).trans
                  ((removeRunnable_kindPreservingWrite st5 caller))
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
          have hS1 := endpointQueueEnqueue_kindPreservingWrite hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hS2 := storeTcbIpcStateAndMessage_kindPreservingWrite hObjInv1 hMsg
            exact (hS1.trans hS2).trans ((((removeRunnable_kindPreservingWrite st2 caller)).trans ((recordSendCap_kindPreservingWrite _ _ _ _ _))))

open SeLe4n.Model.SystemState in
/-- D6: `endpointCall` frames the SchedContext/owner side forward. Rendezvous: pop the receiver
(queue-link) + wake it `.ready` + reschedule + block the caller `.blockedOnReply` + link the
server-stashed reply + deschedule; block: enqueue the caller + `.blockedOnCall` + deschedule.
The TCBs whose `ipcState` changes are the rendezvous receiver (receiveQ **head**, hence
`.blockedOnReceive` via `hQHBC`) and the running `caller` (`hCallerNotReply`) — neither a
`.blockedOnReply` donation owner. The caller is *set* `.blockedOnReply` but was not one before,
so no existing owner witness is lost; `linkServerStashedReply` preserves `ipcState`/binding. -/
theorem endpointCall_donationOwnerFrame
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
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
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hF1 := endpointQueuePopHead_donationOwnerFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hHeadEq := endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hObj hPop
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              refine ((((hF1.trans (storeTcbReceiveComplete_donationOwnerFrame pair.2.2 st2 pair.1 (some (sendPayloadMessage st caller payload))
                (fun tcb hTcb_pair ep' => ?_) hObjInv1 hMsg)).trans
                (donationOwnerFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))).trans
                (donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks _ caller))).trans
                (donationOwnerFrame.of_readViewAgreement (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                    (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _
                      (storeTcbReceiveComplete_preserves_objects_invExt _ _ _ _ hObjInv1 hMsg))))))
              obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st
                pair.2.2 pair.1 pair.1 tcb hObjInv hPop hTcb_pair
              have hBlk := (hQHBC endpointId ep pair.1 tcb0 hObj hTcb0).1 hHeadEq
              intro hc
              have hRecv : tcb.ipcState = .blockedOnReceive endpointId := hIpc0 ▸ hBlk
              rw [hc] at hRecv; cases hRecv
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hF1 := endpointQueuePopHead_donationOwnerFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hHeadEq := endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hObj hPop
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObjInv1 hMsg
            have hF2 := storeTcbIpcStateAndMessage_donationOwnerFrame pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload))
              (fun tcb hTcb_p ep' => by
                obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st
                  pair.2.2 pair.1 pair.1 tcb hObjInv hPop hTcb_p
                have hBlk := (hQHBC endpointId ep pair.1 tcb0 hObj hTcb0).1 hHeadEq
                intro hc
                have hRecv : tcb.ipcState = .blockedOnReceive endpointId := hIpc0 ▸ hBlk
                rw [hc] at hRecv; cases hRecv) hObjInv1 hMsg
            have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
            have hF3 := donationOwnerFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1)
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt (ensureRunnable st2 pair.1) st4 caller _ _ hObjInvEns hIpc
              have hF4 := storeTcbIpcStateAndMessage_donationOwnerFrame (ensureRunnable st2 pair.1) st4 caller
                (.blockedOnReply endpointId) none
                (fun tcb hTcb_e ep' => by
                  run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at tcb hTcb_e
                  by_cases hCR : caller.toObjId = pair.1.toObjId
                  · have hReady := storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload))
                      hObjInv1 hMsg tcb (hCR ▸ hTcb_e)
                    intro hc; rw [hReady] at hc; cases hc
                  · have hTcbPre := (storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 .ready
                      (some (sendPayloadMessage st caller payload)) caller.toObjId hCR hObjInv1 hMsg).symm.trans hTcb_e
                    obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st
                      pair.2.2 pair.1 caller tcb hObjInv hPop hTcbPre
                    exact fun hc => hCallerNotReply tcb0 hTcb0 ep' (hIpc0.trans hc)) hObjInvEns hIpc
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hF5 := linkServerStashedReply_donationOwnerFrame st4 st5 caller pair.1 hObjInv4 hLink
                exact ((((hF1.trans hF2).trans hF3).trans hF4).trans hF5).trans
                  (donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st5 caller))
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
          have hF1 := endpointQueueEnqueue_donationOwnerFrame endpointId false caller st st1 hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            refine (hF1.trans (storeTcbIpcStateAndMessage_donationOwnerFrame st1 st2 caller (.blockedOnCall endpointId) none
              (fun tcb hTcb_s1 ep' => ?_) hObjInv1 hMsg)).trans
              (((donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 caller)).trans (donationOwnerFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))))
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueueEnqueue_tcb_ipcState_backward endpointId false caller st st1
              caller tcb hObjInv hEnq hTcb_s1
            exact fun hc => hCallerNotReply tcb0 hTcb0 ep' (hIpc0.trans hc)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D6: `endpointCall` preserves `donationOwnerValid`. -/
theorem endpointCall_preserves_donationOwnerValid
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hInv : donationOwnerValid st)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (endpointCall_sameSchedContextBindings st st' endpointId caller payload hObjInv hStep)
    (endpointCall_donationOwnerFrame st st' endpointId caller payload hObjInv hQHBC hCallerNotReply hStep)
    hInv

open SeLe4n.Model.SystemState in
/-- D5: `endpointCall` frames `timeoutBudgetFrame` — pop/enqueue, the receiver/caller ipcState
writes, the reply-link store, and the scheduler steps all preserve every TCB's `timeoutBudget`. -/
theorem endpointCall_timeoutBudgetFrame
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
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
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hF1 := endpointQueuePopHead_timeoutBudgetFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              exact ((((hF1.trans (storeTcbReceiveComplete_timeoutBudgetFrame pair.2.2 st2 pair.1 (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg)).trans
                (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))).trans
                (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks _ caller))).trans
                (timeoutBudgetFrame.of_readViewAgreement (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                    (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _
                      (storeTcbReceiveComplete_preserves_objects_invExt _ _ _ _ hObjInv1 hMsg))))))
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hF1 := endpointQueuePopHead_timeoutBudgetFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObjInv1 hMsg
            have hF2 := storeTcbIpcStateAndMessage_timeoutBudgetFrame pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg
            have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
            have hF3 : timeoutBudgetFrame st2 (ensureRunnable st2 pair.1) :=
              timeoutBudgetFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1)
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt (ensureRunnable st2 pair.1) st4 caller _ _ hObjInvEns hIpc
              have hF4 := storeTcbIpcStateAndMessage_timeoutBudgetFrame (ensureRunnable st2 pair.1) st4 caller
                (.blockedOnReply endpointId) none hObjInvEns hIpc
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hF5 := linkServerStashedReply_timeoutBudgetFrame st4 st5 caller pair.1 hObjInv4 hLink
                exact ((((hF1.trans hF2).trans hF3).trans hF4).trans hF5).trans
                  (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st5 caller))
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
          have hF1 := endpointQueueEnqueue_timeoutBudgetFrame endpointId false caller st st1 hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact (hF1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame st1 st2 caller (.blockedOnCall endpointId) none
              hObjInv1 hMsg)).trans
              (((timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 caller)).trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))))

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointCall` preserves `blockedThreadTimeoutConsistent` from the
pre-state `allTimeoutBudgetsNone`. -/
theorem endpointCall_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointCall_timeoutBudgetFrame st st' endpointId caller payload hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D6: `endpointSendDual` preserves every TCB's `schedContextBinding` (rendezvous: pop +
receive-complete + reschedule; block: enqueue + `.blockedOnSend` + deschedule — no binding
write). -/
theorem endpointSendDual_sameSchedContextBindings
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping. It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hHead, hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hHead, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hHead, hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hS1 := endpointQueuePopHead_sameSchedContextBindings endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact (hS1.trans (storeTcbReceiveComplete_sameSchedContextBindings pair.2.2 st2 pair.1 (some (sendPayloadMessage st sender payload)) hObjInv1 hMsg)).trans
              (sameSchedContextBindings.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender st st1 hObjInv hEnq
          have hS1 := endpointQueueEnqueue_sameSchedContextBindings endpointId false sender st st1 hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact (hS1.trans (storeTcbIpcStateAndMessage_sameSchedContextBindings st1 st2 sender (.blockedOnSend endpointId) none hObjInv1 hMsg)).trans
              (((sameSchedContextBindings.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 sender)).trans (sameSchedContextBindings.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))))

open SeLe4n.Model.SystemState in
/-- `endpointSendDual` is a `kindPreservingWrite`: every store it makes is a queue or
`ipcState` rewrite of an object of the same kind, and the run-queue writes are
link-only. -/
theorem endpointSendDual_kindPreservingWrite
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping. It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hHead, hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hHead, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hHead, hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hS1 := endpointQueuePopHead_kindPreservingWrite hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact (hS1.trans (storeTcbReceiveComplete_kindPreservingWrite hObjInv1 hMsg)).trans
              ((ensureRunnable_kindPreservingWrite st2 pair.1))
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender st st1 hObjInv hEnq
          have hS1 := endpointQueueEnqueue_kindPreservingWrite hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact (hS1.trans (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInv1 hMsg)).trans
              ((((removeRunnable_kindPreservingWrite st2 sender)).trans ((recordSendCap_kindPreservingWrite _ _ _ _ _))))

open SeLe4n.Model.SystemState in
/-- D6: `endpointSendDual` frames the SchedContext/owner side forward. Rendezvous: pop the
receiver (queue-link rewrite) + set it `.ready` (`storeTcbReceiveComplete`) + reschedule; block:
enqueue the sender + set it `.blockedOnSend` + deschedule. The two TCBs whose `ipcState`
changes are the rendezvous receiver — the receiveQ **head**, hence `.blockedOnReceive` by
`hQHBC : queueHeadBlockedConsistent` — and the running `sender` (`hSenderNotReply`); neither is a
`.blockedOnReply` donation owner, so every owner witness survives. -/
theorem endpointSendDual_donationOwnerFrame
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping. It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hHead, hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hHead, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hHead, hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hF1 := endpointQueuePopHead_donationOwnerFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hHeadEq := endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hObj hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            refine (hF1.trans (storeTcbReceiveComplete_donationOwnerFrame pair.2.2 st2 pair.1 (some (sendPayloadMessage st sender payload))
              (fun tcb hTcb_pair ep' => ?_) hObjInv1 hMsg)).trans
              (donationOwnerFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st
              pair.2.2 pair.1 pair.1 tcb hObjInv hPop hTcb_pair
            have hBlk := (hQHBC endpointId ep pair.1 tcb0 hObj hTcb0).1 hHeadEq
            intro hc
            have hRecv : tcb.ipcState = .blockedOnReceive endpointId := hIpc0 ▸ hBlk
            rw [hc] at hRecv; cases hRecv
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender st st1 hObjInv hEnq
          have hF1 := endpointQueueEnqueue_donationOwnerFrame endpointId false sender st st1 hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            refine (hF1.trans (storeTcbIpcStateAndMessage_donationOwnerFrame st1 st2 sender (.blockedOnSend endpointId) none
              (fun tcb hTcb_st1 ep' => ?_) hObjInv1 hMsg)).trans
              (((donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 sender)).trans (donationOwnerFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))))
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueueEnqueue_tcb_ipcState_backward endpointId false sender st st1
              sender tcb hObjInv hEnq hTcb_st1
            exact fun hc => hSenderNotReply tcb0 hTcb0 ep' (hIpc0.trans hc)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D6: `endpointSendDual` preserves `donationOwnerValid`. -/
theorem endpointSendDual_preserves_donationOwnerValid
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hInv : donationOwnerValid st)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (endpointSendDual_sameSchedContextBindings st st' endpointId sender payload hObjInv hStep)
    (endpointSendDual_donationOwnerFrame st st' endpointId sender payload hObjInv hQHBC hSenderNotReply hStep)
    hInv

open SeLe4n.Model.SystemState in
/-- D5: `endpointSendDual` frames `timeoutBudgetFrame` — every store-op (queue pop/enqueue,
receive-complete, ipcState-and-message write) preserves every TCB's `timeoutBudget`, and the
scheduler steps leave the object map untouched. -/
theorem endpointSendDual_timeoutBudgetFrame
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping. It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hHead, hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hHead, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hHead, hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hF1 := endpointQueuePopHead_timeoutBudgetFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact (hF1.trans (storeTcbReceiveComplete_timeoutBudgetFrame pair.2.2 st2 pair.1 (some (sendPayloadMessage st sender payload)) hObjInv1 hMsg)).trans
              (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender st st1 hObjInv hEnq
          have hF1 := endpointQueueEnqueue_timeoutBudgetFrame endpointId false sender st st1 hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact (hF1.trans (storeTcbIpcStateAndMessage_timeoutBudgetFrame st1 st2 sender (.blockedOnSend endpointId) none
              hObjInv1 hMsg)).trans
              (((timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 sender)).trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _))))

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointSendDual` preserves `blockedThreadTimeoutConsistent` from the
pre-state `allTimeoutBudgetsNone`. -/
theorem endpointSendDual_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointSendDual_timeoutBudgetFrame st st' endpointId sender payload hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D6: `endpointSendDualWithCaps` preserves every TCB's binding (`endpointSendDual` +
`ipcUnwrapCaps`, neither writes a `schedContextBinding`). -/
theorem endpointSendDualWithCaps_sameSchedContextBindings
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    sameSchedContextBindings st st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hSMid := endpointSendDual_sameSchedContextBindings st stMid endpointId sender payload hObjInv hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, -, -, hOr⟩ := receiveTransferCaps_frame hT
    have hMR := hSMid.trans (sameSchedContextBindings.of_objects_eq hO)
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMR
    · exact hMR.trans (ipcUnwrapCaps_sameSchedContextBindings _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)
/-- D6: `endpointCallWithCaps` preserves every TCB's binding (`endpointCall` +
`ipcUnwrapCaps`, neither writes a `schedContextBinding`). -/
theorem endpointCallWithCaps_sameSchedContextBindings
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    sameSchedContextBindings st st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hSMid := endpointCall_sameSchedContextBindings st stMid endpointId caller payload hObjInv hCall
    have hObjInvMid : stMid.objects.invExt := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, -, -, hOr⟩ := receiveTransferCaps_frame hT
    have hMR := hSMid.trans (sameSchedContextBindings.of_objects_eq hO)
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMR
    · exact hMR.trans (ipcUnwrapCaps_sameSchedContextBindings _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)
/-- D6: `endpointSendDualWithCaps` frames the SchedContext/owner side forward (`endpointSendDual`
+ `ipcUnwrapCaps`, the latter writing only CNode caps). -/
theorem endpointSendDualWithCaps_donationOwnerFrame
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    donationOwnerFrame st st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hFMid := endpointSendDual_donationOwnerFrame st stMid endpointId sender payload hObjInv hQHBC hSenderNotReply hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, -, -, hOr⟩ := receiveTransferCaps_frame hT
    have hMR := hFMid.trans (donationOwnerFrame.of_objects_eq hO)
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMR
    · exact hMR.trans (ipcUnwrapCaps_donationOwnerFrame _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)
/-- IPC de-threading D6: `endpointSendDualWithCaps` preserves `donationOwnerValid`. -/
theorem endpointSendDualWithCaps_preserves_donationOwnerValid
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hInv : donationOwnerValid st)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (endpointSendDualWithCaps_sameSchedContextBindings endpointId sender payload
      st st' summary hObjInv hStep)
    (endpointSendDualWithCaps_donationOwnerFrame endpointId sender payload
      st st' summary hObjInv hQHBC hSenderNotReply hStep)
    hInv

open SeLe4n.Model.SystemState in
/-- D6: `endpointCallWithCaps` frames the SchedContext/owner side forward (`endpointCall` +
`ipcUnwrapCaps`). -/
theorem endpointCallWithCaps_donationOwnerFrame
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    donationOwnerFrame st st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hFMid := endpointCall_donationOwnerFrame st stMid endpointId caller payload hObjInv hQHBC hCallerNotReply hCall
    have hObjInvMid : stMid.objects.invExt := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, -, -, hOr⟩ := receiveTransferCaps_frame hT
    have hMR := hFMid.trans (donationOwnerFrame.of_objects_eq hO)
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMR
    · exact hMR.trans (ipcUnwrapCaps_donationOwnerFrame _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)
/-- IPC de-threading D6: `endpointCallWithCaps` preserves `donationOwnerValid`. -/
theorem endpointCallWithCaps_preserves_donationOwnerValid
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hInv : donationOwnerValid st)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (endpointCallWithCaps_sameSchedContextBindings endpointId caller payload
      st st' summary hObjInv hStep)
    (endpointCallWithCaps_donationOwnerFrame endpointId caller payload
      st st' summary hObjInv hQHBC hCallerNotReply hStep)
    hInv

open SeLe4n.Model.SystemState in
/-- D5: `endpointSendDualWithCaps` frames `timeoutBudgetFrame` (`endpointSendDual` +
`ipcUnwrapCaps`, neither touching any `timeoutBudget`). -/
theorem endpointSendDualWithCaps_timeoutBudgetFrame
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    timeoutBudgetFrame st st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hFMid := endpointSendDual_timeoutBudgetFrame st stMid endpointId sender payload hObjInv hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hFMid.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAR)
    · exact (hFMid.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAR)).trans (ipcUnwrapCaps_timeoutBudgetFrame _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointSendDualWithCaps` preserves `blockedThreadTimeoutConsistent`. -/
theorem endpointSendDualWithCaps_preserves_blockedThreadTimeoutConsistent
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointSendDualWithCaps_timeoutBudgetFrame endpointId sender payload
      st st' summary hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D5: `endpointCallWithCaps` frames `timeoutBudgetFrame` (`endpointCall` + `ipcUnwrapCaps`). -/
theorem endpointCallWithCaps_timeoutBudgetFrame
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    timeoutBudgetFrame st st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hFMid := endpointCall_timeoutBudgetFrame st stMid endpointId caller payload hObjInv hCall
    have hObjInvMid : stMid.objects.invExt := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hFMid.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAR)
    · exact (hFMid.trans (timeoutBudgetFrame.of_objectsAgreeOffRunLinks hAR)).trans (ipcUnwrapCaps_timeoutBudgetFrame _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hU)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointCallWithCaps` preserves `blockedThreadTimeoutConsistent`. -/
theorem endpointCallWithCaps_preserves_blockedThreadTimeoutConsistent
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointCallWithCaps_timeoutBudgetFrame endpointId caller payload
      st st' summary hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- D6: `notificationWait` preserves every TCB's `schedContextBinding` (the deliver
branch wakes the waiter `.ready`; the block branch stores it `.blockedOnNotification`
and deschedules — neither writes a binding). -/
theorem notificationWaitPark_sameSchedContextBindings
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    sameSchedContextBindings st st' := by
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    split at hStep
    · split at hStep
      next => contradiction
      next st1 hSO =>
        have hS1 := storeObject_nonTcb_sameSchedContextBindings
          st st1 notificationId (.notification _) (fun tcb => by simp) hObjInv hSO
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact hS1.trans (storeTcbIpcState_sameSchedContextBindings st1 st2 waiter .ready hObjInv1 hSI)
    · split at hStep
      · contradiction
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction
        · split at hStep
          next => contradiction
          next st1 hSO =>
            have hS1 := storeObject_nonTcb_sameSchedContextBindings
              st st1 notificationId (.notification _) (fun tcb => by simp) hObjInv hSO
            have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
            have hWaiterObj : st.objects[waiter.toObjId]? = some (.tcb waiterTcb) :=
              lookupTcb_some_objects st waiter waiterTcb hLookup
            have hNeWN : waiter.toObjId ≠ notificationId := by
              intro h; rw [h, hObj] at hWaiterObj; simp at hWaiterObj
            have hOrig1 : st1.objects[waiter.toObjId]? = some (.tcb waiterTcb) := by
              rw [storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNeWN hObjInv hSO]
              exact hWaiterObj
            split at hStep
            next => contradiction
            next st2 hSI =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact (hS1.trans (storeTcbIpcStateAndMessage_fromTcb_sameSchedContextBindings
                  st1 st2 waiter waiterTcb (.blockedOnNotification notificationId) none hOrig1 hObjInv1 hSI)).trans
                (sameSchedContextBindings.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 waiter))
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- `notificationWaitPark` is a `kindPreservingWrite`, by the same chain as its binding frame. -/
theorem notificationWaitPark_kindPreservingWrite
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    kindPreservingWrite st st' := by
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    split at hStep
    · split at hStep
      next => contradiction
      next st1 hSO =>
        have hS1 := storeObject_kindPreservingWrite hObjInv hSO hObj rfl
          (by simp [KernelObject.objectType])
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact hS1.trans (storeTcbIpcState_kindPreservingWrite hObjInv1 hSI)
    · split at hStep
      · contradiction
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction
        · split at hStep
          next => contradiction
          next st1 hSO =>
            have hS1 := storeObject_kindPreservingWrite hObjInv hSO hObj rfl
              (by simp [KernelObject.objectType])
            have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
            have hWaiterObj : st.objects[waiter.toObjId]? = some (.tcb waiterTcb) :=
              lookupTcb_some_objects st waiter waiterTcb hLookup
            have hNeWN : waiter.toObjId ≠ notificationId := by
              intro h; rw [h, hObj] at hWaiterObj; simp at hWaiterObj
            have hOrig1 : st1.objects[waiter.toObjId]? = some (.tcb waiterTcb) := by
              rw [storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNeWN hObjInv hSO]
              exact hWaiterObj
            split at hStep
            next => contradiction
            next st2 hSI =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact (hS1.trans (storeTcbIpcStateAndMessage_fromTcb_kindPreservingWrite hObjInv1 hOrig1 hSI)).trans
                ((removeRunnable_kindPreservingWrite st2 waiter))
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- D6: `notificationWait` frames the SchedContext/owner side forward. It stores the
notification object (non-Sc/non-TCB) and rewrites only the `waiter` TCB (to `.ready` on the
deliver path or `.blockedOnNotification` on the block path); given the waiter is not itself a
`.blockedOnReply` donation owner (`hWaiterNotReply` — the syscall caller is running, not
blocked awaiting a reply), every donation owner witness survives. -/
theorem notificationWaitPark_donationOwnerFrame
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hWaiterNotReply : ∀ (tcb : TCB), st.objects[waiter.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    donationOwnerFrame st st' := by
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    split at hStep
    · split at hStep
      next => contradiction
      next st1 hSO =>
        have hF1 := storeObject_oldNonScNonTcb_donationOwnerFrame
          st st1 notificationId (.notification _)
          (fun sc => by rw [hObj]; simp) (fun t => by rw [hObj]; simp) hObjInv hSO
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          refine hF1.trans (storeTcbIpcState_donationOwnerFrame st1 st2 waiter .ready
            (fun tcb hTcb1 ep => ?_) hObjInv1 hSI)
          have hNe : waiter.toObjId ≠ notificationId := by
            intro heq
            have hc := hTcb1
            rw [heq, storeObject_objects_eq st st1 notificationId _ hObjInv hSO] at hc
            simp at hc
          rw [storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNe hObjInv hSO] at hTcb1
          exact hWaiterNotReply tcb hTcb1 ep
    · split at hStep
      · contradiction
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction
        · split at hStep
          next => contradiction
          next st1 hSO =>
            have hF1 := storeObject_oldNonScNonTcb_donationOwnerFrame
              st st1 notificationId (.notification _)
              (fun sc => by rw [hObj]; simp) (fun t => by rw [hObj]; simp) hObjInv hSO
            have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
            have hWaiterObj : st.objects[waiter.toObjId]? = some (.tcb waiterTcb) :=
              lookupTcb_some_objects st waiter waiterTcb hLookup
            have hNeWN : waiter.toObjId ≠ notificationId := by
              intro h; rw [h, hObj] at hWaiterObj; simp at hWaiterObj
            have hOrig1 : st1.objects[waiter.toObjId]? = some (.tcb waiterTcb) := by
              rw [storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNeWN hObjInv hSO]
              exact hWaiterObj
            split at hStep
            next => contradiction
            next st2 hSI =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact (hF1.trans (storeTcbIpcStateAndMessage_fromTcb_donationOwnerFrame
                  st1 st2 waiter waiterTcb (.blockedOnNotification notificationId) none hOrig1
                  (hWaiterNotReply waiterTcb hWaiterObj) hObjInv1 hSI)).trans
                (donationOwnerFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 waiter))
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- IPC de-threading D6: `notificationWait` preserves `donationOwnerValid` (binding-free,
SchedContext-free; owner witnesses survive via `notificationWaitPark_donationOwnerFrame`). -/
theorem notificationWaitPark_preserves_donationOwnerValid
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hWaiterNotReply : ∀ (tcb : TCB), st.objects[waiter.toObjId]? = some (.tcb tcb) →
      ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hInv : donationOwnerValid st)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (notificationWaitPark_sameSchedContextBindings st st' notificationId waiter badge hObjInv hStep)
    (notificationWaitPark_donationOwnerFrame st st' notificationId waiter badge hObjInv hWaiterNotReply hStep)
    hInv

open SeLe4n.Model.SystemState in
/-- D6: `notificationSignal` preserves every TCB's `schedContextBinding` (it stores the
notification waitlist and wakes the head waiter `.ready` — neither writes a binding). -/
theorem notificationSignal_sameSchedContextBindings
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      simp only [hWaiters] at hStep
      -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
        (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hS1 := storeObject_nonTcb_sameSchedContextBindings
          _ st1 notificationId (.notification _) (fun tcb => by simp) hD.2.1 hSO
        have hObjInv1 := storeObject_preserves_objects_invExt _ st1 notificationId _ hD.2.1 hSO
        split at hStep
        next => contradiction
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact (sameSchedContextBindings.of_ntfnLinksRewritten hD).trans
            ((hS1.trans (storeTcbSignalWoken_sameSchedContextBindings st1 st2 waiter _ hObjInv1 hSM)).trans
              (sameSchedContextBindings.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks _ waiter)))
    | none =>
      simp only [hWaiters] at hStep
      split at hStep
      all_goals
        exact storeObject_nonTcb_sameSchedContextBindings
          st st' notificationId (.notification _) (fun tcb => by simp) hObjInv hStep
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- `notificationSignal` is a `kindPreservingWrite`: a notification rewritten as a
notification keeping its bound thread, a waiter's `ipcState`, and link-only writes. -/
theorem notificationSignal_kindPreservingWrite
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      simp only [hWaiters] at hStep
      -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
        (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hS1 := storeObject_kindPreservingWrite hD.2.1 hSO hObjD rfl
          (by simp [KernelObject.objectType])
        have hObjInv1 := storeObject_preserves_objects_invExt _ st1 notificationId _ hD.2.1 hSO
        split at hStep
        next => contradiction
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact (ntfnLinksRewritten.kindPreserving hD).trans
            ((hS1.trans (storeTcbSignalWoken_kindPreservingWrite hObjInv1 hSM)).trans
              (ensureRunnable_kindPreservingWrite _ waiter))
    | none =>
      simp only [hWaiters] at hStep
      split at hStep
      all_goals
        exact storeObject_kindPreservingWrite hObjInv hStep hObj rfl
          (by simp [KernelObject.objectType])
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- D6: `notificationSignal` frames the SchedContext/owner side forward. It stores the
notification object (non-Sc/non-TCB) and, when a waiter is present, wakes the **head** waiter
`.ready`. The head waiter is a notification-queue member, hence `.blockedOnNotification`
(`waitRingsConsistent`) — never a `.blockedOnReply` donation owner — so every donation
owner witness survives. -/
theorem notificationSignal_donationOwnerFrame
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hNWC : waitRingsConsistent st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    donationOwnerFrame st st' := by
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      simp only [hWaiters] at hStep
      -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
        (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hF1 := storeObject_oldNonScNonTcb_donationOwnerFrame
          _ st1 notificationId (.notification _)
          (fun sc => by rw [hObjD]; simp) (fun t => by rw [hObjD]; simp) hD.2.1 hSO
        have hObjInv1 := storeObject_preserves_objects_invExt _ st1 notificationId _ hD.2.1 hSO
        -- The waiter heads the queue, hence `.blockedOnNotification`.
        obtain ⟨wTcb0, hWTcb0, hWIpc0⟩ :=
          waitHead_blocked_of_waitRingsConsistent hNWC hObj hWaiters
        obtain ⟨wTcb, hWTcb, hWr⟩ := hD.tcb_fwd hWTcb0
        have hWIpc : wTcb.ipcState = .blockedOnNotification notificationId :=
          (tcbNtfnLinkRewrite.ipcState hWr).trans hWIpc0
        have hNe : waiter.toObjId ≠ notificationId := by
          intro hEq; rw [hEq] at hWTcb; rw [hObjD] at hWTcb; simp at hWTcb
        have hWTcb1 : st1.objects[waiter.toObjId]? = some (.tcb wTcb) := by
          rw [storeObject_objects_ne _ st1 notificationId waiter.toObjId _ hNe hD.2.1 hSO]; exact hWTcb
        split at hStep
        next => contradiction
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          refine (donationOwnerFrame.of_ntfnLinksRewritten hD).trans
            ((hF1.trans (storeTcbSignalWoken_donationOwnerFrame st1 st2 waiter _
              (fun tcb hTcb1 ep => ?_) hObjInv1 hSM)).trans
              (donationOwnerFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks _ waiter)))
          rw [hWTcb1] at hTcb1
          obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb1)
          intro hcontra; rw [hWIpc] at hcontra; cases hcontra
    | none =>
      simp only [hWaiters] at hStep
      split at hStep
      all_goals
        exact storeObject_oldNonScNonTcb_donationOwnerFrame
          st st' notificationId (.notification _)
          (fun sc => by rw [hObj]; simp) (fun t => by rw [hObj]; simp) hObjInv hStep
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: `linkServerStashedReply` **establishes**
`replyCallerLinkageReciprocal`. It is `linkCallerReply` on the server's stashed
Reply followed by a stash clear on the server, and the stash clear touches neither
`replyObject`, `ipcState` nor any Reply — so it frames. -/
theorem linkServerStashedReply_establishes_replyCallerLinkageReciprocal
    (st st' : SystemState) (caller server : SeLe4n.ThreadId) (hc : caller ≠ ⟨0⟩)
    (hObjInv : st.objects.invExt)
    (hRecip : replyCallerLinkageReciprocal st)
    (hCallerBlk : ∀ tc, st.getTcb? caller = some tc →
      ∃ (ep : SeLe4n.ObjId), tc.ipcState = .blockedOnReply ep)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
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
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      have hRecip1 : replyCallerLinkageReciprocal st1 :=
        linkCallerReply_establishes_replyCallerLinkageReciprocal st st1 caller rid hc hRecip
          hObjInv hCallerBlk hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hRecip1
      | some sTcb =>
        simp only [hT] at hStep
        have hServerObj : st1.objects[server.toObjId]? = some (.tcb sTcb) :=
          (getTcb?_eq_some_iff st1 server sTcb).mp hT
        refine replyCallerLinkageReciprocal_of_frame ?_ hRecip1
        exact storeObject_modifiedTcb_replyLinkageFrame st1 st' server.toObjId sTcb
          { sTcb with pendingReceiveReplyCode := 0 } hServerObj rfl
          (fun _ ep hb => ⟨ep, hb⟩) hObjInv1 hStep

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: `endpointSendDual` **establishes** `replyCallerLinkageReciprocal`
from the pre-state. Neither arm creates or consumes a caller↔Reply edge, so the
whole proof is a linkage *frame*; the only obligation is that each rewritten
thread is unlinked.

* Rendezvous: the receiver is the `receiveQ` **head**, so
  `queueHeadBlockedConsistent` puts it at `.blockedOnReceive`.
* Block: the sender is the running syscall caller, which `hSenderNotReply` puts
  outside `.blockedOnReply`.

A thread that is not `.blockedOnReply` carries no reply object
(`replyCallerLinkageReciprocal.unlinkedOfNotBlockedOnReply`), so in both arms the
rewritten thread is invisible to the conjunct. -/
theorem endpointSendDual_preserves_replyCallerLinkageReciprocal
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hInv : replyCallerLinkageReciprocal st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
  refine replyCallerLinkageReciprocal_of_frame ?_ hInv
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some headTid =>
        simp only [hHead] at hStep
        cases hSnd : st.getTcb? sender with
        | none => simp [hSnd] at hStep
        | some _ =>
          simp only [hSnd] at hStep
          cases hPop : endpointQueuePopHead endpointId true st with
          | error e => simp [hPop] at hStep
          | ok popRes =>
            obtain ⟨receiver, popTcb, st1⟩ := popRes
            simp only [hPop] at hStep
            have hF1 := endpointQueuePopHead_replyLinkageFrame endpointId true st st1 receiver
              popTcb hObjInv hPop
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st st1
              receiver popTcb hObjInv hPop
            -- the popped receiver was the `receiveQ` head, hence `.blockedOnReceive`
            have hIsHead : ep.recvHead = some receiver :=
              endpointQueuePopHead_returns_head endpointId true st ep receiver st1 hObj hPop
            have hRecvUnlinked : ∀ tcb, st.objects[receiver.toObjId]? = some (.tcb tcb) →
                tcb.replyObject = none := by
              intro tcb hTcb
              refine hInv.unlinkedOfNotBlockedOnReply hTcb (fun epx hb => ?_)
              have := (hQHBC endpointId ep receiver tcb hObj hTcb).1 hIsHead
              rw [this] at hb; cases hb
            cases hRecv : storeTcbReceiveComplete st1 receiver (some (sendPayloadMessage st sender payload)) with
            | error e => simp [hRecv] at hStep
            | ok st2 =>
              simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              refine (hF1.trans (storeTcbReceiveComplete_replyLinkageFrame_of_unlinked st1 st2
                receiver (some (sendPayloadMessage st sender payload)) (hF1.unlinked_forward hRecvUnlinked) hObjInv1 hRecv)).trans ?_
              exact replyLinkageFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 receiver)
      | none =>
        simp only [hHead] at hStep
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hEnq] at hStep
        | ok st1 =>
          simp only [hEnq] at hStep
          have hF1 := endpointQueueEnqueue_replyLinkageFrame endpointId false sender st st1
            hObjInv hEnq
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender
            st st1 hObjInv hEnq
          have hSenderUnlinked : ∀ tcb, st.objects[sender.toObjId]? = some (.tcb tcb) →
              tcb.replyObject = none :=
            fun tcb hTcb => hInv.unlinkedOfNotBlockedOnReply hTcb (hSenderNotReply tcb hTcb)
          cases hStore : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            refine (hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked st1 st2
              sender (.blockedOnSend endpointId) none
              (hF1.unlinked_forward hSenderUnlinked) hObjInv1 hStore)).trans ?_
            exact ((replyLinkageFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 sender)).trans (replyLinkageFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _)))

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: `endpointCall` **establishes** `replyCallerLinkageReciprocal`
from the pre-state.

The blocking branch is a pure frame (the caller becomes `.blockedOnCall`, never
linked). The rendezvous branch is a frame **up to the link**: pop, ready the
receiver (the `receiveQ` head, hence `.blockedOnReceive` and so unlinked), wake
it, and block the caller `.blockedOnReply` (unlinked by `hCallerNotReply`) — none
of which touches a caller↔Reply edge. `linkServerStashedReply` then *creates*
exactly one, reciprocally, and its `.blockedOnReply` obligation on the caller is
**derived** from the store immediately before it rather than assumed. -/
theorem endpointCall_preserves_replyCallerLinkageReciprocal
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt)
    (hInv : replyCallerLinkageReciprocal st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
  have hCallerUnlinked : ∀ tcb, st.objects[caller.toObjId]? = some (.tcb tcb) →
      tcb.replyObject = none :=
    fun tcb hTcb => hInv.unlinkedOfNotBlockedOnReply hTcb (hCallerNotReply tcb hTcb)
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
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
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hF1 := endpointQueuePopHead_replyLinkageFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hIsHead : ep.recvHead = some pair.1 :=
              endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hObj hPop
            have hRecvUnlinked : ∀ tcb, st.objects[pair.1.toObjId]? = some (.tcb tcb) →
                tcb.replyObject = none := by
              intro tcb hTcb
              refine hInv.unlinkedOfNotBlockedOnReply hTcb (fun epx hb => ?_)
              have := (hQHBC endpointId ep pair.1 tcb hObj hTcb).1 hIsHead
              rw [this] at hb; cases hb
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              have hObjInv2 := storeTcbReceiveComplete_preserves_objects_invExt pair.2.2 st2 pair.1 _ hObjInv1 hMsg
              have hF2 := hF1.trans (storeTcbReceiveComplete_replyLinkageFrame_of_unlinked pair.2.2 st2
                pair.1 (some (sendPayloadMessage st caller payload)) (hF1.unlinked_forward hRecvUnlinked) hObjInv1 hMsg)
              have hF3 := (hF2.trans (replyLinkageFrame.of_objectsAgreeOffRunLinks
                ((removeRunnable_objectsAgreeOffRunLinks _ caller).trans
                  (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1)))).trans
                (replyLinkageFrame.of_readViewAgreement (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                  (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _ hObjInv2))))
              exact replyCallerLinkageReciprocal_of_frame hF3 hInv
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hF1 := endpointQueuePopHead_replyLinkageFrame endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hIsHead : ep.recvHead = some pair.1 :=
            endpointQueuePopHead_returns_head endpointId true st ep pair.1 pair.2.2 hObj hPop
          have hRecvUnlinked : ∀ tcb, st.objects[pair.1.toObjId]? = some (.tcb tcb) →
              tcb.replyObject = none := by
            intro tcb hTcb
            refine hInv.unlinkedOfNotBlockedOnReply hTcb (fun epx hb => ?_)
            have := (hQHBC endpointId ep pair.1 tcb hObj hTcb).1 hIsHead
            rw [this] at hb; cases hb
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg
            have hF2 := hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
              pair.2.2 st2 pair.1 .ready (some (sendPayloadMessage st caller payload)) (hF1.unlinked_forward hRecvUnlinked) hObjInv1 hMsg)
            have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
            have hF3 := hF2.trans (replyLinkageFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt (ensureRunnable st2 pair.1) st4 caller (.blockedOnReply endpointId) none hObjInvEns hIpc
              have hF4 := hF3.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
                (ensureRunnable st2 pair.1) st4 caller (.blockedOnReply endpointId) none
                (hF3.unlinked_forward hCallerUnlinked) hObjInvEns hIpc)
              have hRecip4 : replyCallerLinkageReciprocal st4 :=
                replyCallerLinkageReciprocal_of_frame hF4 hInv
              -- the blocking store is what makes the caller `.blockedOnReply`, so the
              -- link's precondition is derived from it, not assumed.
              have hCallerBlk4 : ∀ tc, st4.getTcb? caller = some tc →
                  ∃ (epx : SeLe4n.ObjId),
                    tc.ipcState = .blockedOnReply epx := by
                intro tc hGet
                exact ⟨endpointId,
                  storeTcbIpcStateAndMessage_ipcState_eq (ensureRunnable st2 pair.1) st4 caller
                    (.blockedOnReply endpointId) none hObjInvEns hIpc tc
                    ((getTcb?_eq_some_iff st4 caller tc).mp hGet)⟩
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hRecip5 : replyCallerLinkageReciprocal st5 :=
                  linkServerStashedReply_establishes_replyCallerLinkageReciprocal st4 st5 caller
                    pair.1 (modifyTcb_ok_link_ne hIpc) hObjInv4 hRecip4 hCallerBlk4 hLink
                exact replyCallerLinkageReciprocal_of_frame
                  (replyLinkageFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st5 caller)) hRecip5
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
          have hF1 := endpointQueueEnqueue_replyLinkageFrame endpointId false caller st st1 hObjInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            refine replyCallerLinkageReciprocal_of_frame ?_ hInv
            refine (hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
              st1 st2 caller (.blockedOnCall endpointId) none
              (hF1.unlinked_forward hCallerUnlinked) hObjInv1 hMsg)).trans ?_
            exact ((replyLinkageFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 caller)).trans (replyLinkageFrame.of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _)))

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: `endpointReceiveDual` **establishes** `replyCallerLinkageReciprocal`
from the pre-state.

Three branches, and only one touches the linkage. The **Call** rendezvous blocks
the dequeued caller `.blockedOnReply` and links it to the server-supplied Reply —
`linkCallerReply` creates exactly one reciprocal edge, and its `.blockedOnReply`
obligation on that caller is *derived* from the store immediately before it. The
**Send** rendezvous and the **block** branch are pure linkage frames.

Every rewritten thread is unlinked where it has to be: the dequeued sender is the
`sendQ` **head**, so `queueHeadBlockedConsistent` puts it at `.blockedOnSend` or
`.blockedOnCall`, and the running receiver is `.ready`. The same two facts give
`receiver ≠ sender`, which the Call branch needs — readying the just-linked caller
would tear the edge it had only in the case the two coincide, and they cannot. -/
theorem endpointReceiveDual_preserves_replyCallerLinkageReciprocal
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver senderId : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : replyCallerLinkageReciprocal st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    replyCallerLinkageReciprocal st' := by
  have hRecvUnlinked : ∀ tcb, st.objects[receiver.toObjId]? = some (.tcb tcb) →
      tcb.replyObject = none := by
    intro tcb hTcb
    refine hInv.unlinkedOfNotBlockedOnReply hTcb (fun epx hb => ?_)
    rw [hReceiverReady tcb hTcb] at hb; cases hb
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.sendHead with
      | some _ =>
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hHead, hPop] at hStep
        | ok pair =>
          simp only [hHead, hPop] at hStep
          have hObjInvPop := endpointQueuePopHead_preserves_objects_invExt endpointId false st
            pair.2.2 pair.1 pair.2.1 hObjInv hPop
          have hF1 := endpointQueuePopHead_replyLinkageFrame endpointId false st pair.2.2 pair.1
            pair.2.1 hObjInv hPop
          have hIsHead : ep.sendHead = some pair.1 :=
            endpointQueuePopHead_returns_head endpointId false st ep pair.1 pair.2.2 hObj hPop
          have hSenderPre : st.objects[pair.1.toObjId]? = some (.tcb pair.2.1) :=
            endpointQueuePopHead_returns_pre_tcb endpointId false st ep pair.1 pair.2.1 pair.2.2 hObj hPop
          have hSenderBlocked : pair.2.1.ipcState = .blockedOnSend endpointId ∨
              pair.2.1.ipcState = .blockedOnCall endpointId :=
            (hQHBC endpointId ep pair.1 pair.2.1 hObj hSenderPre).2 hIsHead
          have hSenderUnlinked : ∀ tcb, st.objects[pair.1.toObjId]? = some (.tcb tcb) →
              tcb.replyObject = none := by
            intro tcb hTcb
            refine hInv.unlinkedOfNotBlockedOnReply hTcb (fun epx hb => ?_)
            rw [hSenderPre] at hTcb
            obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb.symm)
            rcases hSenderBlocked with h | h <;> rw [h] at hb <;> cases hb
          have hRecvNeSender : receiver.toObjId ≠ pair.1.toObjId := by
            intro hEq
            have hR : st.objects[receiver.toObjId]? = some (.tcb pair.2.1) := by
              rw [hEq]; exact hSenderPre
            have := hReceiverReady pair.2.1 hR
            rcases hSenderBlocked with h | h <;> rw [this] at h <;> cases h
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
                have hObjInvMsg := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2
                  pair.1 .ready none hObjInvPop hMsg
                have hF2 := hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
                  pair.2.2 st2 pair.1 .ready none (hF1.unlinked_forward hSenderUnlinked) hObjInvPop hMsg)
                have hObjInvEns : (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)).objects.invExt := by
                  exact SystemState.updateTcb_preserves_objects_invExt st2 pair.1 ((TCB.inactiveAfterCall true)) hObjInvMsg
                have hF3 := hF2.trans (replyLinkageFrame.of_readViewAgreement
                  (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true hObjInvMsg))
                revert hStep
                cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready
                    (some (blockedSenderMessage pair.2.2 pair.1 pair.2.1)) with
                | error _ => simp
                | ok st4 =>
                  exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                    replyCallerLinkageReciprocal_of_frame
                      (hF3.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
                        (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) st4 receiver .ready (some (blockedSenderMessage pair.2.2 pair.1 pair.2.1))
                        (hF3.unlinked_forward hRecvUnlinked) hObjInvEns hPend)) hInv
            rw [ite_eq_left hLk] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1
                (.blockedOnReply endpointId) none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2
                pair.1 _ none hObjInvPop hMsg
              have hF2 := hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
                pair.2.2 st2 pair.1 (.blockedOnReply endpointId) none
                (hF1.unlinked_forward hSenderUnlinked) hObjInvPop hMsg)
              have hRecip2 : replyCallerLinkageReciprocal st2 :=
                replyCallerLinkageReciprocal_of_frame hF2 hInv
              have hSenderBlk2 : ∀ tc, st2.getTcb? pair.1 = some tc →
                  ∃ (epx : SeLe4n.ObjId),
                    tc.ipcState = .blockedOnReply epx := by
                intro tc hGet
                exact ⟨endpointId,
                  storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1
                    (.blockedOnReply endpointId) none hObjInvPop hMsg tc
                    ((getTcb?_eq_some_iff st2 pair.1 tc).mp hGet)⟩
              cases hReplyId : replyId with
              | none => simp [hReplyId] at hStep
              | some rid =>
                simp only [hReplyId] at hStep
                cases hLink : SystemState.linkCallerReply pair.1 rid st2 with
                | error e => simp [hLink] at hStep
                | ok pLink =>
                  obtain ⟨_, stLinked⟩ := pLink
                  simp only [hLink] at hStep
                  have hObjInvLink := linkCallerReply_preserves_objects_invExt st2 stLinked pair.1
                    rid hObjInvMsg hLink
                  have hRecipLink : replyCallerLinkageReciprocal stLinked :=
                    linkCallerReply_establishes_replyCallerLinkageReciprocal st2 stLinked pair.1 rid
                      (endpointQueuePopHead_ok_link_ne hPop) hRecip2 hObjInvMsg hSenderBlk2 hLink
                  -- the receiver is neither the linked caller nor the Reply's slot, so
                  -- its `replyObject` frames all the way back to the pre-state.
                  have hRecvUnlinkedLink : ∀ tcb,
                      stLinked.objects[receiver.toObjId]? = some (.tcb tcb) →
                      tcb.replyObject = none := by
                    intro tcb hTcb
                    have hNeR : receiver.toObjId ≠ rid.toObjId := by
                      intro hEq
                      obtain ⟨⟨r0, hGetR, hFree⟩, _⟩ :=
                        linkCallerReply_pre st2 stLinked pair.1 rid hObjInvMsg hLink
                      have hReplyObj : stLinked.objects[rid.toObjId]? =
                          some (.reply { r0 with callerCode := SeLe4n.ThreadId.linkCode (some pair.1) }) :=
                        (getReply?_eq_some_iff stLinked rid _).mp
                          (linkCallerReply_getReply?_caller_some st2 pair.1 rid r0 hObjInvMsg hGetR
                            stLinked hLink)
                      rw [hEq, hReplyObj] at hTcb; cases hTcb
                    rw [linkCallerReply_objects_frame st2 stLinked pair.1 rid hObjInvMsg hLink
                      receiver.toObjId hNeR hRecvNeSender] at hTcb
                    exact hF2.unlinked_forward hRecvUnlinked tcb hTcb
                  revert hStep
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready
                      (some (blockedSenderMessage pair.2.2 pair.1 pair.2.1)) with
                  | error _ => simp
                  | ok st4 =>
                    exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                      replyCallerLinkageReciprocal_of_frame
                          (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked stLinked st4
                            receiver .ready (some (blockedSenderMessage pair.2.2 pair.1 pair.2.1)) hRecvUnlinkedLink hObjInvLink hPend)
                          hRecipLink
          | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
            | blockedOnReply _ =>
            simp only [hSenderIpc] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2
                pair.1 .ready none hObjInvPop hMsg
              have hF2 := hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
                pair.2.2 st2 pair.1 .ready none (hF1.unlinked_forward hSenderUnlinked) hObjInvPop hMsg)
              have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := by
                exact ensureRunnable_objects_invExt _ _ (by assumption)
              have hF3 := hF2.trans (replyLinkageFrame.of_objectsAgreeOffRunLinks
                (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1))
              revert hStep
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready
                  (some (blockedSenderMessage pair.2.2 pair.1 pair.2.1)) with
              | error _ => simp
              | ok st4 =>
                exact fun h => (Prod.mk.inj (Except.ok.inj h)).2 ▸
                  replyCallerLinkageReciprocal_of_frame
                    (hF3.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
                      (ensureRunnable st2 pair.1) st4 receiver .ready (some (blockedSenderMessage pair.2.2 pair.1 pair.2.1))
                      (hF3.unlinked_forward hRecvUnlinked) hObjInvEns hPend)) hInv
      | none =>
        simp only [hHead] at hStep
        cases hClean : cleanupPreReceiveDonationChecked st receiver with
        | error e => simp [hClean] at hStep
        | ok stClean =>
          simp only [hClean] at hStep
          have hCleanEq : cleanupPreReceiveDonation st receiver = stClean :=
            cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hClean
          have hFC : replyLinkageFrame st stClean := by
            rw [← hCleanEq]; exact cleanupPreReceiveDonation_replyLinkageFrame st receiver hObjInv
          have hObjInvC : stClean.objects.invExt := by
            rw [← hCleanEq]
            exact cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          cases hEnq : endpointQueueEnqueue endpointId true receiver stClean with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver
              stClean st1 hObjInvC hEnq
            have hF1 := hFC.trans (endpointQueueEnqueue_replyLinkageFrame endpointId true receiver
              stClean st1 hObjInvC hEnq)
            cases hBlk : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hBlk] at hStep
            | ok st2 =>
              simp only [hBlk] at hStep
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver
                _ none hObjInv1 hBlk
              have hF2 := hF1.trans (storeTcbIpcStateAndMessage_replyLinkageFrame_of_unlinked
                st1 st2 receiver (.blockedOnReceive endpointId) none
                (hF1.unlinked_forward hRecvUnlinked) hObjInv1 hBlk)
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, rfl⟩ := hStep
                refine replyCallerLinkageReciprocal_of_frame ?_ hInv
                exact hF2.trans (replyLinkageFrame.of_objectsAgreeOffRunLinks
                  (removeRunnable_objectsAgreeOffRunLinks st2 receiver))
              | some rTcb =>
                simp only [hGetR] at hStep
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
                  obtain ⟨_, rfl⟩ := hStep
                  refine replyCallerLinkageReciprocal_of_frame ?_ hInv
                  refine (hF2.trans ((recordReplyStasher_replyLinkageFrame hObjInv2).trans (storeObject_modifiedTcb_replyLinkageFrame _ stStashed
                    receiver.toObjId rTcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId }
                    ((SystemState.recordReplyStasher_getElem?_tcb_iff st2
                      (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2).mpr ((getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR)) rfl
                    (fun _ epx hb => ⟨epx, hb⟩) hObjInv2r hStash))).trans ?_
                  exact replyLinkageFrame.of_objectsAgreeOffRunLinks
                    (removeRunnable_objectsAgreeOffRunLinks stStashed receiver)

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.9: `notificationSignal` **establishes** `replyCallerLinkageReciprocal`
from the pre-state. It writes the notification object and, on the wake path, the
head waiter (`.ready`, the badge in its badge register). That waiter is a wait-queue member, so
`waitRingsConsistent` puts it at `.blockedOnNotification`; a thread that
is not `.blockedOnReply` carries no reply object, so readying it is invisible to
both clauses. -/
theorem notificationSignal_preserves_replyCallerLinkageReciprocal
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hNWC : waitRingsConsistent st)
    (hInv : replyCallerLinkageReciprocal st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
  refine replyCallerLinkageReciprocal_of_frame ?_ hInv
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      simp only [hWaiters] at hStep
      -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
        (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hF1 := storeObject_notification_replyLinkageFrame _ st1 notificationId ntfn _
          hObjD hD.2.1 hSO
        have hObjInv1 := storeObject_preserves_objects_invExt _ st1 notificationId _ hD.2.1 hSO
        obtain ⟨wTcb0, hWTcb0, hWIpc0⟩ :=
          waitHead_blocked_of_waitRingsConsistent hNWC hObj hWaiters
        obtain ⟨wTcb, hWTcb, hWr⟩ := hD.tcb_fwd hWTcb0
        have hNe : waiter.toObjId ≠ notificationId := by
          intro hEq; rw [hEq] at hWTcb; rw [hObjD] at hWTcb; simp at hWTcb
        have hWTcb1 : st1.objects[waiter.toObjId]? = some (.tcb wTcb) := by
          rw [storeObject_objects_ne _ st1 notificationId waiter.toObjId _ hNe hD.2.1 hSO]; exact hWTcb
        have hUnlinked : wTcb.replyObject = none := by
          have h0 := hInv.unlinkedOfNotBlockedOnReply hWTcb0 (fun ep hb => by rw [hWIpc0] at hb; cases hb)
          obtain ⟨_, _, _, _, rfl⟩ := hWr
          exact h0
        split at hStep
        next => contradiction
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          refine (replyLinkageFrame.of_ntfnLinksRewritten hD).trans
            ((hF1.trans (storeTcbSignalWoken_replyLinkageFrame_of_unlinked st1 st2
            waiter _ (fun tcb hTcb1 => by
              rw [hWTcb1] at hTcb1
              obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb1)
              exact hUnlinked) hObjInv1 hSM)).trans ?_)
          exact (replyLinkageFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks _ waiter))
    | none =>
      simp only [hWaiters] at hStep
      split at hStep
      all_goals
        exact storeObject_notification_replyLinkageFrame st st' notificationId ntfn _
          hObj hObjInv hStep
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.9: `notificationWait` **establishes** `replyCallerLinkageReciprocal`.
Deliver branch: the notification store plus a `.ready` write on the waiter. Block
branch: the notification store plus the atomic `.blockedOnNotification` +
`pendingMessage := none` write, then a deschedule. Either way the only rewritten
thread is the running waiter, which `hWaiterNotReply` puts outside the linkage. -/
theorem notificationWaitPark_preserves_replyCallerLinkageReciprocal
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (result : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : replyCallerLinkageReciprocal st)
    (hWaiterNotReply : ∀ (tcb : TCB), st.objects[waiter.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : notificationWaitPark notificationId waiter st = .ok (result, st')) :
    replyCallerLinkageReciprocal st' := by
  have hUnlinked : ∀ tcb, st.objects[waiter.toObjId]? = some (.tcb tcb) → tcb.replyObject = none :=
    fun tcb hTcb => hInv.unlinkedOfNotBlockedOnReply hTcb (hWaiterNotReply tcb hTcb)
  refine replyCallerLinkageReciprocal_of_frame ?_ hInv
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    split at hStep
    · -- deliver branch: badge consumed, waiter readied
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hF1 := storeObject_notification_replyLinkageFrame st st1 notificationId ntfn _
          hObj hObjInv hSO
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        have hStored := storeObject_objects_eq st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          refine hF1.trans (storeTcbIpcState_replyLinkageFrame_of_unlinked st1 st2 waiter .ready
            (fun tcb hTcb1 => ?_) hObjInv1 hSI)
          -- the waiter's slot holds a TCB after the notification store, so it is
          -- not the notification's slot, and the lookup reads back to `st`.
          have hNe : waiter.toObjId ≠ notificationId := by
            intro hEq; rw [hEq, hStored] at hTcb1; cases hTcb1
          exact hUnlinked tcb (by
            rwa [storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNe hObjInv hSO] at hTcb1)
    · -- block branch
      split at hStep
      · contradiction
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction
        · split at hStep
          next => contradiction
          next st1 hSO =>
            have hF1 := storeObject_notification_replyLinkageFrame st st1 notificationId ntfn _
              hObj hObjInv hSO
            have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
            have hWaiterObj : st.objects[waiter.toObjId]? = some (.tcb waiterTcb) :=
              lookupTcb_some_objects st waiter waiterTcb hLookup
            have hNeWN : waiter.toObjId ≠ notificationId := by
              intro h; rw [h, hObj] at hWaiterObj; simp at hWaiterObj
            have hOrig1 : st1.objects[waiter.toObjId]? = some (.tcb waiterTcb) := by
              rw [storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNeWN hObjInv hSO]
              exact hWaiterObj
            split at hStep
            next => contradiction
            next st2 hSI =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              refine (hF1.trans (storeTcbIpcStateAndMessage_fromTcb_replyLinkageFrame_of_unlinked
                st1 st2 waiter waiterTcb _ none hOrig1 (hUnlinked waiterTcb hWaiterObj)
                hObjInv1 hSI)).trans ?_
              exact replyLinkageFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 waiter)
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- IPC de-threading D6: `notificationSignal` preserves `donationOwnerValid` (binding-free,
SchedContext-free; owner witnesses survive via `notificationSignal_donationOwnerFrame`). -/
theorem notificationSignal_preserves_donationOwnerValid
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hNWC : waitRingsConsistent st)
    (hInv : donationOwnerValid st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    donationOwnerValid st' :=
  donationOwnerValid_of_frames
    (notificationSignal_sameSchedContextBindings st st' notificationId badge hObjInv hStep)
    (notificationSignal_donationOwnerFrame st st' notificationId badge hObjInv hNWC hStep)
    hInv

open SeLe4n.Model.SystemState in
/-- D5: `notificationWait` frames `timeoutBudgetFrame` — it writes only the notification object and
the waiter's `ipcState` (`.ready` deliver / `.blockedOnNotification` block) plus a scheduler
dequeue, none of which touch any TCB's `timeoutBudget`. -/
theorem notificationWaitPark_timeoutBudgetFrame
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    timeoutBudgetFrame st st' := by
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    split at hStep
    · split at hStep
      next => contradiction
      next st1 hSO =>
        have hF1 := storeObject_nonTcb_timeoutBudgetFrame st st1 notificationId (.notification _)
          (fun _ => by simp) hObjInv hSO
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact hF1.trans (storeTcbIpcState_timeoutBudgetFrame st1 st2 waiter .ready hObjInv1 hSI)
    · split at hStep
      · contradiction
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction
        · split at hStep
          next => contradiction
          next st1 hSO =>
            have hF1 := storeObject_nonTcb_timeoutBudgetFrame st st1 notificationId (.notification _)
              (fun _ => by simp) hObjInv hSO
            have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
            have hWaiterObj : st.objects[waiter.toObjId]? = some (.tcb waiterTcb) :=
              lookupTcb_some_objects st waiter waiterTcb hLookup
            have hNeWN : waiter.toObjId ≠ notificationId := by
              intro h; rw [h, hObj] at hWaiterObj; simp at hWaiterObj
            have hOrig1 : st1.objects[waiter.toObjId]? = some (.tcb waiterTcb) := by
              rw [storeObject_objects_ne st st1 notificationId waiter.toObjId _ hNeWN hObjInv hSO]
              exact hWaiterObj
            split at hStep
            next => contradiction
            next st2 hSI =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact (hF1.trans (storeTcbIpcStateAndMessage_fromTcb_timeoutBudgetFrame st1 st2 waiter waiterTcb
                (.blockedOnNotification notificationId) none hOrig1 hObjInv1 hSI)).trans
                (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 waiter))
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `notificationWait` preserves `blockedThreadTimeoutConsistent` from the
pre-state `allTimeoutBudgetsNone`. -/
theorem notificationWaitPark_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (notificationWaitPark_timeoutBudgetFrame st st' notificationId waiter badge hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D5: `notificationSignal` frames `timeoutBudgetFrame` — writes only the notification object and
(when a waiter is present) the woken head waiter's `ipcState`/message plus a scheduler enqueue. -/
theorem notificationSignal_timeoutBudgetFrame
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      simp only [hWaiters] at hStep
      -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
        (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hF1 := storeObject_nonTcb_timeoutBudgetFrame _ st1 notificationId (.notification _)
          (fun _ => by simp) hD.2.1 hSO
        have hObjInv1 := storeObject_preserves_objects_invExt _ st1 notificationId _ hD.2.1 hSO
        split at hStep
        next => contradiction
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact (timeoutBudgetFrame.of_ntfnLinksRewritten hD).trans
            ((hF1.trans (storeTcbSignalWoken_timeoutBudgetFrame st1 st2 waiter _
              hObjInv1 hSM)).trans
              (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks _ waiter)))
    | none =>
      simp only [hWaiters] at hStep
      split at hStep
      all_goals
        exact storeObject_nonTcb_timeoutBudgetFrame st st' notificationId (.notification _)
          (fun _ => by simp) hObjInv hStep
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `notificationSignal` preserves `blockedThreadTimeoutConsistent` from the
pre-state `allTimeoutBudgetsNone`. -/
theorem notificationSignal_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (notificationSignal_timeoutBudgetFrame st st' notificationId badge hObjInv hStep) hAll

open SeLe4n.Model.SystemState in
/-- D6: `endpointReply` preserves every TCB's `schedContextBinding` (it unblocks the
target `.ready` and reschedules — no binding write). -/
theorem endpointReply_sameSchedContextBindings
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    sameSchedContextBindings st st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hMsg] at hStep
      | ok st'' =>
        simp only [hMsg] at hStep
        have hMid : sameSchedContextBindings st (ensureRunnable st'' target) :=
          (storeTcbIpcStateAndMessage_sameSchedContextBindings st st'' target .ready (some msg) hObjInv hMsg).trans
            (sameSchedContextBindings.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st'' target))
        have hObjInvMid : (ensureRunnable st'' target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st'' target .ready (some msg) hObjInv hMsg
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact hMid.trans (removeCallerReplyFrame_sameSchedContextBindings _ _ target rid
            hObjInvMid hRm)

open SeLe4n.Model.SystemState in
/-- `endpointReply` is a `kindPreservingWrite`: the delivery store, a link-only wake and
the reply-frame removal. -/
theorem endpointReply_kindPreservingWrite
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hMsg] at hStep
      | ok st'' =>
        simp only [hMsg] at hStep
        have hMid : kindPreservingWrite st (ensureRunnable st'' target) :=
          (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInv hMsg).trans
            ((ensureRunnable_kindPreservingWrite st'' target))
        have hObjInvMid : (ensureRunnable st'' target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st'' target .ready (some msg) hObjInv hMsg
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact (hMid.trans (removeCallerReplyFrame_kindPreservingWrite _ _ target rid
            hObjInvMid hRm))

open SeLe4n.Model.SystemState in
/-- **`endpointReplyRecv` is a `kindPreservingWrite`**: the reply leg's delivery
store, link-only wake and reply-frame removal, then the receive. -/
theorem endpointReplyRecv_kindPreservingWrite
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    kindPreservingWrite st st' := by
  unfold endpointReplyRecv at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      revert hStep
      cases hMsg : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp
      | ok stReplied =>
        simp only
        have hObjInvR := storeTcbIpcStateAndMessage_preserves_objects_invExt st stReplied
          replyTarget _ _ hObjInv hMsg
        have hF1 := (storeTcbIpcStateAndMessage_kindPreservingWrite hObjInv hMsg).trans
          (ensureRunnable_kindPreservingWrite stReplied replyTarget)
        have hObjInvE : (ensureRunnable stReplied replyTarget).objects.invExt :=
          ensureRunnable_objects_invExt _ _ (by assumption)
        cases hRO : tcb.replyObject with
        | none =>
          simp only
          cases hRecv : endpointReceiveDual endpointId receiver replyId
              ((ensureRunnable stReplied replyTarget)) with
          | error e => simp
          | ok pair =>
            intro hStep
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            exact (hF1).trans (endpointReceiveDual_kindPreservingWrite
              _ pair.2 endpointId receiver pair.1 replyId
              (hObjInvE) hRecv)
        | some rid =>
          cases hCons : removeCallerReplyFrame replyTarget rid
              (ensureRunnable stReplied replyTarget) with
          | error e => simp [hCons]
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons]
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget
              rid hObjInvE hCons
            have hF13 := hF1.trans (removeCallerReplyFrame_kindPreservingWrite _ _ replyTarget
              rid hObjInvE hCons)
            cases hRecv : endpointReceiveDual endpointId receiver replyId
                (st3) with
            | error e => simp
            | ok pair =>
              intro hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact (hF13).trans (endpointReceiveDual_kindPreservingWrite (st3) pair.2 endpointId
                receiver pair.1 replyId (hObjInv3) hRecv)
open SeLe4n.Model.SystemState in
/-- WS-RR RR3.12: a `storeObject` that rewrites a single TCB, keeping its
`schedContextBinding`, frames the donation-owner side **relaxed at that thread**.

This is the store `storeObject_modifiedTcb_donationOwnerFrame` cannot cover: that
one needs the rewritten thread not to be `.blockedOnReply` in the pre-state, which
is exactly false for the thread a reply answers. Relaxing at the rewritten thread
is what removes the side condition. -/
theorem storeObject_wokenTcb_donationOwnerFrameExcept
    (st st' : SystemState) (woken : SeLe4n.ThreadId) (origTcb newTcb : TCB)
    (hOrig : st.objects[woken.toObjId]? = some (.tcb origTcb))
    (hBindEq : newTcb.schedContextBinding = origTcb.schedContextBinding)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject woken.toObjId (.tcb newTcb) st = .ok ((), st')) :
    donationOwnerFrameExcept st st' woken := by
  constructor
  · intro scId sc hSc
    by_cases h : scId.toObjId = woken.toObjId
    · rw [h, hOrig] at hSc; simp at hSc
    · rw [storeObject_objects_ne st st' woken.toObjId scId.toObjId _ h hObjInv hStore]; exact ⟨sc, hSc, rfl⟩
  · intro t tcb hTcb
    by_cases h : t.toObjId = woken.toObjId
    · rw [h, hOrig] at hTcb
      obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb)
      refine ⟨newTcb, ?_, hBindEq, Or.inl (SeLe4n.ThreadId.toObjId_injective t woken h)⟩
      rw [h, storeObject_objects_eq st st' woken.toObjId _ hObjInv hStore]
    · exact ⟨tcb,
        by rw [storeObject_objects_ne st st' woken.toObjId t.toObjId _ h hObjInv hStore]; exact hTcb,
        rfl, Or.inr rfl⟩

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.12: `storeTcbIpcStateAndMessage` frames the donation-owner side relaxed
at the thread it rewrites — the `ipcState`/message write keeps `schedContextBinding`. -/
theorem storeTcbIpcStateAndMessage_donationOwnerFrameExcept
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    donationOwnerFrameExcept st st' tid := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId
        (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      exact storeObject_wokenTcb_donationOwnerFrameExcept st st'' tid tcb
        (TCB.setIpcState { tcb with pendingMessage := msg } ipc)
        (lookupTcb_some_objects st tid tcb hL) rfl hObjInv hSO

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.12: `consumeCallerReply` frames the donation-owner side relaxed at any
thread — it preserves both `schedContextBinding` and `ipcState` on every TCB, so the
relaxation is never used. -/
theorem consumeCallerReply_donationOwnerFrameExcept
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (woken : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.consumeCallerReply caller rid st = .ok ((), st')) :
    donationOwnerFrameExcept st st' woken := by
  have hNT := consumeCallerReply_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  have hBwd := consumeCallerReply_tcb_backward st st' caller rid hObjInv hStep
  refine donationOwnerFrameExcept.of_tcbForward ?_ ?_
  · intro scId sc hSc
    exact (hNT scId.toObjId (.schedContext sc)
      (fun _ => by exact KernelObject.noConfusion)
      (fun _ => by exact KernelObject.noConfusion)).mpr hSc
  · intro t tcb hTcb
    obtain ⟨tx, hTx, hIS, _, _, _, hSCB, _⟩ := hBwd t.toObjId tcb hTcb
    exact ⟨tx, hTx, hSCB, hIS⟩

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: and the donation-owner frame, at the woken thread. -/
theorem removeCallerReplyFrame_donationOwnerFrameExcept
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (woken : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    donationOwnerFrameExcept st st' woken := by
  rw [removeCallerReplyFrame_eq] at hStep
  exact (donationOwnerFrameExcept.trans
    (cutReplyFrameOutOrSelf_donationOwnerFrameExcept st rid hObjInv woken)
    (consumeCallerReply_donationOwnerFrameExcept _ st' caller rid woken
      (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv) hStep))

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.12: `endpointReply` frames the donation-owner side **relaxed at the
answered caller** — the one thread whose `ipcState` it rewrites (`.blockedOnReply` →
`.ready`). No `schedContextBinding` is written anywhere, so the relaxed frame holds
unconditionally, where the unrelaxed `donationOwnerFrame` cannot: the woken caller
*is* a donation owner on the seL4-MCS path. -/
theorem endpointReply_donationOwnerFrameExcept
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    donationOwnerFrameExcept st st' target := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hMsg] at hStep
      | ok st'' =>
        simp only [hMsg] at hStep
        have hMid : donationOwnerFrameExcept st (ensureRunnable st'' target) target :=
          (storeTcbIpcStateAndMessage_donationOwnerFrameExcept st st'' target .ready
            (some msg) hObjInv hMsg).trans
            (donationOwnerFrameExcept.of_objectsAgreeOffRunLinks
              (ensureRunnable_objectsAgreeOffRunLinks st'' target))
        have hObjInvMid : (ensureRunnable st'' target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st'' target .ready
            (some msg) hObjInv hMsg
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact hMid.trans (removeCallerReplyFrame_donationOwnerFrameExcept _ _ target rid
            target hObjInvMid hRm)

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.12: `endpointReply` **establishes** `donationOwnerValid` relaxed at the
answered caller, from the pre-state's unrelaxed invariant. This replaces the
post-state `hDOV'` the reply bundles used to thread: it is derived, not assumed, and
it is true on the donating path, where `donationOwnerValid` of the same state is
not. -/
theorem endpointReply_establishes_donationOwnerValidExcept
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : donationOwnerValid st)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    donationOwnerValidExcept st' target :=
  donationOwnerValidExcept_of_frames
    (endpointReply_sameSchedContextBindings st st' replier target msg hObjInv hStep)
    (endpointReply_donationOwnerFrameExcept st st' replier target msg hObjInv hStep)
    hInv

open SeLe4n.Model.SystemState in
/-- D5: `endpointReply` frames `timeoutBudgetFrame` — it unblocks the reply target `.ready` (an
ipcState/message write) + reschedule, neither touching any `timeoutBudget`. -/
theorem endpointReply_timeoutBudgetFrame
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    timeoutBudgetFrame st st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hMsg] at hStep
      | ok st'' =>
        simp only [hMsg] at hStep
        have hMid : timeoutBudgetFrame st (ensureRunnable st'' target) :=
          (storeTcbIpcStateAndMessage_timeoutBudgetFrame st st'' target .ready (some msg)
            hObjInv hMsg).trans
            (timeoutBudgetFrame.of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st'' target))
        have hObjInvMid : (ensureRunnable st'' target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st'' target .ready (some msg) hObjInv hMsg
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]; exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact hMid.trans (removeCallerReplyFrame_timeoutBudgetFrame _ _ target rid
            hObjInvMid hRm)

open SeLe4n.Model.SystemState in
/-- IPC de-threading D5: `endpointReply` preserves `blockedThreadTimeoutConsistent` from the
pre-state `allTimeoutBudgetsNone`. -/
theorem endpointReply_preserves_blockedThreadTimeoutConsistent
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hAll : allTimeoutBudgetsNone st)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_frame
    (endpointReply_timeoutBudgetFrame st st' replier target msg hObjInv hStep) hAll

-- WS-SM SM6.D reply-fold (PR #827 review #3):
-- `endpointReply_preserves_blockedOnReplyHasTarget` and
-- `endpointReplyRecv_preserves_blockedOnReplyHasTarget` moved below the late
-- `consumeCallerReply_preserves_blockedOnReplyHasTarget` frame they now peel
-- through — see the folded-peel section above the `ipcInvariantFull` bundles.

/-- IPC de-threading D8: `ipcUnwrapCaps` frames `allPendingMessagesBounded`.
The cap transfer writes only a CNode at the receive slot's CNode; every TCB (hence every
`pendingMessage`) is byte-identical, so a post-state bounded message pulls back to
the same pre-state TCB via `ipcUnwrapCaps_tcb_backward`. -/
theorem ipcUnwrapCaps_preserves_allPendingMessagesBounded
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : allPendingMessagesBounded st)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    allPendingMessagesBounded st' := by
  intro tid tcb m hTcb' hPend
  obtain ⟨t0, h0, hw⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot? st st'
    summary tid.toObjId tcb hObjInv hStep hTcb'
  revert hPend
  exact TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) (hInv tid t0 m h0)

-- ============================================================================
-- IPC de-threading D3 — `pendingReceiveReplyWellFormed` frame family.
--
-- `pendingReceiveReplyWellFormed` is the **2-clause coupling** conjunct:
-- C1: every TCB with `pendingReceiveReply = some rid` is `.blockedOnReceive`
-- AND the Reply `rid` is present with `caller = none`;
-- C2: the stash is **injective** (at most one blocked receiver per `rid`).
-- C1 reads *both* the TCB store (`getTcb?`) and the Reply store (`getReply?`);
-- C2 couples two TCBs. The keystones below split by stored-object kind. The
-- crucial fact making them tractable without a separate kind-stability
-- invariant: a Reply slot and a TCB slot that *coincide* (raw `ObjId.ofNat`)
-- hold disjoint kinds (`.reply` ≠ `.tcb`), so the two accessor facts contradict
-- — hence a TCB store frames every Reply lookup, and vice versa.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- D3 keystone (TCB store): storing `.tcb newTcb` at `tid₀.toObjId` (which held a TCB,
`hOld`) preserves `pendingReceiveReplyWellFormed`, given the new TCB's stash is
well-formed in the pre-state (`hNewC1`: blocked-on-receive + a present free Reply) and
fresh (`hNewC2`: no other thread already stashes it). Reply lookups frame because a
Reply slot cannot coincide with the stored TCB slot. -/
theorem storeObject_tcb_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid₀ : SeLe4n.ThreadId) (oldTcb newTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hOld : st.getTcb? tid₀ = some oldTcb)
    (hInv : pendingReceiveReplyWellFormed st)
    (hNewC1 : ∀ (rid : SeLe4n.ReplyId), newTcb.pendingReceiveReply = some rid →
        (∃ ep, newTcb.ipcState = .blockedOnReceive ep) ∧
        (∃ r, st.getReply? rid = some r ∧ r.caller = none))
    (hNewC2 : ∀ (rid : SeLe4n.ReplyId), newTcb.pendingReceiveReply = some rid →
        ∀ (tid' : SeLe4n.ThreadId) (tcb' : TCB), tid' ≠ tid₀ →
          st.getTcb? tid' = some tcb' → tcb'.pendingReceiveReply ≠ some rid)
    (hNewC3 : ∀ (rid : SeLe4n.ReplyId), newTcb.pendingReceiveReply = some rid →
        ∃ r, st.getReply? rid = some r ∧ SeLe4n.ThreadId.linkIs r.stasherCode tid₀ = true)
    (hStep : storeObject tid₀.toObjId (.tcb newTcb) st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  have hStoredTcb : st'.getTcb? tid₀ = some newTcb := by
    rw [getTcb?_eq_some_iff]
    exact storeObject_objects_eq st st' tid₀.toObjId (.tcb newTcb) hObjInv hStep
  have hFrameTcb : ∀ (tid : SeLe4n.ThreadId), tid ≠ tid₀ → st'.getTcb? tid = st.getTcb? tid := by
    intro tid hne
    unfold getTcb?
    rw [storeObject_objects_ne st st' tid₀.toObjId tid.toObjId (.tcb newTcb)
        (fun h => hne (ThreadId.toObjId_injective tid tid₀ h)) hObjInv hStep]
  have hFrameReply : ∀ (rid : SeLe4n.ReplyId) (r : Reply), st.getReply? rid = some r →
      st'.getReply? rid = some r := by
    intro rid r hr
    have hrObj : st.objects[rid.toObjId]? = some (.reply r) := (getReply?_eq_some_iff st rid r).mp hr
    have hne : rid.toObjId ≠ tid₀.toObjId := by
      intro heq
      have hTcbObj : st.objects[tid₀.toObjId]? = some (.tcb oldTcb) :=
        (getTcb?_eq_some_iff st tid₀ oldTcb).mp hOld
      rw [← heq] at hTcbObj
      rw [hrObj] at hTcbObj
      simp at hTcbObj
    rw [getReply?_eq_some_iff,
      storeObject_objects_ne st st' tid₀.toObjId rid.toObjId (.tcb newTcb) hne hObjInv hStep]
    exact hrObj
  refine ⟨?_, ?_, ?_⟩
  · intro tid tcb rid hTcb hStash
    by_cases h : tid = tid₀
    · subst h
      rw [hStoredTcb] at hTcb
      obtain rfl := Option.some.inj hTcb
      obtain ⟨hBlk, r, hr, hrcaller⟩ := hNewC1 rid hStash
      exact ⟨hBlk, r, hFrameReply rid r hr, hrcaller⟩
    · rw [hFrameTcb tid h] at hTcb
      obtain ⟨hBlk, r, hr, hrcaller⟩ := hInv.1 tid tcb rid hTcb hStash
      exact ⟨hBlk, r, hFrameReply rid r hr, hrcaller⟩
  · intro tid₁ tid₂ tcb₁ tcb₂ rid hTcb₁ hTcb₂ hStash₁ hStash₂
    by_cases h1 : tid₁ = tid₀ <;> by_cases h2 : tid₂ = tid₀
    · rw [h1, h2]
    · subst h1
      rw [hStoredTcb] at hTcb₁; obtain rfl := Option.some.inj hTcb₁
      rw [hFrameTcb tid₂ h2] at hTcb₂
      exact absurd hStash₂ (hNewC2 rid hStash₁ tid₂ tcb₂ h2 hTcb₂)
    · subst h2
      rw [hStoredTcb] at hTcb₂; obtain rfl := Option.some.inj hTcb₂
      rw [hFrameTcb tid₁ h1] at hTcb₁
      exact absurd hStash₁ (hNewC2 rid hStash₂ tid₁ tcb₁ h1 hTcb₁)
    · rw [hFrameTcb tid₁ h1] at hTcb₁
      rw [hFrameTcb tid₂ h2] at hTcb₂
      exact hInv.2.1 tid₁ tid₂ tcb₁ tcb₂ rid hTcb₁ hTcb₂ hStash₁ hStash₂
  · intro tid tcb rid hTcb hStash
    by_cases h : tid = tid₀
    · subst h
      rw [hStoredTcb] at hTcb
      obtain rfl := Option.some.inj hTcb
      obtain ⟨r, hr, hs⟩ := hNewC3 rid hStash
      exact ⟨r, hFrameReply rid r hr, hs⟩
    · rw [hFrameTcb tid h] at hTcb
      obtain ⟨r, hr, hs⟩ := hInv.2.2 tid tcb rid hTcb hStash
      exact ⟨r, hFrameReply rid r hr, hs⟩

open SeLe4n.Model.SystemState in
/-- D3 keystone (Reply store): storing `.reply newR` at `rid₀.toObjId` (which held a Reply,
`hOld`) preserves `pendingReceiveReplyWellFormed`. TCBs are unchanged (a TCB slot cannot
coincide with the stored Reply slot — `.tcb` ≠ `.reply`), so C2 and C1's blocked-half
frame; C1's "free Reply" half needs the stored Reply to be free **iff** it is the one a
blocked receiver stashes (`hNewFree`). -/
theorem storeObject_reply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (rid₀ : SeLe4n.ReplyId) (oldR newR : Reply)
    (hObjInv : st.objects.invExt)
    (hOld : st.getReply? rid₀ = some oldR)
    (hInv : pendingReceiveReplyWellFormed st)
    (hNewFree : (∃ (tid : SeLe4n.ThreadId) (tcb : TCB),
        st.getTcb? tid = some tcb ∧ tcb.pendingReceiveReply = some rid₀) → newR.caller = none)
    (hNewStasher : (∃ (tid : SeLe4n.ThreadId) (tcb : TCB),
        st.getTcb? tid = some tcb ∧ tcb.pendingReceiveReply = some rid₀) →
        newR.stasherCode = oldR.stasherCode)
    (hStep : storeObject rid₀.toObjId (.reply newR) st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  have hFrameTcb : ∀ (tid : SeLe4n.ThreadId), st'.getTcb? tid = st.getTcb? tid := by
    intro tid
    by_cases hEq : tid.toObjId = rid₀.toObjId
    · have hst' : st'.objects[tid.toObjId]? = some (.reply newR) := by
        rw [hEq]; exact storeObject_objects_eq st st' rid₀.toObjId (.reply newR) hObjInv hStep
      have hst : st.objects[tid.toObjId]? = some (.reply oldR) := by
        rw [hEq]; exact (getReply?_eq_some_iff st rid₀ oldR).mp hOld
      unfold getTcb?; rw [hst', hst]
    · unfold getTcb?
      rw [storeObject_objects_ne st st' rid₀.toObjId tid.toObjId (.reply newR) hEq hObjInv hStep]
  refine ⟨?_, ?_, ?_⟩
  · intro tid tcb rid hTcb hStash
    rw [hFrameTcb tid] at hTcb
    obtain ⟨hBlk, r, hr, hrcaller⟩ := hInv.1 tid tcb rid hTcb hStash
    refine ⟨hBlk, ?_⟩
    by_cases hEq : rid = rid₀
    · subst hEq
      exact ⟨newR, by rw [getReply?_eq_some_iff];
                      exact storeObject_objects_eq st st' rid.toObjId (.reply newR) hObjInv hStep,
             hNewFree ⟨tid, tcb, hTcb, hStash⟩⟩
    · refine ⟨r, ?_, hrcaller⟩
      have hrObj : st.objects[rid.toObjId]? = some (.reply r) := (getReply?_eq_some_iff st rid r).mp hr
      rw [getReply?_eq_some_iff,
        storeObject_objects_ne st st' rid₀.toObjId rid.toObjId (.reply newR)
          (fun h => hEq (ReplyId.toObjId_injective rid rid₀ h)) hObjInv hStep]
      exact hrObj
  · intro tid₁ tid₂ tcb₁ tcb₂ rid hTcb₁ hTcb₂ hStash₁ hStash₂
    rw [hFrameTcb tid₁] at hTcb₁
    rw [hFrameTcb tid₂] at hTcb₂
    exact hInv.2.1 tid₁ tid₂ tcb₁ tcb₂ rid hTcb₁ hTcb₂ hStash₁ hStash₂
  · intro tid tcb rid hTcb hStash
    rw [hFrameTcb tid] at hTcb
    obtain ⟨r, hr, hs⟩ := hInv.2.2 tid tcb rid hTcb hStash
    by_cases hEq : rid = rid₀
    · subst hEq
      have hro : r = oldR := Option.some.inj (hr.symm.trans hOld)
      subst hro
      exact ⟨newR, by rw [getReply?_eq_some_iff];
                      exact storeObject_objects_eq st st' rid.toObjId (.reply newR) hObjInv hStep,
             (hNewStasher ⟨tid, tcb, hTcb, hStash⟩) ▸ hs⟩
    · refine ⟨r, ?_, hs⟩
      have hrObj : st.objects[rid.toObjId]? = some (.reply r) := (getReply?_eq_some_iff st rid r).mp hr
      rw [getReply?_eq_some_iff,
        storeObject_objects_ne st st' rid₀.toObjId rid.toObjId (.reply newR)
          (fun h => hEq (ReplyId.toObjId_injective rid rid₀ h)) hObjInv hStep]
      exact hrObj

open SeLe4n.Model.SystemState in
/-- D3 keystone (neither TCB nor Reply): storing a non-TCB, non-Reply object at a slot that
did **not** hold a Reply (`hOldNonReply`) frames the clause. A store may *remove* a TCB
(if `oid` held one), but that only drops a constraint; no TCB is added, and Replies are
untouched. -/
theorem storeObject_nonTcbReply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (oid : SeLe4n.ObjId) (o : KernelObject)
    (hNonTcb : ∀ t, o ≠ .tcb t)
    (hOldNonReply : ∀ r, st.objects[oid]? ≠ some (.reply r))
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : storeObject oid o st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  have frame : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
      st'.getTcb? tid = some tcb → st.getTcb? tid = some tcb := by
    intro tid tcb hTcb
    have hTidNe : tid.toObjId ≠ oid := by
      intro hEq
      have hstore : st'.objects[tid.toObjId]? = some o := by
        rw [hEq]; exact storeObject_objects_eq st st' oid o hObjInv hStep
      rw [getTcb?_eq_some_iff] at hTcb; rw [hstore] at hTcb
      exact (hNonTcb tcb) (Option.some.inj hTcb)
    rw [getTcb?_eq_some_iff] at hTcb ⊢
    rwa [storeObject_objects_ne st st' oid tid.toObjId o hTidNe hObjInv hStep] at hTcb
  refine ⟨?_, ?_, ?_⟩
  · intro tid tcb rid hTcb hStash
    have hTcbSt := frame tid tcb hTcb
    obtain ⟨hBlk, r, hr, hrcaller⟩ := hInv.1 tid tcb rid hTcbSt hStash
    refine ⟨hBlk, r, ?_, hrcaller⟩
    have hrObj : st.objects[rid.toObjId]? = some (.reply r) := (getReply?_eq_some_iff st rid r).mp hr
    have hRidNe : rid.toObjId ≠ oid := by
      intro hEq; rw [hEq] at hrObj; exact (hOldNonReply r) hrObj
    rw [getReply?_eq_some_iff, storeObject_objects_ne st st' oid rid.toObjId o hRidNe hObjInv hStep]
    exact hrObj
  · intro tid₁ tid₂ tcb₁ tcb₂ rid hTcb₁ hTcb₂ hStash₁ hStash₂
    exact hInv.2.1 tid₁ tid₂ tcb₁ tcb₂ rid (frame tid₁ tcb₁ hTcb₁) (frame tid₂ tcb₂ hTcb₂) hStash₁ hStash₂
  · intro tid tcb rid hTcb hStash
    obtain ⟨r, hr, hs⟩ := hInv.2.2 tid tcb rid (frame tid tcb hTcb) hStash
    refine ⟨r, ?_, hs⟩
    have hrObj : st.objects[rid.toObjId]? = some (.reply r) := (getReply?_eq_some_iff st rid r).mp hr
    have hRidNe : rid.toObjId ≠ oid := by
      intro hEq; rw [hEq] at hrObj; exact (hOldNonReply r) hrObj
    rw [getReply?_eq_some_iff, storeObject_objects_ne st st' oid rid.toObjId o hRidNe hObjInv hStep]
    exact hrObj

open SeLe4n.Model.SystemState in
/-- D3: `storeTcbIpcStateAndMessage` (writes `ipcState` + `pendingMessage`; leaves
`pendingReceiveReply` untouched) preserves `pendingReceiveReplyWellFormed`, provided the new
`ipcState` keeps any stashing thread `.blockedOnReceive` (`hStashOk`). The Reply and the
stash itself frame through the keystone; freshness is the pre-state injectivity. -/
theorem storeTcbIpcStateAndMessage_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStashOk : ∀ (tcb : TCB) (rid : SeLe4n.ReplyId), st.getTcb? tid = some tcb →
        tcb.pendingReceiveReply = some rid → ∃ ep, ipc = .blockedOnReceive ep)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOld : st.getTcb? tid = some tcb :=
        (getTcb?_eq_some_iff st tid tcb).mpr (lookupTcb_some_objects st tid tcb hL)
      refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st'' tid tcb
        (TCB.setIpcState { tcb with pendingMessage := msg } ipc) hObjInv hOld hInv ?_ ?_
        (fun rid h => hInv.2.2 tid tcb rid hOld h) hSO
      · intro rid hStash
        have hStashOld : tcb.pendingReceiveReply = some rid := hStash
        obtain ⟨_, hFree⟩ := hInv.1 tid tcb rid hOld hStashOld
        exact ⟨(by simpa using (hStashOk tcb rid hOld hStashOld)), hFree⟩
      · intro rid hStash tid' tcb' hne hTcb' hStash'
        have hStashOld : tcb.pendingReceiveReply = some rid := hStash
        exact hne (hInv.2.1 tid' tid tcb' tcb rid hTcb' hOld hStash' hStashOld)

/-- `storeTcbIpcStateAndMessage_preserves_pendingReceiveReplyWellFormed` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStashOk : ∀ (tcb : TCB) (rid : SeLe4n.ReplyId), st.getTcb? tid = some tcb →
        tcb.pendingReceiveReply = some rid → ∃ ep, ThreadIpcState.ready = .blockedOnReceive ep)
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  unfold storeTcbSignalWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOld : st.getTcb? tid = some tcb :=
        (SystemState.getTcb?_eq_some_iff st tid tcb).mpr (lookupTcb_some_objects st tid tcb hL)
      refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st'' tid tcb
        (TCB.signalWoken badge tcb) hObjInv hOld hInv ?_ ?_
        (fun rid h => hInv.2.2 tid tcb rid hOld h) hSO
      · intro rid hStash
        have hStashOld : tcb.pendingReceiveReply = some rid := hStash
        obtain ⟨_, hFree⟩ := hInv.1 tid tcb rid hOld hStashOld
        exact ⟨(by simpa using (hStashOk tcb rid hOld hStashOld)), hFree⟩
      · intro rid hStash tid' tcb' hne hTcb' hStash'
        have hStashOld : tcb.pendingReceiveReply = some rid := hStash
        exact hne (hInv.2.1 tid' tid tcb' tcb rid hTcb' hOld hStash' hStashOld)

open SeLe4n.Model.SystemState in
/-- Finding F-1: `storeTcbReceiveComplete` (writes `ipcState := .ready`,
`pendingMessage`, **and clears** `pendingReceiveReply := none`) preserves
`pendingReceiveReplyWellFormed` **unconditionally** — the stored TCB carries no
stash (`pendingReceiveReply = none`), so both keystone obligations are vacuous (no
`hStashOk` precondition is required). This is exactly the C1-repair the non-`Call`
receive-completion wakes need: a thread woken to `.ready` no longer stashes a reply,
restoring clause C1 ("only `.blockedOnReceive` threads stash"). -/
theorem storeTcbReceiveComplete_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOld : st.getTcb? tid = some tcb :=
        (getTcb?_eq_some_iff st tid tcb).mpr (lookupTcb_some_objects st tid tcb hL)
      refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st'' tid tcb
        (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready) hObjInv hOld hInv ?_ ?_
        (fun rid h => by simp at h) hSO
      · intro rid hStash; simp at hStash
      · intro rid hStash; simp at hStash

/-- `storeTcbReceiveComplete_preserves_pendingReceiveReplyWellFormed` for the store of a thread a signal wakes (`storeTcbSignalBoundWoken`). -/
theorem storeTcbSignalBoundWoken_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  unfold storeTcbSignalBoundWoken modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.signalBoundWoken badge tcb)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOld : st.getTcb? tid = some tcb :=
        (SystemState.getTcb?_eq_some_iff st tid tcb).mpr (lookupTcb_some_objects st tid tcb hL)
      refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st'' tid tcb
        (TCB.signalBoundWoken badge tcb) hObjInv hOld hInv ?_ ?_
        (fun rid h => by simp [TCB.signalBoundWoken] at h) hSO
      · intro rid hStash; simp [TCB.signalBoundWoken] at hStash
      · intro rid hStash; simp [TCB.signalBoundWoken] at hStash

open SeLe4n.Model.SystemState in
/-- D3: `storeTcbIpcState` analogue of the above (`ipcState` only). -/
theorem storeTcbIpcState_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStashOk : ∀ (tcb : TCB) (rid : SeLe4n.ReplyId), st.getTcb? tid = some tcb →
        tcb.pendingReceiveReply = some rid → ∃ ep, ipc = .blockedOnReceive ep)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOld : st.getTcb? tid = some tcb :=
        (getTcb?_eq_some_iff st tid tcb).mpr (lookupTcb_some_objects st tid tcb hL)
      refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st'' tid tcb
        (tcb.setIpcState ipc) hObjInv hOld hInv ?_ ?_
        (fun rid h => hInv.2.2 tid tcb rid hOld h) hSO
      · intro rid hStash
        have hStashOld : tcb.pendingReceiveReply = some rid := hStash
        obtain ⟨_, hFree⟩ := hInv.1 tid tcb rid hOld hStashOld
        exact ⟨(by simpa using (hStashOk tcb rid hOld hStashOld)), hFree⟩
      · intro rid hStash tid' tcb' hne hTcb' hStash'
        have hStashOld : tcb.pendingReceiveReply = some rid := hStash
        exact hne (hInv.2.1 tid' tid tcb' tcb rid hTcb' hOld hStash' hStashOld)

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- D3: a TCB store that leaves `ipcState` and `pendingReceiveReply` unchanged preserves the
clause unconditionally (covers e.g. the caller-TCB `replyObject` write in `linkCallerReply`). -/
theorem storeObject_tcb_preserveFields_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid₀ : SeLe4n.ThreadId) (oldTcb newTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hOld : st.getTcb? tid₀ = some oldTcb)
    (hSameIpc : newTcb.ipcState = oldTcb.ipcState)
    (hSameStash : newTcb.pendingReceiveReply = oldTcb.pendingReceiveReply)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : storeObject tid₀.toObjId (.tcb newTcb) st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st' tid₀ oldTcb newTcb
    hObjInv hOld hInv ?_ ?_ (fun rid h => hInv.2.2 tid₀ oldTcb rid hOld (hSameStash ▸ h)) hStep
  · intro rid hStash
    rw [hSameStash] at hStash
    obtain ⟨hBlk, hFree⟩ := hInv.1 tid₀ oldTcb rid hOld hStash
    rw [hSameIpc]; exact ⟨hBlk, hFree⟩
  · intro rid hStash tid' tcb' hne hTcb' hStash'
    rw [hSameStash] at hStash
    exact hne (hInv.2.1 tid' tid₀ tcb' oldTcb rid hTcb' hOld hStash' hStash)

open SeLe4n.Model.SystemState in
/-- D3: `consumeReply` (clears `reply.caller` to `none`) preserves the clause — the stored
reply is free, so the Reply keystone's `hNewFree` holds outright. -/
theorem consumeReply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : SystemState.consumeReply rid st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold SystemState.consumeReply at hStep
  cases hGet : st.getReply? rid with
  | none =>
    simp only [hGet, Except.ok.injEq, Prod.mk.injEq] at hStep
    obtain ⟨_, rfl⟩ := hStep; exact hInv
  | some r =>
    simp only [hGet] at hStep
    exact storeObject_reply_preserves_pendingReceiveReplyWellFormed st st' rid r
      r.consumed hObjInv hGet hInv (fun _ => Reply.consumed_caller r)
      (fun _ => Reply.consumed_stasherCode r) hStep

open SeLe4n.Model.SystemState in
/-- D3: `linkReply` (sets `reply.caller := some caller`) preserves the clause provided **no**
blocked receiver stashes `rid` (`hNotStashed`) — otherwise linking would leave a stashed
reply non-free, violating C1. -/
theorem linkReply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hNotStashed : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
        st.getTcb? tid = some tcb → tcb.pendingReceiveReply ≠ some rid)
    (hStep : linkReply rid caller st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold linkReply at hStep
  cases hGet : st.getReply? rid with
  | none => rw [hGet] at hStep; simp at hStep
  | some r =>
    rw [hGet] at hStep
    -- **WS-OD OD5.1**: the freshening guard is a conjunction, so the split is on
    -- it -- a split on the first half alone leaves the `if` unreduced.
    dsimp only at hStep
    cases hFree : (r.isFree && !rid.isReserved) with
    | false => rw [ite_eq_right (by rw [hFree]; decide)] at hStep; cases hStep
    | true =>
      rw [ite_eq_left hFree] at hStep
      refine storeObject_reply_preserves_pendingReceiveReplyWellFormed st st' rid r
        { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) } hObjInv hGet hInv ?_
        (fun _ => rfl) hStep
      intro hex
      obtain ⟨tid, tcb, hTcb, hStash⟩ := hex
      exact absurd hStash (hNotStashed tid tcb hTcb)

open SeLe4n.Model.SystemState in
/-- D3: `linkCallerReply` (sets `reply.caller := some caller` via `linkReply`, then the
inverse forward link `caller.replyObject := some rid` on the caller TCB) preserves the clause
provided **no** blocked receiver stashes `rid` (`hNotStashed`). The `.reply` write is
`linkReply` (delegates to `linkReply_preserves_pendingReceiveReplyWellFormed`); the trailing
caller-TCB store touches only `replyObject`, leaving `ipcState`/`pendingReceiveReply`
unchanged, so it frames the clause via `storeObject_tcb_preserveFields_…`. -/
theorem linkCallerReply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hNotStashed : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
        st.getTcb? tid = some tcb → tcb.pendingReceiveReply ≠ some rid)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hObjInv1 : st1.objects.invExt :=
      SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    -- C1/C2 preserved through the `.reply` link.
    have hInv1 : pendingReceiveReplyWellFormed st1 :=
      linkReply_preserves_pendingReceiveReplyWellFormed st st1 rid caller hObjInv hInv
        hNotStashed hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · -- caller-TCB `replyObject := some rid` write: preserves ipcState + stash.
        exact storeObject_tcb_preserveFields_pendingReceiveReplyWellFormed st1 st'
          caller tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } hObjInv1 hT rfl rfl hInv1 hStep
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- D3: **establishing** a stash — storing a TCB whose only stash is `some rid` establishes
the clause, given the TCB is `.blockedOnReceive` (`hNewBlk`), the Reply `rid` is present and
free (`hFree`), and `rid` is not already stashed by any thread (`hFresh`). This is the
server-first receive path (`pendingReceiveReply := some rid`). -/
theorem storeObject_establishStash_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid₀ : SeLe4n.ThreadId) (oldTcb newTcb : TCB) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hOld : st.getTcb? tid₀ = some oldTcb)
    (hNewStash : newTcb.pendingReceiveReply = some rid)
    (hNewBlk : ∃ ep, newTcb.ipcState = .blockedOnReceive ep)
    (hFree : ∃ r, st.getReply? rid = some r ∧ r.caller = none)
    (hFresh : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
        st.getTcb? tid = some tcb → tcb.pendingReceiveReply ≠ some rid)
    (hRecorded : ∃ r, st.getReply? rid = some r ∧ SeLe4n.ThreadId.linkIs r.stasherCode tid₀ = true)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : storeObject tid₀.toObjId (.tcb newTcb) st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed st st' tid₀ oldTcb newTcb
    hObjInv hOld hInv ?_ ?_ ?_ hStep
  · intro rid' hStash'
    rw [hNewStash] at hStash'
    obtain rfl := Option.some.inj hStash'
    exact ⟨hNewBlk, hFree⟩
  · intro rid' hStash' tid' tcb' _hne hTcb' hStash''
    rw [hNewStash] at hStash'
    obtain rfl := Option.some.inj hStash'
    exact absurd hStash'' (hFresh tid' tcb' hTcb')
  · intro rid' hStash'
    rw [hNewStash] at hStash'
    obtain rfl := Option.some.inj hStash'
    exact hRecorded

open SeLe4n.Model.SystemState in
/-- D3 (stash/ipcState backward): a `storeTcbIpcStateAndMessage st tid ipc msg` write keeps
**every** TCB's `pendingReceiveReply` (it rewrites only `ipcState`/`pendingMessage`), and
leaves every non-target TCB's `ipcState` intact. Pulls a post-state TCB read back to a
pre-state TCB carrying the same stash. -/
theorem storeTcbIpcStateAndMessage_getTcb?_backward
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (y : SeLe4n.ThreadId) (tcY : TCB) (hY : st'.getTcb? y = some tcY) :
    ∃ tc0, st.getTcb? y = some tc0 ∧ tc0.pendingReceiveReply = tcY.pendingReceiveReply ∧
      (y ≠ tid → tc0.ipcState = tcY.ipcState) := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hL : lookupTcb st tid with
  | none => simp [hL] at hStep
  | some tcb =>
    simp only [hL] at hStep
    cases hSO : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hSO] at hStep
    | ok p =>
      obtain ⟨_, st''⟩ := p
      simp only [hSO, Except.ok.injEq] at hStep
      subst hStep
      have hOld : st.objects[tid.toObjId]? = some (.tcb tcb) := lookupTcb_some_objects st tid tcb hL
      by_cases hYt : y = tid
      · subst hYt
        have hStored : st''.objects[y.toObjId]? = some (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) :=
          storeObject_objects_eq st st'' y.toObjId _ hObjInv hSO
        rw [getTcb?_eq_some_iff, hStored] at hY
        obtain rfl := KernelObject.tcb.inj (Option.some.inj hY)
        exact ⟨tcb, (getTcb?_eq_some_iff st y tcb).mpr hOld, rfl, fun h => absurd rfl h⟩
      · have hNe : y.toObjId ≠ tid.toObjId := fun h => hYt (ThreadId.toObjId_injective y tid h)
        have hFrame : st''.objects[y.toObjId]? = st.objects[y.toObjId]? :=
          storeObject_objects_ne st st'' tid.toObjId y.toObjId _ hNe hObjInv hSO
        rw [getTcb?_eq_some_iff, hFrame] at hY
        exact ⟨tcY, (getTcb?_eq_some_iff st y tcY).mpr hY, rfl, fun _ => rfl⟩

open SeLe4n.Model.SystemState in
/-- D3 (crux frame): `linkServerStashedReply caller server` preserves
`pendingReceiveReplyWellFormed` from the **post-deliver** state, where the `server`
is `.ready` but still carries the stash `rid` it set on its earlier server-first
`Recv` — a state that *violates* C1 for the server alone. The composite (i) links
that stash `rid` to the freshly-blocked `caller` (`linkCallerReply`) and (ii) clears
the server's stash, with the **net effect** that `rid` is linked-but-unstashed and
the server is stash-free — so the C1 violation is repaired. Rather than the full
pre-state PRR (false here), the precondition is **PRR-minus-the-server**:

- `hC1Other`: C1 for every thread *other than* `server` (every non-server thread that
  stashes a reply is `.blockedOnReceive` and that reply is present + free);
- `hC2`: C2 (stash injectivity) holds globally;

both of which hold at the post-deliver state because the deliver/block stores only
move `ipcState`/`pendingMessage` (never a stash field) and the caller — known not to
be `.blockedOnReceive` — stashes nothing. The crucial fact discharging C1 at the
post-state: by `hC2`, the `server` is the **unique** staser of `rid`, so once its
stash is cleared *no* surviving thread stashes `rid`, and the link cannot strand any
blocked receiver. -/
theorem linkServerStashedReply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hC1Other : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid' : SeLe4n.ReplyId),
        tid ≠ server → st.getTcb? tid = some tcb → tcb.pendingReceiveReply = some rid' →
        (∃ ep, tcb.ipcState = .blockedOnReceive ep) ∧
        (∃ r, st.getReply? rid' = some r ∧ r.caller = none))
    (hC2 : ∀ (tid₁ tid₂ : SeLe4n.ThreadId) (tcb₁ tcb₂ : TCB) (rid' : SeLe4n.ReplyId),
        st.getTcb? tid₁ = some tcb₁ → st.getTcb? tid₂ = some tcb₂ →
        tcb₁.pendingReceiveReply = some rid' → tcb₂.pendingReceiveReply = some rid' →
        tid₁ = tid₂)
    (hC3 : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid' : SeLe4n.ReplyId),
        st.getTcb? tid = some tcb → tcb.pendingReceiveReply = some rid' →
        ∃ r, st.getReply? rid' = some r ∧ SeLe4n.ThreadId.linkIs r.stasherCode tid = true)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  replace hStep := SystemState.linkServerStashedReply_core hStep
  unfold SystemState.linkServerStashedReplyCore at hStep
  -- Extract the server's stashed reply `rid` (the def's read).
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    -- The server stashes `rid` at `st`.
    obtain ⟨sTcb0, hServer0, hServerStash0⟩ : ∃ sTcb0, st.getTcb? server = some sTcb0 ∧
        sTcb0.pendingReceiveReply = some rid := by
      cases hG : st.getTcb? server with
      | none => rw [hG] at hStash; simp at hStash
      | some sTcb0 => rw [hG] at hStash; exact ⟨sTcb0, rfl, by simpa using hStash⟩
    cases hLink : SystemState.linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hObjInv1 : st1.objects.invExt :=
        linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      -- `rid` was present and free at `st` (`linkCallerReply` succeeded).
      obtain ⟨⟨r0, hGetR0, hFreeR0⟩, _⟩ :=
        linkCallerReply_pre st st1 caller rid hObjInv hLink
      -- After the link, `rid` carries `caller := some caller`.
      have hR1 : st1.getReply? rid = some { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) } :=
        linkCallerReply_getReply?_caller_some st caller rid r0 hObjInv hGetR0 st1 hLink
      have hReplyObj1 : st1.objects[rid.toObjId]? = some (.reply { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) :=
        (getReply?_eq_some_iff st1 rid _).mp hR1
      -- `linkCallerReply` frames every slot other than `rid` and `caller`.
      have hFrame1 : ∀ x, x ≠ rid.toObjId → x ≠ caller.toObjId →
          st1.objects[x]? = st.objects[x]? :=
        fun x hxR hxC => linkCallerReply_objects_frame st st1 caller rid hObjInv hLink x hxR hxC
      -- `rid`'s slot is a Reply, so it is distinct from any thread's TCB slot.
      have hRidNeTcb : ∀ (t : SeLe4n.ThreadId) (tc : TCB), st1.getTcb? t = some tc →
          t.toObjId ≠ rid.toObjId := by
        intro t tc hT heq
        rw [getTcb?_eq_some_iff, heq, hReplyObj1] at hT; cases hT
      -- `linkCallerReply` writes only `rid`'s reply and the caller's `replyObject`, so
      -- **every** TCB keeps its `ipcState` and `pendingReceiveReply` across the link.
      -- The caller's `st1` TCB is exactly `{ tcbC0 with replyObject := some rid }`.
      have hCallerSt1 : ∃ tcbC0, st.getTcb? caller = some tcbC0 ∧
          st1.getTcb? caller = some { tcbC0 with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) } := by
        -- Unfold the link: `linkReply` writes only `rid.toObjId`, leaving the caller TCB
        -- untouched; then the trailing store writes `{ that-TCB with replyObject := some rid }`.
        unfold SystemState.linkCallerReply at hLink
        cases hLR : linkReply rid caller st with
        | error e => simp [hLR] at hLink
        | ok pLR =>
          obtain ⟨_, stLR⟩ := pLR
          simp only [hLR] at hLink
          have hObjInvLR : stLR.objects.invExt :=
            SystemState.linkReply_preserves_objects_invExt st stLR rid caller hObjInv hLR
          -- `linkReply` is a single `storeObject` at `rid.toObjId` (its success branch).
          have hLRstore : storeObject rid.toObjId (.reply { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) st
              = .ok ((), stLR) := by
            unfold linkReply at hLR
            simp only [hGetR0] at hLR
            -- **WS-OD OD5.1**: both halves of the freshening guard are
            -- consequences of the link succeeding, so the branch is decided from
            -- `hLR` rather than from `hFreeR0` alone.
            cases hc : (r0.isFree && !rid.isReserved) with
            | false => rw [ite_eq_right (by simp [hc])] at hLR; cases hLR
            | true => rw [ite_eq_left hc] at hLR; exact hLR
          cases hT : stLR.getTcb? caller with
          | none => simp [hT] at hLink
          | some tcbLR =>
            simp only [hT] at hLink
            split at hLink
            · -- the caller's TCB slot is distinct from `rid.toObjId`, so it frames past
              -- `linkReply`: `st.getTcb? caller = some tcbLR`.
              have hRLR : stLR.getReply? rid = some { r0 with callerCode := SeLe4n.ThreadId.linkCode (some caller) } := by
                rw [getReply?_eq_some_iff]
                exact storeObject_objects_eq st stLR rid.toObjId _ hObjInv hLRstore
              have hCR : caller.toObjId ≠ rid.toObjId :=
                getTcb?_getReply?_slot_ne stLR caller rid tcbLR _ hT hRLR
              have hCallerStLR : stLR.getTcb? caller = st.getTcb? caller := by
                unfold getTcb?
                rw [storeObject_objects_ne st stLR rid.toObjId caller.toObjId _ hCR hObjInv hLRstore]
              refine ⟨tcbLR, by rw [← hCallerStLR]; exact hT, ?_⟩
              rw [getTcb?_eq_some_iff]
              exact storeObject_inserted_object_lookup stLR caller.toObjId
                (.tcb { tcbLR with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }) hObjInvLR st1 hLink
            · simp at hLink
      obtain ⟨tcbC0, hGetC0, hGetC1⟩ := hCallerSt1
      -- A `linkCallerReply` TCB read at `st1` pulls back to `st` with the same
      -- `ipcState` and the same `pendingReceiveReply`.
      have hTcbBack : ∀ (tid : SeLe4n.ThreadId) (tc1 : TCB), st1.getTcb? tid = some tc1 →
          ∃ tc0, st.getTcb? tid = some tc0 ∧ tc0.ipcState = tc1.ipcState ∧
            tc0.pendingReceiveReply = tc1.pendingReceiveReply := by
        intro tid tc1 hT1
        by_cases hC : tid = caller
        · subst hC
          rw [hGetC1] at hT1; obtain rfl := Option.some.inj hT1
          exact ⟨tcbC0, hGetC0, rfl, rfl⟩
        · refine ⟨tc1, ?_, rfl, rfl⟩
          have hNe : tid.toObjId ≠ caller.toObjId :=
            fun h => hC (ThreadId.toObjId_injective tid caller h)
          have hFrame := hFrame1 tid.toObjId (hRidNeTcb tid tc1 hT1) hNe
          rw [getTcb?_eq_some_iff] at hT1 ⊢
          rwa [hFrame] at hT1
      -- And forward: a TCB at `st` other than the caller is unchanged at `st1`; the
      -- caller maps to `{ tcbC0 with replyObject := some rid }`.
      have hTcbFwdStash : ∀ (tid : SeLe4n.ThreadId) (tc0 : TCB), st.getTcb? tid = some tc0 →
          ∃ tc1, st1.getTcb? tid = some tc1 ∧ tc1.pendingReceiveReply = tc0.pendingReceiveReply := by
        intro tid tc0 hT0
        by_cases hC : tid = caller
        · subst hC; rw [hGetC0] at hT0; obtain rfl := Option.some.inj hT0
          exact ⟨{ tcbC0 with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }, hGetC1, rfl⟩
        · have hNe : tid.toObjId ≠ caller.toObjId :=
            fun h => hC (ThreadId.toObjId_injective tid caller h)
          have hRidNe0 : tid.toObjId ≠ rid.toObjId := by
            intro heq
            have hRidObj : st.objects[rid.toObjId]? = some (.reply r0) :=
              (getReply?_eq_some_iff st rid r0).mp hGetR0
            rw [← heq, (getTcb?_eq_some_iff st tid tc0).mp hT0] at hRidObj; cases hRidObj
          refine ⟨tc0, ?_, rfl⟩
          rw [getTcb?_eq_some_iff] at hT0 ⊢
          rwa [hFrame1 tid.toObjId hRidNe0 hNe]
      -- ── The final server-stash-clear store ──────────────────────────────────
      -- `rid` is *not* stashed by any thread at `st1`: the server is its unique staser
      -- at `st` (by `hC2`), and stashes are unchanged across the link.
      have hNoStashRidSt1 : ∀ (tid : SeLe4n.ThreadId) (tc : TCB),
          st1.getTcb? tid = some tc → tc.pendingReceiveReply = some rid → tid = server := by
        intro tid tc hT1 hStashRid
        obtain ⟨tc0, hT0, _, hStash0⟩ := hTcbBack tid tc hT1
        exact hC2 tid server tc0 sTcb0 rid hT0 hServer0 (hStash0.trans hStashRid) hServerStash0
      cases hT : st1.getTcb? server with
      | none =>
        -- no server TCB at `st1` → the store is a no-op; `st' = st1`. But the server
        -- exists at `st` (`hServer0`) and is preserved by the link, contradiction.
        obtain ⟨tc1, hT1', _⟩ := hTcbFwdStash server sTcb0 hServer0
        rw [hT] at hT1'; cases hT1'
      | some sTcb1 =>
        simp only [hT] at hStep
        -- `st'` is `st1` with the server's stash cleared.
        have hStore : storeObject server.toObjId (.tcb { sTcb1 with pendingReceiveReplyCode := 0 }) st1
            = .ok ((), st') := hStep
        -- The cleared server-TCB has no stash → its C1/C2 obligations are vacuous; and the
        -- *other* TCBs' C1 follows from `hC1Other` (via `hTcbBack`), with `rid`'s freeness
        -- repaired because the only surviving stash of any reply is at a *different* reply.
        have hServer1Obj : st1.getTcb? server = some sTcb1 := hT
        -- A Reply other than `rid` is a slot neither store writes.
        have hReplyFrame : ∀ (ridX : SeLe4n.ReplyId) (rr : Reply), ridX ≠ rid →
            st.getReply? ridX = some rr → st'.getReply? ridX = some rr := by
          intro ridX rr hNe hGetRR
          have hRRobj : st.objects[ridX.toObjId]? = some (.reply rr) :=
            (getReply?_eq_some_iff st ridX rr).mp hGetRR
          have hNeR : ridX.toObjId ≠ rid.toObjId := fun h => hNe (ReplyId.toObjId_injective ridX rid h)
          have hNeC : ridX.toObjId ≠ caller.toObjId := by
            intro hEq
            have h0 := hRRobj
            rw [hEq, (getTcb?_eq_some_iff st caller tcbC0).mp hGetC0] at h0; cases h0
          have hNeS : ridX.toObjId ≠ server.toObjId := by
            intro hEq
            have h0 := hRRobj
            rw [hEq, (getTcb?_eq_some_iff st server sTcb0).mp hServer0] at h0; cases h0
          rw [getReply?_eq_some_iff,
            storeObject_objects_ne st1 st' server.toObjId ridX.toObjId _ hNeS hObjInv1 hStore,
            hFrame1 ridX.toObjId hNeR hNeC]
          exact hRRobj
        refine ⟨?_, ?_, ?_⟩
        · -- C1 at `st'`.
          intro tid tcb ridX hTcbX hStashX
          -- back the `st'` TCB through the server-clear store to `st1`.
          by_cases hTS : tid = server
          · -- the stored server TCB has `pendingReceiveReply = none`.
            have hStoredServer : st'.getTcb? server = some { sTcb1 with pendingReceiveReplyCode := 0 } := by
              rw [getTcb?_eq_some_iff]
              exact storeObject_objects_eq st1 st' server.toObjId _ hObjInv1 hStore
            rw [hTS, hStoredServer] at hTcbX; obtain rfl := Option.some.inj hTcbX
            simp at hStashX
          · -- `tid ≠ server`: the server-clear store frames `tid`'s slot.
            have hNeObj : tid.toObjId ≠ server.toObjId :=
              fun h => hTS (ThreadId.toObjId_injective tid server h)
            have hTcb1 : st1.getTcb? tid = some tcb := by
              rw [getTcb?_eq_some_iff] at hTcbX ⊢
              rwa [storeObject_objects_ne st1 st' server.toObjId tid.toObjId _ hNeObj hObjInv1 hStore] at hTcbX
            -- pull back to `st` to apply `hC1Other`.
            obtain ⟨tc0, hT0, hIpc0, hStash0⟩ := hTcbBack tid tcb hTcb1
            have hStashX0 : tc0.pendingReceiveReply = some ridX := hStash0.trans hStashX
            obtain ⟨hBlk0, ⟨rr, hGetRR, hRRfree⟩⟩ := hC1Other tid tc0 ridX hTS hT0 hStashX0
            refine ⟨hIpc0 ▸ hBlk0, ?_⟩
            -- `ridX ≠ rid` (else `tid = server` by uniqueness, contra `hTS`).
            have hRidXne : ridX ≠ rid := by
              intro hEqR; subst hEqR
              exact hTS (hNoStashRidSt1 tid tcb hTcb1 hStashX)
            -- `ridX`'s reply is unchanged from `st` → `st1` → `st'` (it is neither `rid`
            -- nor a TCB slot, so both stores frame it).
            have hRidXneObjSt : ridX.toObjId ≠ rid.toObjId :=
              fun h => hRidXne (ReplyId.toObjId_injective ridX rid h)
            have hRidXneCaller : ridX.toObjId ≠ caller.toObjId := by
              intro hEq
              -- the caller is a TCB at `st`; a Reply slot ≠ a TCB slot.
              have hCallerObj : st.objects[caller.toObjId]? = some (.tcb tcbC0) :=
                (getTcb?_eq_some_iff st caller tcbC0).mp hGetC0
              have hRRobj : st.objects[ridX.toObjId]? = some (.reply rr) :=
                (getReply?_eq_some_iff st ridX rr).mp hGetRR
              rw [hEq, hCallerObj] at hRRobj; cases hRRobj
            have hRidXneServer : ridX.toObjId ≠ server.toObjId := by
              intro hEq
              have hServerObj : st.objects[server.toObjId]? = some (.tcb sTcb0) :=
                (getTcb?_eq_some_iff st server sTcb0).mp hServer0
              have hRRobj : st.objects[ridX.toObjId]? = some (.reply rr) :=
                (getReply?_eq_some_iff st ridX rr).mp hGetRR
              rw [hEq, hServerObj] at hRRobj; cases hRRobj
            refine ⟨rr, ?_, hRRfree⟩
            -- frame `ridX` across the link (≠ rid, ≠ caller) and the server-clear (≠ server).
            have hReplyPresentAtSt1 : st1.getReply? ridX = some rr := by
              have hRRobj : st.objects[ridX.toObjId]? = some (.reply rr) :=
                (getReply?_eq_some_iff st ridX rr).mp hGetRR
              rw [getReply?_eq_some_iff, hFrame1 ridX.toObjId hRidXneObjSt hRidXneCaller]; exact hRRobj
            rw [getReply?_eq_some_iff,
              storeObject_objects_ne st1 st' server.toObjId ridX.toObjId _ hRidXneServer hObjInv1 hStore]
            exact (getReply?_eq_some_iff st1 ridX rr).mp hReplyPresentAtSt1
        · -- C2 at `st'`: two stashers must both be `≠ server` (the cleared server stashes
          -- nothing), and a non-server stash is unchanged from `st1`, where uniqueness holds.
          intro tid₁ tid₂ tcb₁ tcb₂ ridX hT₁ hT₂ hStash₁ hStash₂
          have hStored : st'.getTcb? server = some { sTcb1 with pendingReceiveReplyCode := 0 } := by
            rw [getTcb?_eq_some_iff]
            exact storeObject_objects_eq st1 st' server.toObjId _ hObjInv1 hStore
          have backToSt1 : ∀ (t : SeLe4n.ThreadId) (tc : TCB), st'.getTcb? t = some tc →
              tc.pendingReceiveReply = some ridX → st1.getTcb? t = some tc ∧ t ≠ server := by
            intro t tc hT' hS'
            by_cases hTS : t = server
            · subst hTS; rw [hStored] at hT'; obtain rfl := Option.some.inj hT'
              simp at hS'
            · have hNeObj : t.toObjId ≠ server.toObjId :=
                fun h => hTS (ThreadId.toObjId_injective t server h)
              refine ⟨?_, hTS⟩
              rw [getTcb?_eq_some_iff] at hT' ⊢
              rwa [storeObject_objects_ne st1 st' server.toObjId t.toObjId _ hNeObj hObjInv1 hStore] at hT'
          obtain ⟨hT1₁, _⟩ := backToSt1 tid₁ tcb₁ hT₁ hStash₁
          obtain ⟨hT1₂, _⟩ := backToSt1 tid₂ tcb₂ hT₂ hStash₂
          -- pull both back to `st` and apply `hC2`.
          obtain ⟨tc0₁, hT0₁, _, hStash0₁⟩ := hTcbBack tid₁ tcb₁ hT1₁
          obtain ⟨tc0₂, hT0₂, _, hStash0₂⟩ := hTcbBack tid₂ tcb₂ hT1₂
          exact hC2 tid₁ tid₂ tc0₁ tc0₂ ridX hT0₁ hT0₂ (hStash0₁.trans hStash₁) (hStash0₂.trans hStash₂)
        · -- C3 at `st'`: a surviving stash names a Reply other than `rid`, which
          -- neither store writes.
          intro tid tcb ridX hTcbX hStashX
          by_cases hTS : tid = server
          · have hStoredServer : st'.getTcb? server = some { sTcb1 with pendingReceiveReplyCode := 0 } := by
              rw [getTcb?_eq_some_iff]
              exact storeObject_objects_eq st1 st' server.toObjId _ hObjInv1 hStore
            rw [hTS, hStoredServer] at hTcbX; obtain rfl := Option.some.inj hTcbX
            simp at hStashX
          · have hNeObj : tid.toObjId ≠ server.toObjId :=
              fun h => hTS (ThreadId.toObjId_injective tid server h)
            have hTcb1 : st1.getTcb? tid = some tcb := by
              rw [getTcb?_eq_some_iff] at hTcbX ⊢
              rwa [storeObject_objects_ne st1 st' server.toObjId tid.toObjId _ hNeObj hObjInv1 hStore] at hTcbX
            obtain ⟨tc0, hT0, _, hStash0⟩ := hTcbBack tid tcb hTcb1
            have hRidXne : ridX ≠ rid := by
              intro hEqR; subst hEqR
              exact hTS (hNoStashRidSt1 tid tcb hTcb1 hStashX)
            obtain ⟨rr, hGetRR, hRec⟩ := hC3 tid tc0 ridX hT0 (hStash0.trans hStashX)
            exact ⟨rr, hReplyFrame ridX rr hRidXne hGetRR, hRec⟩

-- ============================================================================
-- IPC de-threading D3 — per-transition `pendingReceiveReplyWellFormed` lemmas.
--
-- These mirror the `*_{preserves,establishes}_blockedOnReplyHasTarget` proofs
-- above, but discharge the `pendingReceiveReplyWellFormed` frame-family
-- obligations (`hStashOk` / `hNotStashed` / freshness) rather than the
-- `blockedOnReply`-target ones. The key discharge pattern: a TCB store that
-- moves a thread to a *non-`.blockedOnReceive`* `ipcState` (`.ready`,
-- `.blockedOnSend`, …) frames C1 only if that thread did **not** stash a reply
-- in the pre-state; PRR's own C1 (stash ⇒ `.blockedOnReceive`) discharges this
-- whenever the proof's case-split already fixes the thread's pre-state to a
-- non-`.blockedOnReceive` constructor.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- D3: a TCB store moving `tid` out of `.blockedOnReceive` (the new `ipcState`
is *not* `.blockedOnReceive`) frames `pendingReceiveReplyWellFormed`, **provided**
`tid`'s *pre-state* `ipcState` is not `.blockedOnReceive` — then C1 of `hInv`
forces `tid` not to stash, so the `storeTcbIpcStateAndMessage` keystone's
`hStashOk` obligation is vacuous. This is the canonical "wake / re-block a
non-receiving thread" frame. -/
theorem storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hPreNotRecv : ∀ (tcb : TCB), st.getTcb? tid = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  refine storeTcbIpcStateAndMessage_preserves_pendingReceiveReplyWellFormed
    st st' tid ipc msg hObjInv hInv ?_ hStep
  intro tcb rid hTcb hStash
  -- `tid` stashes `rid` ⇒ (C1) `tid` is `.blockedOnReceive`, contradicting `hPreNotRecv`.
  obtain ⟨⟨ep, hBlk⟩, _⟩ := hInv.1 tid tcb rid hTcb hStash
  exact absurd hBlk (hPreNotRecv tcb hTcb ep)

/-- `storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed` for the store of a thread a signal wakes (`storeTcbSignalWoken`). -/
theorem storeTcbSignalWoken_notReceiving_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hPreNotRecv : ∀ (tcb : TCB), st.getTcb? tid = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : storeTcbSignalWoken st tid badge = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  refine storeTcbSignalWoken_preserves_pendingReceiveReplyWellFormed
    st st' tid badge hObjInv hInv ?_ hStep
  intro tcb rid hTcb hStash
  -- `tid` stashes `rid` ⇒ (C1) `tid` is `.blockedOnReceive`, contradicting `hPreNotRecv`.
  obtain ⟨⟨ep, hBlk⟩, _⟩ := hInv.1 tid tcb rid hTcb hStash
  exact absurd hBlk (hPreNotRecv tcb hTcb ep)

open SeLe4n.Model.SystemState in
/-- D3: `storeTcbIpcState` analogue of
`storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed`. -/
theorem storeTcbIpcState_notReceiving_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hPreNotRecv : ∀ (tcb : TCB), st.getTcb? tid = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    pendingReceiveReplyWellFormed st' := by
  refine storeTcbIpcState_preserves_pendingReceiveReplyWellFormed
    st st' tid ipc hObjInv hInv ?_ hStep
  intro tcb rid hTcb hStash
  obtain ⟨⟨ep, hBlk⟩, _⟩ := hInv.1 tid tcb rid hTcb hStash
  exact absurd hBlk (hPreNotRecv tcb hTcb ep)

open SeLe4n.Model.SystemState in
/-- D3: storing `.endpoint ep` at a slot that **previously held an endpoint**
(`hOldEp`) frames `pendingReceiveReplyWellFormed` (an endpoint is neither a TCB
nor a Reply, and the old slot was not a Reply either). -/
theorem storeObject_endpoint_preserves_pendingReceiveReplyWellFormed'
    (st : SystemState) (oid : SeLe4n.ObjId) (ep oldEp : Endpoint) (pair : Unit × SystemState)
    (hObjInv : st.objects.invExt)
    (hOldEp : st.objects[oid]? = some (.endpoint oldEp))
    (hInv : pendingReceiveReplyWellFormed st)
    (hStore : storeObject oid (.endpoint ep) st = .ok pair) :
    pendingReceiveReplyWellFormed pair.2 := by
  obtain ⟨⟨⟩, st'⟩ := pair
  exact storeObject_nonTcbReply_preserves_pendingReceiveReplyWellFormed st st' oid (.endpoint ep)
    (fun t => by simp)
    (fun r h => by rw [hOldEp] at h; simp at h)
    hObjInv hInv hStore

open SeLe4n.Model.SystemState in
/-- D3: `endpointQueuePopHead` frames `pendingReceiveReplyWellFormed` (an endpoint
store, then queue-link writes — neither touches `pendingReceiveReply`/`ipcState`
or a Reply's `caller`). -/
theorem endpointQueuePopHead_preserves_pendingReceiveReplyWellFormed
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (rTid : SeLe4n.ThreadId) (rTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (rTid, rTcb, st')) :
    pendingReceiveReplyWellFormed st' :=
  (endpointQueuePopHead_ringWrite hStep).pendingReceiveReplyWellFormed hObjInv hInv

open SeLe4n.Model.SystemState in
/-- D3: `endpointQueueEnqueue` frames `pendingReceiveReplyWellFormed`. -/
theorem endpointQueueEnqueue_preserves_pendingReceiveReplyWellFormed
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hInv : pendingReceiveReplyWellFormed st)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ tid st = .ok st') :
    pendingReceiveReplyWellFormed st' :=
  (endpointQueueEnqueue_ringWrite hStep).pendingReceiveReplyWellFormed hObjInv hInv

-- WS-SM SM6.D reply-fold (PR #827 review #3):
-- `endpointReply_preserves_pendingReceiveReplyWellFormed` moved below the late
-- `consumeCallerReply_preserves_pendingReceiveReplyWellFormed` frame it now
-- peels through — see the folded-peel section above the `ipcInvariantFull`
-- bundles.

-- ============================================================================
-- IPC de-threading D3 — `endpointReceiveDual` establish-stash freshness transport.
--
-- The receive no-sender branch establishes a fresh server-first stash
-- (`pendingReceiveReply := some rid`) via `storeObject_establishStash_…`, whose
-- preconditions name `rid` as *present-free-and-unstashed*. The Call rendezvous
-- branch links the same `rid` via `linkCallerReply_preserves_…`, whose
-- `hNotStashed` is the *unstashed* half. Both preconditions are facts about the
-- transition's *pre-state* `st` (discharged upstream by the receive syscall's
-- reply-cap validation) that must be carried forward to the store site through
-- the intervening steps (cleanup → enqueue → storeTcbIpcState; or popHead →
-- storeTcbIpcStateAndMessage). Those steps write only TCB queue-links / ipcState
-- / schedContext and the endpoint object — never a `.reply`, never any thread's
-- `pendingReceiveReply` — so each frames the bundled freshness fact below.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- D3 freshness bundle: a Reply id `rid` is *present, free, unreserved and
unstashed* in `st`.  This is exactly the conjunction of
`storeObject_establishStash_…`'s `hFree`/`hFresh` hypotheses (and
`linkCallerReply_preserves_…`'s `hNotStashed`), plus `rid ≠ 0`: a stored reply
link reads `0` as none, so a stash or link of the reserved id would record
nothing (`replyStashValid` and `linkReply` refuse it). -/
def replyIdEstablishFresh (st : SystemState) (rid : SeLe4n.ReplyId) : Prop :=
  (∃ r, st.getReply? rid = some r ∧ r.caller = none ∧ rid ≠ ⟨0⟩) ∧
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
    st.getTcb? tid = some tcb → tcb.pendingReceiveReply ≠ some rid)

open SeLe4n.Model.SystemState in
/-- The receive's stasher record keeps the stash invariant: the Reply it writes is
stashed by no thread yet, so the Reply keystone's caller and stasher obligations
are vacuous. -/
theorem recordReplyStasher_preserves_pendingReceiveReplyWellFormed
    (st : SystemState) (rid : SeLe4n.ReplyId) (recv : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hFresh : replyIdEstablishFresh st rid) :
    pendingReceiveReplyWellFormed (st.recordReplyStasher rid.word recv) := by
  obtain ⟨⟨r, hR, -, hr0⟩, hUn⟩ := hFresh
  have hNo : ¬ ∃ (t : SeLe4n.ThreadId) (tcb : TCB),
      st.getTcb? t = some tcb ∧ tcb.pendingReceiveReply = some rid :=
    fun ⟨t, tcb, hT, hs⟩ => hUn t tcb hT hs
  exact storeObject_reply_preserves_pendingReceiveReplyWellFormed st _ rid r _ hObjInv hR hInv
    (fun e => absurd e hNo) (fun e => absurd e hNo)
    (SystemState.recordReplyStasher_of_reply st rid recv (SeLe4n.ReplyId.word_ne_zero hr0)
      ((getReply?_eq_some_iff st rid r).mp hR))

open SeLe4n.Model.SystemState in
/-- …and leaves the Reply free, unstashed, and naming its stasher. -/
theorem recordReplyStasher_establishFresh
    (st : SystemState) (rid : SeLe4n.ReplyId) (recv : SeLe4n.ThreadId) (hRecv : recv ≠ ⟨0⟩)
    (hObjInv : st.objects.invExt) (hFresh : replyIdEstablishFresh st rid) :
    replyIdEstablishFresh (st.recordReplyStasher rid.word recv) rid ∧
      ∃ r, (st.recordReplyStasher rid.word recv).getReply? rid = some r ∧
        SeLe4n.ThreadId.linkIs r.stasherCode recv = true := by
  obtain ⟨⟨r, hR, hC⟩, hUn⟩ := hFresh
  have hRec := SystemState.recordReplyStasher_recorded st rid recv hObjInv
    (SeLe4n.ReplyId.word_ne_zero hC.2) ((getReply?_eq_some_iff st rid r).mp hR)
  have hGet : (st.recordReplyStasher rid.word recv).getReply? rid =
      some { r with stasherCode := recv.word } := (getReply?_eq_some_iff _ _ _).mpr hRec
  have hv : recv.word ≠ 0 := fun e => hRecv (by cases recv; simp_all)
  refine ⟨⟨⟨_, hGet, hC⟩, fun t tcb hT => ?_⟩, _, hGet, by simp [SeLe4n.ThreadId.linkIs, hv]⟩
  rw [SystemState.recordReplyStasher_getTcb? st _ recv hObjInv] at hT
  exact hUn t tcb hT

open SeLe4n.Model.SystemState in
/-- D3: a single `storeObject` of a `.tcb` whose `pendingReceiveReply` equals the
old TCB's stash (`hStashEq`) frames `replyIdEstablishFresh` — the reply slot
`rid.toObjId` is untouched (a TCB store cannot write a reply, and the old slot
held a TCB), and every post-state TCB's stash agrees with a pre-state TCB's. -/
theorem storeObject_tcb_preserveStash_replyIdEstablishFresh
    (st st' : SystemState) (tid₀ : SeLe4n.ThreadId) (oldTcb newTcb : TCB)
    (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hOld : st.objects[tid₀.toObjId]? = some (.tcb oldTcb))
    (hStashEq : newTcb.pendingReceiveReply = oldTcb.pendingReceiveReply)
    (hFresh : replyIdEstablishFresh st rid)
    (hStep : storeObject tid₀.toObjId (.tcb newTcb) st = .ok ((), st')) :
    replyIdEstablishFresh st' rid := by
  obtain ⟨⟨r, hr, hrc⟩, hUnstashed⟩ := hFresh
  refine ⟨⟨r, ?_, hrc⟩, ?_⟩
  · -- reply slot untouched: `rid.toObjId ≠ tid₀.toObjId` (reply vs tcb kind).
    have hrObj : st.objects[rid.toObjId]? = some (.reply r) := (getReply?_eq_some_iff st rid r).mp hr
    have hNe : rid.toObjId ≠ tid₀.toObjId := by
      intro hEq; rw [hEq, hOld] at hrObj; cases hrObj
    rw [getReply?_eq_some_iff, storeObject_objects_ne st st' tid₀.toObjId rid.toObjId _ hNe hObjInv hStep]
    exact hrObj
  · -- stash agreement: a post TCB stashing `rid` maps to a pre TCB stashing `rid`.
    intro tid tcb hTcb hStash
    rw [getTcb?_eq_some_iff] at hTcb
    by_cases hEq : tid.toObjId = tid₀.toObjId
    · rw [hEq, storeObject_objects_eq st st' tid₀.toObjId _ hObjInv hStep] at hTcb
      simp only [Option.some.injEq, KernelObject.tcb.injEq] at hTcb
      subst hTcb
      rw [hStashEq] at hStash
      exact hUnstashed tid₀ oldTcb ((getTcb?_eq_some_iff st tid₀ oldTcb).mpr hOld) hStash
    · rw [storeObject_objects_ne st st' tid₀.toObjId tid.toObjId _ hEq hObjInv hStep] at hTcb
      exact hUnstashed tid tcb ((getTcb?_eq_some_iff st tid tcb).mpr hTcb) hStash

open SeLe4n.Model.SystemState in
/-- D3: `storeTcbIpcState` frames `replyIdEstablishFresh` (it writes only
`ipcState`, leaving the stash intact). -/
theorem storeTcbIpcState_preserves_replyIdEstablishFresh
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st rid)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    replyIdEstablishFresh st' rid := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hTcb : lookupTcb st tid with
  | none => simp [hTcb] at hStep
  | some tcb =>
    simp only [hTcb] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have hEq : pair.snd = st' := Except.ok.inj hStep
      subst hEq
      exact storeObject_tcb_preserveStash_replyIdEstablishFresh st pair.2 tid tcb
        (tcb.setIpcState ipc) rid hObjInv
        (lookupTcb_some_objects st tid tcb hTcb) rfl hFresh hStore

open SeLe4n.Model.SystemState in
/-- D3: `storeTcbIpcStateAndMessage` frames `replyIdEstablishFresh` (writes
`ipcState` + `pendingMessage`, leaving the stash intact). -/
theorem storeTcbIpcStateAndMessage_preserves_replyIdEstablishFresh
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (msg : Option IpcMessage) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st rid)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    replyIdEstablishFresh st' rid := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hTcb : lookupTcb st tid with
  | none => simp [hTcb] at hStep
  | some tcb =>
    simp only [hTcb] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore] at hStep
      have hEq : pair.snd = st' := Except.ok.inj hStep
      subst hEq
      exact storeObject_tcb_preserveStash_replyIdEstablishFresh st pair.2 tid tcb
        (TCB.setIpcState { tcb with pendingMessage := msg } ipc) rid hObjInv
        (lookupTcb_some_objects st tid tcb hTcb) rfl hFresh hStore

open SeLe4n.Model.SystemState in
/-- D3: `endpointQueueEnqueue` frames `replyIdEstablishFresh`. Reply preserved
(the enqueue writes only the endpoint object + queue links); stash preserved
backward via `endpointQueueEnqueue_tcb_pendingReceiveReply_backward`. -/
theorem endpointQueueEnqueue_preserves_replyIdEstablishFresh
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (enqueueTid : SeLe4n.ThreadId)
    (st st' : SystemState) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st rid)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st') :
    replyIdEstablishFresh st' rid := by
  obtain ⟨⟨r, hr, hrc⟩, hUnstashed⟩ := hFresh
  refine ⟨⟨r, ?_, hrc⟩, ?_⟩
  · -- the enqueue exact-preserves the reply slot at `rid.toObjId`.
    rw [getReply?_eq_some_iff,
        endpointQueueEnqueue_preserves_reply endpointId isReceiveQ enqueueTid st st' rid.toObjId r
          ((getReply?_eq_some_iff st rid r).mp hr) hObjInv hStep]
  · intro tid tcb hTcb hStash
    rw [getTcb?_eq_some_iff] at hTcb
    obtain ⟨tcb0, hTcb0, hStashEq⟩ := endpointQueueEnqueue_tcb_pendingReceiveReply_backward
      endpointId isReceiveQ enqueueTid st st' tid tcb hObjInv hStep hTcb
    exact hUnstashed tid tcb0 ((getTcb?_eq_some_iff st tid tcb0).mpr hTcb0) (hStashEq.trans hStash)

open SeLe4n.Model.SystemState in
/-- D3: `endpointQueuePopHead` frames `replyIdEstablishFresh` (the rendezvous
branch dequeues a sender — writes only the endpoint object + queue links). -/
theorem endpointQueuePopHead_preserves_replyIdEstablishFresh
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (tid₀ : SeLe4n.ThreadId) (tcb₀ : TCB) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st rid)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid₀, tcb₀, st')) :
    replyIdEstablishFresh st' rid := by
  obtain ⟨⟨r, hr, hrc⟩, hUnstashed⟩ := hFresh
  refine ⟨⟨r, ?_, hrc⟩, ?_⟩
  · rw [getReply?_eq_some_iff,
        endpointQueuePopHead_preserves_reply endpointId isReceiveQ st st' tid₀ tcb₀ rid.toObjId r
          ((getReply?_eq_some_iff st rid r).mp hr) hObjInv hStep]
  · intro tid tcb hTcb hStash
    rw [getTcb?_eq_some_iff] at hTcb
    obtain ⟨tcb0, hTcb0, hStashEq⟩ := endpointQueuePopHead_tcb_pendingReceiveReply_backward
      endpointId isReceiveQ st st' tid₀ tcb₀ tid tcb hObjInv hStep hTcb
    exact hUnstashed tid tcb0 ((getTcb?_eq_some_iff st tid tcb0).mpr hTcb0) (hStashEq.trans hStash)

open SeLe4n.Model.SystemState in
/-- D3: `cleanupPreReceiveDonation` frames `replyIdEstablishFresh` (it is a no-op
or a single `returnDonatedSchedContext`, which writes only schedContext +
schedContextBinding — never a reply, never a stash). -/
theorem cleanupPreReceiveDonation_preserves_replyIdEstablishFresh
    (st : SystemState) (receiver : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st rid) :
    replyIdEstablishFresh (cleanupPreReceiveDonation st receiver) rid := by
  obtain ⟨⟨r, hr, hrc⟩, hUnstashed⟩ := hFresh
  -- WS-OD OD3.2: the cleanup's Reply frame — the head clear resets the stack
  -- links and leaves `caller`, which is the field freshness reads.
  obtain ⟨r', hr'Obj, hr'Rw⟩ :=
    cleanupPreReceiveDonation_reply_frame st receiver rid.toObjId r
      ((getReply?_eq_some_iff st rid r).mp hr) hObjInv
  refine ⟨⟨r', (getReply?_eq_some_iff _ rid r').mpr hr'Obj, ⟨hr'Rw.caller_eq.trans hrc.1, hrc.2⟩⟩, ?_⟩
  · intro tid tcb hTcb hStash
    rw [getTcb?_eq_some_iff] at hTcb
    obtain ⟨tcb0, hTcb0, hStashEq⟩ :=
      cleanupPreReceiveDonation_tcb_pendingReceiveReply_backward st receiver hObjInv tid tcb hTcb
    exact hUnstashed tid tcb0 ((getTcb?_eq_some_iff st tid tcb0).mpr hTcb0) (hStashEq.trans hStash)

open SeLe4n.Model.SystemState in
/-- D3 (Step 2): `cleanupPreReceiveDonation` frames `pendingReceiveReplyWellFormed`.
It is a no-op or a single `returnDonatedSchedContext`, which writes only a
SchedContext's `boundThread` and two TCBs' `schedContextBinding` — never a TCB's
`ipcState`/`pendingReceiveReply` nor a `.reply` object — so both C1 (stash ⇒
`.blockedOnReceive` ∧ reply-present-free) and C2 (stash injective) frame backward
through `cleanupPreReceiveDonation_tcb_{ipcState,pendingReceiveReply}_backward` +
`cleanupPreReceiveDonation_reply_frame`. -/
theorem cleanupPreReceiveDonation_preserves_pendingReceiveReplyWellFormed
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st) :
    pendingReceiveReplyWellFormed (cleanupPreReceiveDonation st receiver) := by
  refine ⟨?_, ?_, ?_⟩
  · -- C1
    intro tid tcb rid hTcb hStash
    rw [getTcb?_eq_some_iff] at hTcb
    obtain ⟨tcb0, hTcb0, hIpcEq⟩ :=
      cleanupPreReceiveDonation_tcb_ipcState_backward st receiver hObjInv tid tcb hTcb
    obtain ⟨tcb0', hTcb0', hStashEq⟩ :=
      cleanupPreReceiveDonation_tcb_pendingReceiveReply_backward st receiver hObjInv tid tcb hTcb
    -- both backward witnesses are the *same* pre-state TCB at `tid.toObjId`.
    have hSame : tcb0 = tcb0' := by
      rw [hTcb0] at hTcb0'
      simpa only [Option.some.injEq, KernelObject.tcb.injEq] using hTcb0'
    subst hSame
    obtain ⟨⟨ep, hBlk⟩, r, hr, hrc⟩ :=
      hInv.1 tid tcb0 rid ((getTcb?_eq_some_iff st tid tcb0).mpr hTcb0) (hStashEq.trans hStash)
    obtain ⟨r', hr'Obj, hr'Rw⟩ :=
      cleanupPreReceiveDonation_reply_frame st receiver rid.toObjId r
        ((getReply?_eq_some_iff st rid r).mp hr) hObjInv
    exact ⟨⟨ep, hIpcEq ▸ hBlk⟩, r', (getReply?_eq_some_iff _ rid r').mpr hr'Obj,
      hr'Rw.caller_eq.trans hrc⟩
  · -- C2 (injectivity)
    intro tid₁ tid₂ tcb₁ tcb₂ rid hTcb₁ hTcb₂ hStash₁ hStash₂
    rw [getTcb?_eq_some_iff] at hTcb₁ hTcb₂
    obtain ⟨tcbA, hTcbA, hStashEqA⟩ :=
      cleanupPreReceiveDonation_tcb_pendingReceiveReply_backward st receiver hObjInv tid₁ tcb₁ hTcb₁
    obtain ⟨tcbB, hTcbB, hStashEqB⟩ :=
      cleanupPreReceiveDonation_tcb_pendingReceiveReply_backward st receiver hObjInv tid₂ tcb₂ hTcb₂
    exact hInv.2.1 tid₁ tid₂ tcbA tcbB rid
      ((getTcb?_eq_some_iff st tid₁ tcbA).mpr hTcbA) ((getTcb?_eq_some_iff st tid₂ tcbB).mpr hTcbB)
      (hStashEqA.trans hStash₁) (hStashEqB.trans hStash₂)
  · -- C3 (the stasher record)
    intro tid tcb rid hTcb hStash
    rw [getTcb?_eq_some_iff] at hTcb
    obtain ⟨tcb0, hTcb0, hStashEq⟩ :=
      cleanupPreReceiveDonation_tcb_pendingReceiveReply_backward st receiver hObjInv tid tcb hTcb
    obtain ⟨r, hr, hrs⟩ :=
      hInv.2.2 tid tcb0 rid ((getTcb?_eq_some_iff st tid tcb0).mpr hTcb0) (hStashEq.trans hStash)
    obtain ⟨r', hr'Obj, hr'Rw⟩ :=
      cleanupPreReceiveDonation_reply_frame st receiver rid.toObjId r
        ((getReply?_eq_some_iff st rid r).mp hr) hObjInv
    exact ⟨r', (getReply?_eq_some_iff _ rid r').mpr hr'Obj, hr'Rw.stasherCode_eq ▸ hrs⟩

open SeLe4n.Model.SystemState in
/-- D3: `endpointSendDual` frames `pendingReceiveReplyWellFormed`. Rendezvous
branch: the receiver is completed via `storeTcbReceiveComplete`, which *clears*
its stash (unconditional frame). Blocking branch: the sender is enqueued and set
`.blockedOnSend`; that write frames C1 provided the sender was not a stashing
`.blockedOnReceive` thread (`hSenderNotRecv` — a real precondition of the send
syscall: the scheduler only dispatches `.ready` threads). Threading
`hSenderNotRecv` replaces the post-state `pendingReceiveReplyWellFormed st'`. -/
theorem endpointSendDual_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hSenderNotRecv : ∀ (tcb : TCB), st.getTcb? sender = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | some _ =>
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping. It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hHead, hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hHead, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hHead, hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hP1 := endpointQueuePopHead_preserves_pendingReceiveReplyWellFormed endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
          cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hP2 := storeTcbReceiveComplete_preserves_pendingReceiveReplyWellFormed
              pair.2.2 st2 pair.1 (some (sendPayloadMessage st sender payload)) hObjInv1 hP1 hMsg
            exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1) hP2
      | none =>
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false sender st st1 hObjInv hEnq
          have hP1 := endpointQueueEnqueue_preserves_pendingReceiveReplyWellFormed endpointId false sender st st1 hObjInv hInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hP2 := storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
              st1 st2 sender (.blockedOnSend endpointId) none hObjInv1 hP1 ?_ hMsg
            · exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 sender) hP2
            · -- the enqueue preserves the sender's `ipcState`; carry `hSenderNotRecv` to `st1`.
              intro tcb' hTcb' ep' h
              obtain ⟨tcb0, hTcb0, hIpcEq⟩ := endpointQueueEnqueue_tcb_ipcState_backward
                endpointId false sender st st1 sender tcb' hObjInv hEnq
                ((getTcb?_eq_some_iff st1 sender tcb').mp hTcb')
              exact hSenderNotRecv tcb0 ((getTcb?_eq_some_iff st sender tcb0).mpr hTcb0) ep' (hIpcEq.trans h)

open SeLe4n.Model.SystemState in
/-- D3 (de-threaded crux): `endpointCall` **preserves** `pendingReceiveReplyWellFormed`.
The blocking branch moves the caller to `.blockedOnCall` (a non-`.blockedOnReceive`
store) — framed, given the caller does not stash (which `hCallerNotRecv` + C1 force).
The server-waiting branch delivers the message to the dequeued server (keeping its
stash `rid`), blocks the caller, then `linkServerStashedReply` links `rid` to the caller
and clears the server's stash — the `linkServerStashedReply` frame above closes it from
the **post-pop** PRR, with `hC1Other`/`hC2` discharged by object-framing the deliver/block
stores (which only touch `ipcState`/`pendingMessage`, never a stash). `hCallerNotRecv`
(the caller is not `.blockedOnReceive`) prevents the caller's block-store from creating a
second C1 violation. Needs the pre-state PRR, **not** `hReplyIdValid` —
`endpointCall` establishes no fresh stash. -/
theorem endpointCall_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hCallerNotRecv : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.recvHead with
      | none =>
        -- Blocking branch: caller enqueues then becomes `.blockedOnCall`.
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hHead, hEnq] at hStep
        | ok st1 =>
          simp only [hHead, hEnq] at hStep
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt endpointId false caller st st1 hObjInv hEnq
          have hP1 := endpointQueueEnqueue_preserves_pendingReceiveReplyWellFormed endpointId false caller st st1 hObjInv hInv hEnq
          cases hMsg : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            have hP2 := storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
              st1 st2 caller (.blockedOnCall endpointId) none hObjInv1 hP1 ?_ hMsg
            · exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 caller) hP2
            · -- caller's `ipcState` is preserved by the enqueue; carry `hCallerNotRecv` to `st1`.
              intro tcb' hTcb' ep' h
              obtain ⟨tcb0, hTcb0, hIpcEq⟩ := endpointQueueEnqueue_tcb_ipcState_backward
                endpointId false caller st st1 caller tcb' hObjInv hEnq
                ((getTcb?_eq_some_iff st1 caller tcb').mp hTcb')
              exact hCallerNotRecv tcb0 ((getTcb?_eq_some_iff st caller tcb0).mpr hTcb0) ep' (hIpcEq.trans h)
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
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
            have hP1 := endpointQueuePopHead_preserves_pendingReceiveReplyWellFormed endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
            cases hMsg : storeTcbReceiveComplete pair.2.2 pair.1 (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              have hP2 := storeTcbReceiveComplete_preserves_pendingReceiveReplyWellFormed
                pair.2.2 st2 pair.1 (some (sendPayloadMessage st caller payload)) hObjInv1 hP1 hMsg
              exact pendingReceiveReplyWellFormed_of_readViewAgreement
                (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                  (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt _ _
                    (storeTcbReceiveComplete_preserves_objects_invExt _ _ _ _ (by assumption) hMsg))))
                (pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks
                  ((removeRunnable_objectsAgreeOffRunLinks _ caller).trans
                    (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1)) hP2)
        rw [ite_eq_left hLk] at hStep
        -- Server-waiting branch.
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt endpointId true st pair.2.2 pair.1 _ hObjInv hPop
          have hP1 : pendingReceiveReplyWellFormed pair.2.2 :=
            endpointQueuePopHead_preserves_pendingReceiveReplyWellFormed endpointId true st pair.2.2 pair.1 _ hObjInv hInv hPop
          -- `hCallerNotRecv` transported to the post-pop state `pair.2.2`.
          have hCallerNotRecv1 : ∀ (tcb : TCB), pair.2.2.getTcb? caller = some tcb →
              ∀ ep', tcb.ipcState ≠ .blockedOnReceive ep' := by
            intro tcb hTcb ep' hBlk
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId true st pair.2.2 pair.1 caller tcb hObjInv hPop ((getTcb?_eq_some_iff pair.2.2 caller tcb).mp hTcb)
            exact hCallerNotRecv tcb0 ((getTcb?_eq_some_iff st caller tcb0).mpr hTcb0) ep' (hIpc0 ▸ hBlk)
          cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hMsg] at hStep
          | ok st2 =>
            simp only [hMsg] at hStep
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ _ hObjInv1 hMsg
            have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hObjInv4 := storeTcbIpcStateAndMessage_preserves_objects_invExt (ensureRunnable st2 pair.1) st4 caller _ _ hObjInvEns hIpc
              cases hLink : SystemState.linkServerStashedReply caller pair.1 st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                -- Back-frame TCB reads from `st4` to the post-pop state `pair.2.2`,
                -- carrying the stash unchanged through deliver/ensureRunnable/block.
                have hBackTcb : ∀ (y : SeLe4n.ThreadId) (tcY : TCB), st4.getTcb? y = some tcY →
                    ∃ tc0, pair.2.2.getTcb? y = some tc0 ∧
                      tc0.pendingReceiveReply = tcY.pendingReceiveReply ∧
                      (y ≠ pair.1 → y ≠ caller → tc0.ipcState = tcY.ipcState) := by
                  intro y tcY hY4
                  -- st4 → ensureRunnable st2 (block store, target `caller`).
                  obtain ⟨tcE, hTcE, hStashE, hIpcE⟩ :=
                    storeTcbIpcStateAndMessage_getTcb?_backward (ensureRunnable st2 pair.1) st4 caller _ none hObjInvEns hIpc y tcY hY4
                  -- ensureRunnable st2 → st2 (objects-eq).
                  have hTcE' := (getTcb?_eq_some_iff _ y tcE).mp hTcE
                  run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at tcE hTcE'
                  have hTc2 : st2.getTcb? y = some tcE := (getTcb?_eq_some_iff _ y tcE).mpr hTcE'
                  -- st2 → pair.2.2 (deliver store, target `pair.1`).
                  obtain ⟨tc0, hTc0, hStash0, hIpc0⟩ :=
                    storeTcbIpcStateAndMessage_getTcb?_backward pair.2.2 st2 pair.1 _ (some (sendPayloadMessage st caller payload)) hObjInv1 hMsg y tcE hTc2
                  refine ⟨tc0, hTc0, hStash0.trans hStashE, ?_⟩
                  intro hyP hyC
                  rw [hIpc0 hyP, hIpcE hyC]
                -- The deliver/block stores' target slots each held a TCB pre-store.
                have hDelivTarget : ∃ t, pair.2.2.objects[pair.1.toObjId]? = some (.tcb t) := by
                  unfold storeTcbIpcStateAndMessage modifyTcb at hMsg
                  cases hL : lookupTcb pair.2.2 pair.1 with
                  | none => simp [hL] at hMsg
                  | some t => exact ⟨t, lookupTcb_some_objects pair.2.2 pair.1 t hL⟩
                have hBlockTarget : ∃ t, (ensureRunnable st2 pair.1).objects[caller.toObjId]? = some (.tcb t) := by
                  unfold storeTcbIpcStateAndMessage modifyTcb at hIpc
                  cases hL : lookupTcb (ensureRunnable st2 pair.1) caller with
                  | none => simp [hL] at hIpc
                  | some t => exact ⟨t, lookupTcb_some_objects (ensureRunnable st2 pair.1) caller t hL⟩
                -- `getReply?` frames from `pair.2.2` through both stores (targets are TCBs).
                have hReplyFrame : ∀ (r' : SeLe4n.ReplyId) (rr : Reply),
                    pair.2.2.getReply? r' = some rr → st4.getReply? r' = some rr := by
                  intro r' rr hR
                  have hRobj : pair.2.2.objects[r'.toObjId]? = some (.reply rr) := (getReply?_eq_some_iff pair.2.2 r' rr).mp hR
                  -- distinctness of a Reply slot from each TCB target slot.
                  have hNe2 : r'.toObjId ≠ pair.1.toObjId := by
                    intro hEq
                    obtain ⟨t1, ht1⟩ := hDelivTarget
                    rw [hEq, ht1] at hRobj; cases hRobj
                  rw [getReply?_eq_some_iff]
                  -- frame across deliver (≠ pair.1) then ensureRunnable then block.
                  have hStep1 : st2.objects[r'.toObjId]? = pair.2.2.objects[r'.toObjId]? :=
                    storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ (some (sendPayloadMessage st caller payload)) r'.toObjId hNe2 hObjInv1 hMsg
                  have hNe4 : r'.toObjId ≠ caller.toObjId := by
                    intro hEq
                    obtain ⟨tc0c, hcObj⟩ := hBlockTarget
                    have hRobj2 : (ensureRunnable st2 pair.1).objects[r'.toObjId]? = some (.reply rr) := by
                      exact (ensureRunnable_objectsAgreeOffRunLinks _ _).get_reply_iff.mpr (by rw [hStep1]; exact hRobj)
                    rw [hEq, hcObj] at hRobj2; cases hRobj2
                  have hStep3 : st4.objects[r'.toObjId]? = (ensureRunnable st2 pair.1).objects[r'.toObjId]? :=
                    storeTcbIpcStateAndMessage_preserves_objects_ne (ensureRunnable st2 pair.1) st4 caller _ none r'.toObjId hNe4 hObjInvEns hIpc
                  rw [hStep3]; exact (ensureRunnable_objectsAgreeOffRunLinks _ _).get_reply_iff.mpr (by rw [hStep1]; exact hRobj)
                -- Apply the `linkServerStashedReply` frame from the post-pop PRR `hP1`.
                refine ?_
                refine pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks
                  (removeRunnable_objectsAgreeOffRunLinks st5 caller) ?_
                refine linkServerStashedReply_preserves_pendingReceiveReplyWellFormed st4 st5 caller pair.1 hObjInv4 ?_ ?_ ?_ hLink
                · -- hC1Other at `st4`.
                  intro tid tcb ridX hTNeServer hT4 hStash4
                  obtain ⟨tc0, hTc0, hStash0, hIpc0⟩ := hBackTcb tid tcb hT4
                  have hStashX0 : tc0.pendingReceiveReply = some ridX := hStash0.trans hStash4
                  -- tid ≠ caller (else caller stashes at `pair.2.2`, contra `hCallerNotRecv1` via C1).
                  have hTNeCaller : tid ≠ caller := by
                    intro hEqC; subst hEqC
                    obtain ⟨hBlk0, _⟩ := hP1.1 tid tc0 ridX hTc0 hStashX0
                    obtain ⟨epx, hepx⟩ := hBlk0
                    exact hCallerNotRecv1 tc0 hTc0 epx hepx
                  obtain ⟨hBlk0, hFreeReply0⟩ := hP1.1 tid tc0 ridX hTc0 hStashX0
                  refine ⟨?_, ?_⟩
                  · -- tid `.blockedOnReceive` at `st4` (ipcState unchanged: tid ≠ pair.1, ≠ caller).
                    rw [← hIpc0 hTNeServer hTNeCaller]; exact hBlk0
                  · obtain ⟨rr, hGetRR, hRRfree⟩ := hFreeReply0
                    exact ⟨rr, hReplyFrame ridX rr hGetRR, hRRfree⟩
                · -- hC2 at `st4`.
                  intro tid₁ tid₂ tcb₁ tcb₂ ridX hT4₁ hT4₂ hStash4₁ hStash4₂
                  obtain ⟨tc0₁, hTc0₁, hStash0₁, _⟩ := hBackTcb tid₁ tcb₁ hT4₁
                  obtain ⟨tc0₂, hTc0₂, hStash0₂, _⟩ := hBackTcb tid₂ tcb₂ hT4₂
                  exact hP1.2.1 tid₁ tid₂ tc0₁ tc0₂ ridX hTc0₁ hTc0₂ (hStash0₁.trans hStash4₁) (hStash0₂.trans hStash4₂)
                · -- hC3 at `st4`: the stash records live on Replies, which neither store writes.
                  intro tid tcb ridX hT4 hStash4
                  obtain ⟨tc0, hTc0, hStash0, _⟩ := hBackTcb tid tcb hT4
                  obtain ⟨rr, hGetRR, hRec⟩ := hP1.2.2 tid tc0 ridX hTc0 (hStash0.trans hStash4)
                  exact ⟨rr, hReplyFrame ridX rr hGetRR, hRec⟩

open SeLe4n.Model.SystemState in
/-- D3: `consumeCallerReply` frames `pendingReceiveReplyWellFormed`. It clears
`reply.caller := none` (frees a reply — only relaxes C1's "free" half) and the
caller's `replyObject := none` (touches neither `ipcState` nor
`pendingReceiveReply`). -/
theorem consumeCallerReply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hStep : SystemState.consumeCallerReply caller rid st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold SystemState.consumeCallerReply at hStep
  cases hConsume : SystemState.consumeReply rid st with
  | error e => simp [hConsume] at hStep
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    have hP1 := consumeReply_preserves_pendingReceiveReplyWellFormed st st1 rid hObjInv hInv hConsume
    have hObjInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hConsume
    simp only [hConsume] at hStep
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, rfl⟩ := hStep; exact hP1
    | some tcb =>
      simp only [hT] at hStep
      exact storeObject_tcb_preserveFields_pendingReceiveReplyWellFormed st1 st' caller tcb
        { tcb with replyObjectCode := 0 } hObjInv1 hT rfl rfl hP1 hStep

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the removal frames it — the splice, then the consume. -/
theorem removeCallerReplyFrame_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  rw [removeCallerReplyFrame_eq] at hStep
  exact consumeCallerReply_preserves_pendingReceiveReplyWellFormed _ st' caller rid
    (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv)
    (cutReplyFrameOutOrSelf_preserves_pendingReceiveReplyWellFormed st rid hObjInv hInv) hStep

open SeLe4n.Model.SystemState in
/-- D3: `notificationWait` frames `pendingReceiveReplyWellFormed`. It stores the
notification object (non-TCB, non-Reply) then writes the *waiter* — the calling
thread — to `.ready` (badge path) or `.blockedOnNotification` (block path).
Neither target is `.blockedOnReceive`, so the only way the write could break C1
is if the caller were already a stashing `.blockedOnReceive` thread; the
precondition `hWaiterNotRecv` (the calling thread is not mid-receive-stash — a
real precondition of the wait syscall, the scheduler only dispatches `.ready`
threads) rules that out. Threading it replaces the post-state
`pendingReceiveReplyWellFormed st'` hypothesis. -/
theorem notificationWaitPark_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (badge : Option SeLe4n.Badge)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hWaiterNotRecv : ∀ (tcb : TCB), st.getTcb? waiter = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : notificationWaitPark notificationId waiter st = .ok (badge, st')) :
    pendingReceiveReplyWellFormed st' := by
  simp only [notificationWaitPark, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    -- `hWaiterNotRecv` framed through any notification-object store at `notificationId`
    -- (the waiter slot holds a TCB, never a notification, so it is untouched).
    have hFrameWaiter : ∀ (n : Notification) (st1 : SystemState),
        storeObject notificationId (.notification n) st = .ok ((), st1) →
        ∀ (tcb : TCB), st1.getTcb? waiter = some tcb → ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep := by
      intro n st1 hSO tcb hTcb ep
      have hNe : waiter.toObjId ≠ notificationId := by
        intro hEq
        rw [getTcb?_eq_some_iff, hEq,
          storeObject_objects_eq st st1 notificationId (.notification n) hObjInv hSO] at hTcb
        simp at hTcb
      have hTcbSt : st.getTcb? waiter = some tcb := by
        rw [getTcb?_eq_some_iff] at hTcb ⊢
        rwa [storeObject_objects_ne st st1 notificationId waiter.toObjId (.notification n) hNe hObjInv hSO] at hTcb
      exact hWaiterNotRecv tcb hTcbSt ep
    split at hStep
    · split at hStep
      next => contradiction
      next st1 hSO =>
        have hInv1 := storeObject_nonTcbReply_preserves_pendingReceiveReplyWellFormed
          st st1 notificationId (.notification _) (fun t => by simp)
          (fun r => by rw [hObj]; simp) hObjInv hInv hSO
        have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
        split at hStep
        next => contradiction
        next st2 hSI =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          exact storeTcbIpcState_notReceiving_preserves_pendingReceiveReplyWellFormed
            st1 st2 waiter .ready hObjInv1 hInv1 (hFrameWaiter _ st1 hSO) hSI
    · split at hStep
      · contradiction
      · rename_i waiterTcb hLookup
        split at hStep
        · contradiction
        · split at hStep
          next => contradiction
          next st1 hSO =>
            have hInv1 := storeObject_nonTcbReply_preserves_pendingReceiveReplyWellFormed
              st st1 notificationId (.notification _) (fun t => by simp)
              (fun r => by rw [hObj]; simp) hObjInv hInv hSO
            have hObjInv1 := storeObject_preserves_objects_invExt st st1 notificationId _ hObjInv hSO
            split at hStep
            next => contradiction
            next st2 hSI =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              -- The notification store frames the waiter's TCB, so the pre-store lookup
              -- value `waiterTcb` is still the value in `st1`.
              have hLookup1 : lookupTcb st1 waiter = some waiterTcb :=
                lookupTcb_preserved_by_storeObject_notification hLookup hObj hObjInv hSO
              rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup1] at hSI
              exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks
                (removeRunnable_objectsAgreeOffRunLinks st2 waiter)
                (storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
                  st1 st2 waiter (.blockedOnNotification notificationId) none hObjInv1 hInv1
                  (hFrameWaiter _ st1 hSO) hSI)
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
/-- D3: `notificationSignal` frames `pendingReceiveReplyWellFormed`. It stores the
notification object (non-TCB, non-Reply — frames the clause) then wakes the head
waiter to `.ready`. That waiter is a notification-queue member, so
`waitRingsConsistent` pins its pre-state `ipcState` to
`.blockedOnNotification` (≠ `.blockedOnReceive`) ⇒ it does not stash ⇒ the wake
frames C1. `waitRingsConsistent st` is the *pre-state* invariant the
callers carry (a real system invariant of the notification subsystem); threading
it replaces the post-state `pendingReceiveReplyWellFormed st'` hypothesis. -/
theorem notificationSignal_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hNWC : waitRingsConsistent st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  simp only [notificationSignal, SystemState.getObject?] at hStep
  split at hStep
  · rename_i ntfn hObj
    cases hWaiters : ntfn.waitHead with
    | some waiter =>
      simp only [hWaiters] at hStep
      -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
      have hD := detachNtfnHead_linksRewritten st waiter hObjInv
      have hObjD : (detachNtfnHead st waiter).objects[notificationId]? = some (.notification ntfn) :=
        (hD.obj_iff _ _ (fun _ => KernelObject.noConfusion)).mpr hObj
      split at hStep
      next => contradiction
      next st1 hSO =>
        have hInv1 := storeObject_nonTcbReply_preserves_pendingReceiveReplyWellFormed
          _ st1 notificationId (.notification _) (fun t => by simp)
          (fun r => by rw [hObjD]; simp) hD.2.1 (pendingReceiveReplyWellFormed_of_ntfnLinksRewritten hD hInv) hSO
        have hObjInv1 := storeObject_preserves_objects_invExt _ st1 notificationId _ hD.2.1 hSO
        -- The waiter heads the queue, hence `.blockedOnNotification`.
        obtain ⟨wTcb0, hWTcb0, hWIpc0⟩ :=
          waitHead_blocked_of_waitRingsConsistent hNWC hObj hWaiters
        obtain ⟨wTcb, hWTcb, hWr⟩ := hD.tcb_fwd hWTcb0
        have hWIpc : wTcb.ipcState = .blockedOnNotification notificationId :=
          (tcbNtfnLinkRewrite.ipcState hWr).trans hWIpc0
        split at hStep
        next => contradiction
        next st2 hSM =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
          obtain ⟨_, rfl⟩ := hStep
          have hInv2 := storeTcbSignalWoken_notReceiving_preserves_pendingReceiveReplyWellFormed
            st1 st2 waiter _ hObjInv1 hInv1 ?_ hSM
          · exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks
              (ensureRunnable_objectsAgreeOffRunLinks _ waiter)
              hInv2
          · intro tcb' hTcb' ep h
            -- `waiter`'s TCB is unchanged by the notification store: derive its pre-state.
            have hNe : waiter.toObjId ≠ notificationId := by
              intro hEq; rw [hEq] at hWTcb; rw [hObjD] at hWTcb; simp at hWTcb
            have hWTcb1 : st1.getTcb? waiter = some wTcb := by
              rw [getTcb?_eq_some_iff,
                storeObject_objects_ne _ st1 notificationId waiter.toObjId _ hNe hD.2.1 hSO]
              exact hWTcb
            rw [hWTcb1] at hTcb'; obtain rfl := Option.some.inj hTcb'
            rw [hWIpc] at h; cases h
    | none =>
      simp only [hWaiters] at hStep
      split at hStep
      all_goals
        exact storeObject_nonTcbReply_preserves_pendingReceiveReplyWellFormed
          st st' notificationId (.notification _) (fun t => by simp)
          (fun r => by rw [hObj]; simp) hObjInv hInv hStep
  · contradiction
  · contradiction

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- IPC de-threading D4 Slice 2b: `linkReply` preserves endpoints backward (the only write is the
Reply-object store at `rid.toObjId`, never an endpoint). -/
theorem linkReply_endpoint_backward
    (st st' : SystemState) (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId)
    (oid : SeLe4n.ObjId) (e : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkReply rid caller st = .ok ((), st'))
    (hEp : st'.objects[oid]? = some (.endpoint e)) :
    st.objects[oid]? = some (.endpoint e) := by
  unfold SystemState.linkReply at hStep
  cases hGet : st.getReply? rid with
  | none => simp [hGet] at hStep
  | some r =>
    simp only [hGet] at hStep
    split at hStep
    · by_cases hEq : oid = rid.toObjId
      · subst hEq; rw [storeObject_objects_eq st st' rid.toObjId _ hObjInv hStep] at hEp; simp at hEp
      · rw [storeObject_objects_ne st st' rid.toObjId oid _ hEq hObjInv hStep] at hEp; exact hEp
    · simp at hStep

open SeLe4n.Model.SystemState in
/-- IPC de-threading D4 Slice 2b: `linkCallerReply` preserves endpoints backward (`linkReply` Reply
store + the caller `replyObject` TCB store — neither writes an endpoint). Used to transport the
receiver-not-tail fact through the `endpointReceiveDual` Call-rendezvous reply-linking. -/
theorem linkCallerReply_endpoint_backward
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (oid : SeLe4n.ObjId) (e : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st'))
    (hEp : st'.objects[oid]? = some (.endpoint e)) :
    st.objects[oid]? = some (.endpoint e) := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e' => simp [hLink] at hStep
  | ok p =>
    obtain ⟨⟨⟩, st1⟩ := p
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    simp only [hLink] at hStep
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · have hEp1 : st1.objects[oid]? = some (.endpoint e) := by
          by_cases hEq : oid = caller.toObjId
          · subst hEq; rw [storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep] at hEp; simp at hEp
          · rw [storeObject_objects_ne st1 st' caller.toObjId oid _ hEq hObjInv1 hStep] at hEp; exact hEp
        exact linkReply_endpoint_backward st st1 rid caller oid e hObjInv hLink hEp1
      · simp at hStep

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D / #7.4: `linkCallerReply` preserves `ipcInvariantFull`. It is the
reply store (`linkReply`, success ⇒ slot held `.reply r`, writes
`.reply { r with caller := some caller }`) followed by the caller-TCB
`replyObject := some rid` store; store A frames the first, store B the second.

The preconditions are the **intermediate-state** invariants the fold actually has at the
link site (post-blocking-store, pre-link): `ipcInvariantCore`, reply-link reciprocity
(`replyCallerLinkageReciprocal`), and the third clause for every blockedOnReply caller
**other** than `caller` (`hThirdExc`). Taking the full `ipcInvariantFull st` would be
*vacuous* here — its third clause would force `caller.replyObject` to already be set, which
contradicts `linkCallerReply`'s fail-closed precondition that the caller holds no reply.

IPC de-threading D3 (de-threaded): the 17th conjunct is **derived** via
`linkCallerReply_preserves_pendingReceiveReplyWellFormed` from the *pre-state* PRR
(`hPRR`) rather than threaded on the post-state. Linking a reply that some blocked
receiver still stashes would break C1's "free Reply" half, so the de-thread carries the
`hNotStashed` side-condition (no blocked receiver stashes `rid`) — which the fold's caller
discharges from `replyIsStashed` at the link site. -/
theorem linkCallerReply_preserves_ipcInvariantFull
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (hc : caller ≠ ⟨0⟩)
    (hCore : ipcInvariantCore st)
    (hRecip : replyCallerLinkageReciprocal st) (hObjInv : st.objects.invExt)
    (hCallerBlk : ∀ tc, st.getTcb? caller = some tc →
      ∃ (ep : SeLe4n.ObjId), tc.ipcState = .blockedOnReply ep)
    (hThirdExc : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
        (ep : SeLe4n.ObjId),
        tid ≠ caller →
        st.objects[tid.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .blockedOnReply ep →
        ∃ ridv, tcb.replyObject = some ridv)
    (hPRR : pendingReceiveReplyWellFormed st)
    (hUnique : donationOwnerUnique st)
    (hNotStashed : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
        st.getTcb? tid = some tcb → tcb.pendingReceiveReply ≠ some rid)
    -- The reply and `replyObject` stores are kind-preserving and write no binding code.
    (hNBRPre : notificationBindingReciprocal st)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    ipcInvariantFull st' := by
  refine ipcInvariantFull_of_core_replyCallerLinkage ?core ?link
    (linkCallerReply_preserves_pendingReceiveReplyWellFormed st st' caller rid hObjInv
      hPRR hNotStashed hStep)
    (donationOwnerUnique_of_sameSchedContextBindings
      (linkCallerReply_sameSchedContextBindings st st' caller rid hObjInv hStep) hUnique)
    (notificationBindingReciprocal.of_kindPreservingWrite
      (SystemState.linkCallerReply_kindPreservingWrite st st' caller rid hObjInv hStep) hNBRPre)
  case link =>
    exact linkCallerReply_establishes_replyCallerLinkage st st' caller rid hc
      hRecip hObjInv hCallerBlk hThirdExc hStep
  case core =>
    unfold linkCallerReply at hStep
    cases hLink : linkReply rid caller st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hObjInv1 : st1.objects.invExt :=
        SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
      have hCore1 : ipcInvariantCore st1 := by
        unfold linkReply at hLink
        cases hGetR : st.getReply? rid with
        | none => rw [hGetR] at hLink; simp at hLink
        | some r =>
          simp only [hGetR] at hLink
          split at hLink
          · exact storeObject_reply_preserves_ipcInvariantCore st st1 rid.toObjId r
              { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) } hCore hObjInv
              ((getReply?_eq_some_iff st rid r).mp hGetR) hLink
          · simp at hLink
      cases hT : st1.getTcb? caller with
      | none => simp [hT] at hStep
      | some tcb =>
        simp only [hT] at hStep
        split at hStep
        · exact storeObject_tcb_replyObject_preserves_ipcInvariantCore st1 st'
            caller.toObjId tcb (some rid) hCore1 hObjInv1
            ((getTcb?_eq_some_iff st1 caller tcb).mp hT) hStep
        · simp at hStep

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.7: `consumeCallerReply` closes the relaxed bundle** on a mutually
linked pair (`r0.caller = some caller`) whose caller has already been woken.

**This replaces a vacuous statement.**  Until `v0.35.80` the theorem asked for the
*full* `ipcInvariantFull st` beside `hCallerWoken`, and those two are
contradictory: the full bundle's `replyCallerLinkageReciprocal` says that a Reply
whose `caller` names a thread has that thread `.blockedOnReply`, which is exactly
what `hCallerWoken` denies of the thread `hLinked` names.  No state satisfied the
premises, so the theorem asserted nothing about the link teardown while its name
and its docstring read as coverage of it.  The de-threading gate could not see
that: it counts post-state hypotheses and says nothing about whether the
pre-state ones are jointly satisfiable, so the hypothesis introduced at WS-RR
RR3.10 to *remove* a threaded `hRCL'` is what made them contradict.

The honest pre-state is `ipcInvariantFullExceptReplyLinkage st caller`: nineteen
conjuncts, with reciprocity relaxed at the woken caller alone.  That is what a
reply path holds between waking its caller and tearing the link down, so the
statement now carries the content the old one claimed.  `hCallerWoken` stays,
because clearing a still-`.blockedOnReply` caller's `replyObject` really would
strand the third clause; beside the relaxed bundle it is satisfiable rather than
self-defeating.

Structural core: the reply store (`consumeReply`) then the caller-TCB
`replyObject := none` store, both via `ipcInvariantCore`.  The reciprocal half is
`consumeCallerReply_closes_replyCallerLinkageExcept`, and the 17th conjunct is
derived through `consumeCallerReply_preserves_pendingReceiveReplyWellFormed`. -/
theorem consumeCallerReply_establishes_ipcInvariantFull_of_exceptReplyLinkage
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (r0 : SeLe4n.Kernel.Reply)
    (hInv : ipcInvariantFullExceptReplyLinkage st caller) (hObjInv : st.objects.invExt)
    (hGetR0 : st.getReply? rid = some r0) (hLinked : r0.caller = some caller)
    (hCallerWoken : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    ipcInvariantFull st' := by
  have hRCL' : replyCallerLinkage st' := by
    refine ⟨consumeCallerReply_closes_replyCallerLinkageExcept st st' caller rid r0
      hInv.replyCallerLinkageExcept hObjInv hGetR0 hLinked hStep, ?_⟩
    -- third clause: the consume clears exactly one thread's `replyObject`, and that
    -- thread is not `.blockedOnReply` (`hCallerWoken`), so no `.blockedOnReply` TCB
    -- loses its reply object.
    intro tid tcb ep hTcb hBlk
    obtain ⟨ty, hSt, hIS, _, _, _, _, _⟩ :=
      consumeCallerReply_tcb_forward st st' caller rid hObjInv hStep tid.toObjId tcb hTcb
    by_cases hTC : tid.toObjId = caller.toObjId
    · exfalso
      rw [hTC] at hSt
      exact hCallerWoken ty hSt ep (by rw [← hIS]; exact hBlk)
    · -- a different thread's slot frames past the consume unchanged: it is neither
      -- the caller's nor the Reply's (the latter holds a reply, not a TCB).
      have hTR : tid.toObjId ≠ rid.toObjId := by
        intro hEq
        rw [hEq, (getReply?_eq_some_iff st rid r0).mp hGetR0] at hSt
        cases hSt
      have hTcbPre : st.objects[tid.toObjId]? = some (.tcb tcb) := by
        rw [← consumeCallerReply_objects_frame st st' caller rid hObjInv hStep tid.toObjId hTR hTC]
        exact hTcb
      exact hInv.replyCallerLinkageExcept.2 tid tcb ep hTcbPre hBlk
  refine ipcInvariantFull_of_core_replyCallerLinkage ?core hRCL'
    (consumeCallerReply_preserves_pendingReceiveReplyWellFormed st st' caller rid hObjInv
      hInv.pendingReceiveReplyWellFormed hStep)
    (donationOwnerUnique_of_sameSchedContextBindings
      (consumeCallerReply_sameSchedContextBindings st st' caller rid hObjInv hStep)
      hInv.donationOwnerUnique)
    (notificationBindingReciprocal.of_kindPreservingWrite
      (SystemState.consumeCallerReply_kindPreservingWrite st st' caller rid hObjInv hStep)
      hInv.notificationBindingReciprocal)
  case core =>
    unfold consumeCallerReply at hStep
    cases hCons : consumeReply rid st with
    | error e => simp [hCons] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hCons] at hStep
      have hObjInv1 : st1.objects.invExt :=
        consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
      have hCore1 : ipcInvariantCore st1 := by
        unfold consumeReply at hCons
        cases hGetR : st.getReply? rid with
        | none =>
          simp only [hGetR, Except.ok.injEq, Prod.mk.injEq, true_and] at hCons
          rw [← hCons]; exact hInv.toCore
        | some r =>
          simp only [hGetR] at hCons
          exact storeObject_reply_preserves_ipcInvariantCore st st1 rid.toObjId r
            r.consumed hInv.toCore hObjInv
            ((getReply?_eq_some_iff st rid r).mp hGetR) hCons
      cases hT : st1.getTcb? caller with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
        rw [← hStep]; exact hCore1
      | some tcb =>
        simp only [hT] at hStep
        exact storeObject_tcb_replyObject_preserves_ipcInvariantCore st1 st'
          caller.toObjId tcb none hCore1 hObjInv1
          ((getTcb?_eq_some_iff st1 caller tcb).mp hT) hStep

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.16: what a stack-link `.reply` store does to every conjunct but
the reciprocal pair.**  The two bundle theorems below are this plus one
`replyLinkageFrame` transport plus one assembler — the full bundle and the bundle
relaxed at a woken caller differ in the pair and nowhere else, so proving these
them twice would be two answers to one question.

It is cheap by construction rather than by a new argument: **no conjunct of
either bundle reads `Reply.prev` or `Reply.next`**, and the two that read a Reply
at all (the linkage, `pendingReceiveReplyWellFormed`) read `caller`, which
`hCaller` pins.  The fourteen structural conjuncts come from the generic
reply-store frame, the stash from that agreement, and the remaining three from
the fact that a Reply store writes no TCB and no endpoint. -/
theorem storeObject_reply_stackLinks_preserves_nonReciprocal
  {st st' : SystemState} {above : SeLe4n.ReplyId} {a a' : Reply}
  (hObjInv : st.objects.invExt)
  (hCore : ipcInvariantCore st) (hBlkHas : blockedOnReplyHasReplyObject st)
  (hPRR : pendingReceiveReplyWellFormed st) (hUnique : donationOwnerUnique st)
  (hA : st.getReply? above = some a) (hCaller : a'.caller = a.caller)
  (hStasher : a'.stasherCode = a.stasherCode)
  (hS : storeObject above.toObjId (.reply a') st = .ok ((), st')) :
  ipcInvariantCore st' ∧ blockedOnReplyHasReplyObject st' ∧
    pendingReceiveReplyWellFormed st' ∧ donationOwnerUnique st' := by
  have hAObj : st.objects[above.toObjId]? = some (.reply a) :=
    (getReply?_eq_some_iff _ _ _).mp hA
  -- A Reply store moves no TCB at either end: neither the written value nor the
  -- previous occupant is one.  One lemma, stated beside the donation primitives.
  have hTcbIff := storeObject_replyAt_objects_tcb_iff st st' above a a' hA hObjInv hS
  refine ⟨storeObject_reply_preserves_ipcInvariantCore st st' above.toObjId a
      a' hCore hObjInv hAObj hS, ?_, ?_, ?_⟩
  -- `blockedOnReplyHasReplyObject`: no TCB moved.
  · intro tid tcb ep hTcb hBlk
    exact hBlkHas tid tcb ep ((hTcbIff _ _).mp hTcb) hBlk
  -- `pendingReceiveReplyWellFormed`: the stash reads `caller`, which agrees.
  · refine storeObject_reply_preserves_pendingReceiveReplyWellFormed st st' above a
      a' hObjInv hA hPRR ?_ (fun _ => hStasher) hS
    intro hStashed
    obtain ⟨tid, tcb, hTcb, hStash⟩ := hStashed
    obtain ⟨_, r1, hr1, hc1⟩ := hPRR.1 tid tcb above hTcb hStash
    rw [hCaller, ← KernelObject.reply.inj (Option.some.inj
      (((getReply?_eq_some_iff _ _ _).mp hr1).symm.trans ((getReply?_eq_some_iff _ _ _).mp hA)))]
    exact hc1
  -- `donationOwnerUnique`: the store writes no TCB, so no binding moved.
  · exact donationOwnerUnique_of_sameSchedContextBindings
      (fun tid tcb' hTcb' => ⟨tcb', (hTcbIff _ _).mp hTcb', rfl⟩) hUnique

open SeLe4n.Model.SystemState in
/-- **WS-HP HP6.4: a `.reply` store that moves only stack links preserves the
whole IPC bundle.**  Extracted from the removal's own proof so the splice's three
stores compose it **three times** rather than re-running a case analysis per
write — one question, one answer.

Since WS-RR RR8.16 the reciprocal pair travels through
`storeObject_reply_caller_replyLinkageFrame`, the store's member of the
`replyLinkageFrame` family, rather than through a hand-written agreement: the
frame is the read set of the pair, so the relaxed twin below transports across
the very same fact. -/
theorem storeObject_reply_stackLinks_preserves_ipcInvariantFull
  {st st' : SystemState} {above : SeLe4n.ReplyId} {a a' : Reply}
  (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
  (hA : st.getReply? above = some a) (hCaller : a'.caller = a.caller)
  (hStasher : a'.stasherCode = a.stasherCode)
  (hS : storeObject above.toObjId (.reply a') st = .ok ((), st')) :
  ipcInvariantFull st' := by
  obtain ⟨hCore, hBlkHas, hPRR, hUnique⟩ :=
    storeObject_reply_stackLinks_preserves_nonReciprocal hObjInv hInv.toCore
      hInv.replyCallerLinkage.2 hInv.pendingReceiveReplyWellFormed hInv.donationOwnerUnique
      hA hCaller hStasher hS
  exact ipcInvariantFull_of_core_replyCallerLinkage hCore
    ⟨replyCallerLinkageReciprocal_of_frame
      (storeObject_reply_caller_replyLinkageFrame st st' above a a'
        ((getReply?_eq_some_iff _ _ _).mp hA) hCaller hObjInv hS)
      hInv.replyCallerLinkage.1, hBlkHas⟩ hPRR hUnique
    (notificationBindingReciprocal.of_codes
      (.of_storeObject_reply hObjInv ((getReply?_eq_some_iff _ _ _).mp hA) hS)
      hInv.notificationBindingReciprocal)

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.16: and the same store carries the bundle relaxed at a woken
caller** — the twin the tombstone below used to register as owed.

The relaxation is about the *blocking* clause of the reciprocal pair, and a
`.reply` store neither blocks nor wakes anything, so this is the full theorem
above with one substitution on each of its two moving parts: the relaxed
transport in place of the full one, and the relaxed assembler in place of the
full one.  Nothing else about the store changes, which is what
`storeObject_reply_stackLinks_preserves_nonReciprocal` beside them says. -/
theorem storeObject_reply_stackLinks_preserves_ipcInvariantFullExceptReplyLinkage
  {st st' : SystemState} {above : SeLe4n.ReplyId} {a a' : Reply}
  {woken : SeLe4n.ThreadId}
  (hObjInv : st.objects.invExt) (hInv : ipcInvariantFullExceptReplyLinkage st woken)
  (hA : st.getReply? above = some a) (hCaller : a'.caller = a.caller)
  (hStasher : a'.stasherCode = a.stasherCode)
  (hS : storeObject above.toObjId (.reply a') st = .ok ((), st')) :
  ipcInvariantFullExceptReplyLinkage st' woken := by
  obtain ⟨hCore, hBlkHas, hPRR, hUnique⟩ :=
    storeObject_reply_stackLinks_preserves_nonReciprocal hObjInv hInv.toCore
      hInv.replyCallerLinkageExcept.2 hInv.pendingReceiveReplyWellFormed
      hInv.donationOwnerUnique hA hCaller hStasher hS
  exact ipcInvariantFullExceptReplyLinkage_of_core_replyCallerLinkageExcept hCore
    ⟨replyCallerLinkageReciprocalExcept_of_frame
      (storeObject_reply_caller_replyLinkageFrame st st' above a a'
        ((getReply?_eq_some_iff _ _ _).mp hA) hCaller hObjInv hS)
      hInv.replyCallerLinkageExcept.1, hBlkHas⟩ hPRR hUnique
    (notificationBindingReciprocal.of_codes
      (.of_storeObject_reply hObjInv ((getReply?_eq_some_iff _ _ _).mp hA) hS)
      hInv.notificationBindingReciprocal)

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.16: the splice's store chain, once, for any predicate a
stack-link `.reply` store carries.**

The removal writes one or three `.reply` stores that change stack links alone,
and *which* three they are, in what order, with which lookups surviving between
them, is a fact about the operation rather than about any bundle.  It was written
out inside `cutReplyFrameOut_preserves_ipcInvariantFull`, so carrying a second
bundle across the splice meant a second copy of it — and a second copy is how the
two would come to disagree about the chain.  Stated here as a transport, the full
bundle and the bundle relaxed at a woken caller are one application each.

`hStore` is exactly the shape both store theorems above have, which is the
measurement that the chain needs nothing else: not the objects' contents, not the
cut's position, only that a caller-preserving Reply store carries `P`. -/
theorem cutReplyFrameOut_transport {P : SystemState → Prop}
    (hStore : ∀ {s s' : SystemState} {q : SeLe4n.ReplyId} {x x' : Reply},
      s.objects.invExt → P s → s.getReply? q = some x → x'.caller = x.caller →
      x'.stasherCode = x.stasherCode →
      storeObject q.toObjId (.reply x') s = .ok ((), s') → P s')
    {st st' : SystemState} {rid : SeLe4n.ReplyId}
    (hObjInv : st.objects.invExt) (hP : P st)
    (h : cutReplyFrameOut st rid = .ok st') :
    P st' := by
  rcases cutReplyFrameOut_cases h with rfl | ⟨r, above, a, hR, hN, hA, hP', hS⟩ |
      ⟨r, below, b, hR, hN, _, hB, hBn, hS⟩
  · exact hP
  rotate_left
  · exact severReplyFrameBelowStores_transport hStore hObjInv hP hR hN hB hBn hS
  · rcases cutReplyFrameStores_cases hS with
      ⟨s1, _, hS1, hS2⟩ | ⟨below, b, s1, s2, hBelow, hS1, hS2, hS3⟩
    · have hP1 : P s1 := hStore (x' := a.unlinkedFrom rid) hObjInv hP hA
        (Reply.unlinkedFrom_caller a rid) (Reply.unlinkedFrom_stasherCode a rid) hS1
      have hObjInv1 : s1.objects.invExt :=
        SeLe4n.Model.storeObject_preserves_objects_invExt st s1 _ _ hObjInv hS1
      rcases cutReplyFrameStores_sever_cut_read hObjInv hR hA hS1 with hR1 | hR1
      · exact hStore (x' := { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) hObjInv1 hP1 hR1 rfl rfl hS2
      · exact hStore (x' := { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) hObjInv1 hP1 hR1
          (Reply.unlinkedFrom_caller r rid).symm (Reply.unlinkedFrom_stasherCode r rid).symm hS2
    · obtain ⟨_, hNe, hB, _⟩ := cutFrameBelow?_eq_some hBelow
      have hNeBR : below ≠ rid := cutFrameBelow?_ne_cut hR hN hBelow
      have hNeAR : above ≠ rid := cutFrameBelow?_above_ne_cut hR hA hP' hBelow
      have hP1 : P s1 := hStore (x' := (a.unlinkedFrom rid)) hObjInv hP hA
        (Reply.unlinkedFrom_caller a rid) (Reply.unlinkedFrom_stasherCode a rid) hS1
      have hObjInv1 : s1.objects.invExt :=
        SeLe4n.Model.storeObject_preserves_objects_invExt st s1 _ _ hObjInv hS1
      have hB1 : s1.getReply? below = some b := by
        rw [getReply?_eq_some_iff]
        rw [storeObject_objects_ne st s1 above.toObjId below.toObjId _
          (fun hEq => hNe (SeLe4n.ReplyId.toObjId_injective _ _ hEq)) hObjInv hS1]
        exact (getReply?_eq_some_iff _ _ _).mp hB
      have hP2 : P s2 :=
        hStore (x' := { b with nextFrameCode := 0, headOfCode := 0 }) hObjInv1 hP1 hB1 rfl rfl hS2
      have hObjInv2 : s2.objects.invExt :=
        SeLe4n.Model.storeObject_preserves_objects_invExt s1 s2 _ _ hObjInv1 hS2
      have hR2 : s2.getReply? rid = some r := by
        rw [getReply?_eq_some_iff]
        rw [storeObject_objects_ne s1 s2 below.toObjId rid.toObjId _
            (fun hEq => hNeBR (SeLe4n.ReplyId.toObjId_injective _ _ hEq).symm) hObjInv1 hS2,
          storeObject_objects_ne st s1 above.toObjId rid.toObjId _
            (fun hEq => hNeAR (SeLe4n.ReplyId.toObjId_injective _ _ hEq).symm) hObjInv hS1]
        exact (getReply?_eq_some_iff _ _ _).mp hR
      exact hStore (x' := { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) hObjInv2 hP2 hR2 rfl rfl hS3

/-- WS-RR RR8.16: the fold inherits the transport. -/
theorem cutReplyFrameOutOrSelf_transport {P : SystemState → Prop}
    (hStore : ∀ {s s' : SystemState} {q : SeLe4n.ReplyId} {x x' : Reply},
      s.objects.invExt → P s → s.getReply? q = some x → x'.caller = x.caller →
      x'.stasherCode = x.stasherCode →
      storeObject q.toObjId (.reply x') s = .ok ((), s') → P s')
    (st : SystemState) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hP : P st) :
    P (cutReplyFrameOutOrSelf st rid) := by
  rcases cutReplyFrameOutOrSelf_cases st rid with h | h
  · rw [h]; exact hP
  · exact cutReplyFrameOut_transport hStore hObjInv hP h

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`): the removal preserves the whole IPC bundle.**  Its one or
three writes are `.reply` stores that change stack links alone, so this is the
generic stack-link frame above applied once per store — the splice's second and
third writes (the frame below the cut and the cut frame's own unlink) cost the
bundle nothing beyond two more applications. -/
theorem cutReplyFrameOut_preserves_ipcInvariantFull
    {st st' : SystemState} {rid : SeLe4n.ReplyId}
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st)
    (h : cutReplyFrameOut st rid = .ok st') :
    ipcInvariantFull st' :=
  cutReplyFrameOut_transport
    (fun hOI hP hA hCaller hStasher hS =>
      storeObject_reply_stackLinks_preserves_ipcInvariantFull hOI hP hA hCaller hStasher hS)
    hObjInv hInv h

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.16: and the splice carries the bundle relaxed at a woken caller.**

This is what the removal's own statement needed and what the tombstone below used
to register as owed.  The relaxation is confined to the reciprocal pair's blocking
clause, and a stack-link store neither blocks nor wakes anything, so the splice
transports it for the same reason it transports the full bundle: the same chain,
the same per-store fact, one strength down. -/
theorem cutReplyFrameOut_preserves_ipcInvariantFullExceptReplyLinkage
    {st st' : SystemState} {rid : SeLe4n.ReplyId} {woken : SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFullExceptReplyLinkage st woken)
    (h : cutReplyFrameOut st rid = .ok st') :
    ipcInvariantFullExceptReplyLinkage st' woken :=
  cutReplyFrameOut_transport (P := fun s => ipcInvariantFullExceptReplyLinkage s woken)
    (fun hOI hP hA hCaller hStasher hS =>
      storeObject_reply_stackLinks_preserves_ipcInvariantFullExceptReplyLinkage
        hOI hP hA hCaller hStasher hS)
    hObjInv hInv h

/-- The fold inherits it. -/
theorem cutReplyFrameOutOrSelf_preserves_ipcInvariantFull
    (st : SystemState) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st) :
    ipcInvariantFull (cutReplyFrameOutOrSelf st rid) := by
  rcases cutReplyFrameOutOrSelf_cases st rid with h | h
  · rw [h]; exact hInv
  · exact cutReplyFrameOut_preserves_ipcInvariantFull hObjInv hInv h

/-- WS-RR RR8.16: and so does the relaxed form. -/
theorem cutReplyFrameOutOrSelf_preserves_ipcInvariantFullExceptReplyLinkage
    (st : SystemState) (rid : SeLe4n.ReplyId) (woken : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFullExceptReplyLinkage st woken) :
    ipcInvariantFullExceptReplyLinkage (cutReplyFrameOutOrSelf st rid) woken := by
  rcases cutReplyFrameOutOrSelf_cases st rid with h | h
  · rw [h]; exact hInv
  · exact cutReplyFrameOut_preserves_ipcInvariantFullExceptReplyLinkage hObjInv hInv h

/-- **WS-RR RR8.7**: and the fold over a thread's own reply object inherits it.

The cancellation's reply arm splices at `tcb.replyObject`, which is `none` for a
victim holding no Reply and the `…OrSelf` fold otherwise — so the arm's bundle
carriage reaches the removal's through this one case split rather than through a
second copy of the store-frame argument. -/
theorem cutThreadReplyFrameOut_preserves_ipcInvariantFull
    (st : SystemState) (tcb : TCB)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantFull st) :
    ipcInvariantFull (cutThreadReplyFrameOut st tcb) := by
  unfold cutThreadReplyFrameOut
  cases tcb.replyObject with
  | none => exact hInv
  | some rid => exact cutReplyFrameOutOrSelf_preserves_ipcInvariantFull st rid hObjInv hInv

/-! ### WS-RR RR8.7 — `removeCallerReplyFrame`'s bundle statement is RETIRED

`removeCallerReplyFrame_preserves_ipcInvariantFull` (WS-RM RM1.5, `v0.35.6`) was
**vacuous** and is deleted rather than kept beside a correct statement.  It asked
for the full `ipcInvariantFull` of the state the removal runs on *together with*
that state's answered caller not being `.blockedOnReply`, and the bundle's
`replyCallerLinkageReciprocal` says a Reply whose `caller` names a thread has that
thread `.blockedOnReply`.  No state satisfies both, so it asserted nothing about
the removal while its name read as coverage of it; it had no consumer anywhere in
the tree, so nothing rested on it.

What replaced its content is
`consumeCallerReply_establishes_ipcInvariantFull_of_exceptReplyLinkage` above,
which takes the honest pre-state — the bundle with reciprocity relaxed at the
woken caller (`ipcInvariantFullExceptReplyLinkage`).

**What replaced it at WS-RR RR8.16** is
`removeCallerReplyFrame_establishes_ipcInvariantFull_of_exceptReplyLinkage`
below: the removal is the splice then the consume, so its honest form needed the
*splice* to carry the relaxed bundle, and that needed the reciprocal pair to have
a unit at which a `replyLinkageFrame` could transport it
(`replyCallerLinkageReciprocalExcept`).  With those the composite is the splice's
transport followed by the consume's existing theorem, and the two intermediate
facts — that the answered Reply survives the splice with its `caller` and that
the woken caller's TCB survives it verbatim — are discharged there rather than
pushed onto a caller.  The cancellation's reply arm does not consume it: that arm
splices, restores and consumes as three separate steps rather than through this
composite. -/

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.16: the splice frames the reply linkage.**  The transport above at
`P := replyLinkageFrame st`, which is what makes a chain of frames one frame: each
store contributes its own and `replyLinkageFrame.trans` composes it onto the
prefix.  A caller that needs the *caller* agreement across a splice reads
`replyCallerAgree` off this rather than re-deriving it per store. -/
theorem cutReplyFrameOutOrSelf_replyLinkageFrame
    (st : SystemState) (rid : SeLe4n.ReplyId) (hObjInv : st.objects.invExt) :
    replyLinkageFrame st (cutReplyFrameOutOrSelf st rid) :=
  cutReplyFrameOutOrSelf_transport (P := fun s => replyLinkageFrame st s)
    (fun hOI hP hA hCaller _ hS =>
      hP.trans (storeObject_reply_caller_replyLinkageFrame _ _ _ _ _
        ((getReply?_eq_some_iff _ _ _).mp hA) hCaller hOI hS))
    st rid hObjInv (replyLinkageFrame.refl st)

open SeLe4n.Model.SystemState in
/-- **WS-RR RR8.16: `removeCallerReplyFrame` establishes the whole IPC bundle from
the honest pre-state** — the statement WS-RR RR8.7 deleted a *vacuous* version of
and registered the honest one as owed.

Every hypothesis is about the state the **removal** runs on, not about the state
its second half runs on: the splice is a Reply-only write, so the answered Reply's
`caller` survives it (`replyCallerAgree`) and the woken caller's TCB survives it
verbatim (`cutReplyFrameOutOrSelf_tcb_backward`), and both facts are discharged
here rather than pushed onto a caller who would have to reason about an
intermediate state the operation does not rest at.

`hCallerWoken` beside the relaxed bundle is satisfiable rather than
self-defeating, which is the whole content of WS-RR RR8.7: asked beside the
*full* bundle it contradicts reciprocity, and the two theorems that used to ask
for that pair asserted nothing. -/
theorem removeCallerReplyFrame_establishes_ipcInvariantFull_of_exceptReplyLinkage
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (r0 : SeLe4n.Kernel.Reply)
    (hInv : ipcInvariantFullExceptReplyLinkage st caller) (hObjInv : st.objects.invExt)
    (hGetR0 : st.getReply? rid = some r0) (hLinked : r0.caller = some caller)
    (hCallerWoken : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    ipcInvariantFull st' := by
  -- The answered Reply survives the splice with its `caller` untouched.
  obtain ⟨r1, hR1Obj, hR1Caller⟩ :=
    ((cutReplyFrameOutOrSelf_replyLinkageFrame st rid hObjInv).replyCallerAgree
      rid (some caller)).mpr ⟨r0, (getReply?_eq_some_iff _ _ _).mp hGetR0, hLinked⟩
  rw [removeCallerReplyFrame_eq] at hStep
  exact consumeCallerReply_establishes_ipcInvariantFull_of_exceptReplyLinkage
    (cutReplyFrameOutOrSelf st rid) st' caller rid r1
    (cutReplyFrameOutOrSelf_preserves_ipcInvariantFullExceptReplyLinkage st rid caller
      hObjInv hInv)
    (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv)
    ((getReply?_eq_some_iff _ _ _).mpr hR1Obj) hR1Caller
    (fun tcb hTcb => hCallerWoken tcb
      (cutReplyFrameOutOrSelf_tcb_backward st rid hObjInv caller.toObjId tcb hTcb))
    hStep

/-! ### WS-SM SM6.D reply-fold foundation (PR #827 review #3)

`consumeCallerReply` tears down the answered TCB↔Reply link (`reply.caller := none`
+ caller `tcb.replyObject := none`). PR #827 #3 folds it into the `endpointReply` /
`endpointReplyRecv` primitives so a *direct* reply consumes the link (establishing
`replyCallerLinkageReciprocal` internally and de-threading `hRCLRecip'`), and the
redundant separate `consumeCallerReply` is dropped from `replyBody` / `endpointReplyRecvOnCore`
/ the live `.reply` dispatch. These `consumeCallerReply_preserves_*` lemmas are the
per-conjunct frames the folded preservation peels consume. Each composes a `.reply`
store frame (the reply-leg write, a no-op when the reply is absent) with a `.tcb`
`replyObject := none` store frame (queue links / `ipcState` unchanged). -/

open SeLe4n.Model.SystemState in
/-- `consumeCallerReply` preserves the 14-conjunct `ipcInvariantCore`. The reply write
frames the core (`storeObject_reply_preserves_ipcInvariantCore`; a no-op when the reply
is absent) and the `replyObject := none` TCB write frames it
(`storeObject_tcb_replyObject_preserves_ipcInvariantCore`). -/
theorem consumeCallerReply_preserves_ipcInvariantCore
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : ipcInvariantCore st)
    (hStep : SystemState.consumeCallerReply caller rid st = .ok ((), st')) :
    ipcInvariantCore st' := by
  unfold SystemState.consumeCallerReply at hStep
  cases hCons : SystemState.consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 : st1.objects.invExt :=
      consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have hCore1 : ipcInvariantCore st1 := by
      unfold SystemState.consumeReply at hCons
      cases hGetR : st.getReply? rid with
      | none =>
        simp only [hGetR, Except.ok.injEq, Prod.mk.injEq, true_and] at hCons
        rw [← hCons]; exact hInv
      | some r =>
        simp only [hGetR] at hCons
        exact storeObject_reply_preserves_ipcInvariantCore st st1 rid.toObjId r
          r.consumed hInv hObjInv
          ((getReply?_eq_some_iff st rid r).mp hGetR) hCons
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact hCore1
    | some tcb =>
      simp only [hT] at hStep
      exact storeObject_tcb_replyObject_preserves_ipcInvariantCore st1 st'
        caller.toObjId tcb none hCore1 hObjInv1
        ((getTcb?_eq_some_iff st1 caller tcb).mp hT) hStep

-- ============================================================================
-- IPC de-threading D2 — de-threaded `ipcInvariantFull` bundle theorems
--
-- `endpointReceiveDual` / `endpointCall` no longer thread the full
-- `replyCallerLinkage st'`. They thread only the reciprocal half
-- (`replyCallerLinkageReciprocal st'`, threaded pre-#7.4) and **establish** the third
-- clause (`blockedOnReplyHasReplyObject st'`) concretely from the pre-state via the
-- `*_establishes_blockedOnReplyHasReplyObject` theorems above — closing the #7.4 origin
-- gap at the transition boundary. Placed here (rather than next to the other bundle
-- theorems) to follow the establish theorems they depend on.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- IPC de-threading D3 (the establish): `endpointReceiveDual` **establishes**
`pendingReceiveReplyWellFormed`.

* **No-sender branch** — the receiver blocks and the server-supplied `replyId`
  (when present, named present-free-and-unstashed by `hReplyIdValid`) is stashed.
  The stash-write discharges PRR via `storeObject_establishStash_…`, fed by the
  freshness fact `replyIdEstablishFresh` carried forward through cleanup → enqueue
  → `storeTcbIpcState` (none of which touch a reply's `caller` or any thread's
  stash).
* **Rendezvous branch** — a waiting sender is dequeued and the message delivered.
  No stash is established; the receiver- and sender-completions move threads to
  `.ready` / `.blockedOnReply` (never `.blockedOnReceive`), so PRR frames provided
  those threads were not mid-receive-stash. The dequeued head is a `sendQ` head,
  hence `.blockedOnSend` / `.blockedOnCall` (`hQHBC : queueHeadBlockedConsistent` —
  trivially available in the bundle), never `.blockedOnReceive`. The completing
  receiver is the running thread (`hReceiverNotRecv`, a real precondition — needed
  only when the receiver is *not* the dequeued sender; when it is, the sender
  completion already left it `.ready` / `.blockedOnReply`). A `Call` rendezvous
  additionally links `replyId` to the dequeued caller;
  `linkCallerReply_preserves_…`'s `hNotStashed` is the *unstashed* half of
  `hReplyIdValid` carried to the link site. -/
theorem endpointReceiveDual_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hReplyIdValid : ∀ rid, replyId = some rid → replyIdEstablishFresh st rid)
    (hReceiverNotRecv : ∀ (tcb : TCB), st.getTcb? receiver = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hQHBC : queueHeadBlockedConsistent st)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ =>
        simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : ep.sendHead with
      | some _ =>
        -- Rendezvous branch.
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hHead, hPop] at hStep
        | ok pair =>
          simp only [hHead, hPop] at hStep
          have hObjInvPop : pair.2.2.objects.invExt :=
            endpointQueuePopHead_preserves_objects_invExt endpointId false st pair.2.2 pair.1 pair.2.1 hObjInv hPop
          have hP1 : pendingReceiveReplyWellFormed pair.2.2 :=
            endpointQueuePopHead_preserves_pendingReceiveReplyWellFormed endpointId false st pair.2.2 pair.1 _ hObjInv hInv hPop
          -- `pair.2.1` is the dequeued head's *pre-state* TCB; by `queueHeadBlockedConsistent`
          -- a sendQ head is `.blockedOnSend`/`.blockedOnCall`, never `.blockedOnReceive`.
          have hHeadPre : st.objects[pair.1.toObjId]? = some (.tcb pair.2.1) :=
            endpointQueuePopHead_returns_pre_tcb endpointId false st ep pair.1 pair.2.1 pair.2.2 hObj hPop
          have hHeadIsHead : ep.sendHead = some pair.1 := by
            have := endpointQueuePopHead_returns_head endpointId false st ep pair.1 pair.2.2 hObj hPop
            exact this
          have hHeadNotRecv : ∀ ep', pair.2.1.ipcState ≠ .blockedOnReceive ep' := by
            intro ep' hBlk
            rcases (hQHBC endpointId ep pair.1 pair.2.1 hObj hHeadPre).2 hHeadIsHead with h | h <;>
              rw [hBlk] at h <;> cases h
          -- the dequeued head's ipcState is preserved by PopHead (only queue links change).
          have hHeadNotRecvPop : ∀ (tcb : TCB), pair.2.2.getTcb? pair.1 = some tcb →
              ∀ ep', tcb.ipcState ≠ .blockedOnReceive ep' := by
            intro tcb hTcb ep' hBlk
            obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st pair.2.2 pair.1 pair.1 tcb hObjInv hPop ((getTcb?_eq_some_iff pair.2.2 pair.1 tcb).mp hTcb)
            rw [hHeadPre] at hTcb0
            simp only [Option.some.injEq, KernelObject.tcb.injEq] at hTcb0
            subst hTcb0
            exact hHeadNotRecv ep' (hIpc0 ▸ hBlk)
          cases hSenderIpc : pair.2.1.ipcState with
          | blockedOnCall _ =>
            -- Call path: sender → `.blockedOnReply`, link reply, complete receiver.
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
                have hObjInvMsg : st2.objects.invExt :=
                  storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
                have hP2 : pendingReceiveReplyWellFormed st2 :=
                  storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
                    pair.2.2 st2 pair.1 _ none hObjInvPop hP1 hHeadNotRecvPop hMsg
                have hObjInvEns : (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)).objects.invExt := SystemState.updateTcb_preserves_objects_invExt st2 pair.1 ((TCB.inactiveAfterCall true))
                      (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)
                have hP3 : pendingReceiveReplyWellFormed (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) :=
                  pendingReceiveReplyWellFormed_of_readViewAgreement (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)) hP2
                revert hStep
                cases hPend : storeTcbIpcStateAndMessage (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver .ready _ with
                | ok st4 =>
                  intro h
                  obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                  refine storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
                    (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) st4 receiver .ready _ hObjInvEns hP3 ?_ hPend
                  intro tcb hTcb ep' hBlk
                  have hTcbRaw := (getTcb?_eq_some_iff (st2.updateTcb pair.1 (TCB.inactiveAfterCall true)) receiver tcb).mp hTcb
                  run_links_back (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 pair.1 true (storeTcbIpcStateAndMessage_preserves_objects_invExt _ _ _ _ _ (by assumption) hMsg)) at tcb hTcbRaw
                  have hTcbEns : st2.objects[receiver.toObjId]? = some (.tcb tcb) := hTcbRaw
                  by_cases hRS : receiver = pair.1
                  · -- receiver = dequeued sender: the sender-store left it `.ready`.
                    have hIpcAt : tcb.ipcState = .ready :=
                      storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1 _ none hObjInvPop hMsg tcb (hRS ▸ hTcbEns)
                    rw [hIpcAt] at hBlk; cases hBlk
                  · have hNeObj : receiver.toObjId ≠ pair.1.toObjId :=
                      fun h => hRS (ThreadId.toObjId_injective receiver pair.1 h)
                    have hTcbPop : pair.2.2.objects[receiver.toObjId]? = some (.tcb tcb) := by
                      rwa [storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ none receiver.toObjId hNeObj hObjInvPop hMsg] at hTcbEns
                    obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st pair.2.2 pair.1 receiver tcb hObjInv hPop hTcbPop
                    exact hReceiverNotRecv tcb0 ((getTcb?_eq_some_iff st receiver tcb0).mpr hTcb0) ep' (by rw [hIpc0]; exact hBlk)
                | error _ => simp
            rw [ite_eq_left hLk] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 (.blockedOnReply endpointId) none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hP2 : pendingReceiveReplyWellFormed st2 :=
                storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
                  pair.2.2 st2 pair.1 _ none hObjInvPop hP1 hHeadNotRecvPop hMsg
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
                  -- transport the unstashed-freshness of `rid` from `st` to `st2`.
                  have hFreshSt : replyIdEstablishFresh st rid := hReplyIdValid rid hReplyId
                  have hFreshPop : replyIdEstablishFresh pair.2.2 rid :=
                    endpointQueuePopHead_preserves_replyIdEstablishFresh endpointId false st pair.2.2 pair.1 pair.2.1 rid hObjInv hFreshSt hPop
                  have hFresh2 : replyIdEstablishFresh st2 rid :=
                    storeTcbIpcStateAndMessage_preserves_replyIdEstablishFresh pair.2.2 st2 pair.1 _ none rid hObjInvPop hFreshPop hMsg
                  have hPLink : pendingReceiveReplyWellFormed stLinked :=
                    linkCallerReply_preserves_pendingReceiveReplyWellFormed st2 stLinked pair.1 rid hObjInvMsg hP2 hFresh2.2 hLink
                  revert hStep
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready _ with
                  | ok st4 =>
                    intro h
                    obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                    -- receiver-completion frames PRR: receiver not `.blockedOnReceive` at `stLinked`.
                    refine storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
                      stLinked st4 receiver .ready _ hObjInvLink hPLink ?_ hPend
                    intro tcb hTcb ep' hBlk
                    -- back `stLinked` → `st2` (linkCallerReply preserves the receiver's ipcState).
                    obtain ⟨tcbL, hTcbL, hIpcL⟩ := linkCallerReply_tcb_ipcState_backward st2 stLinked pair.1 rid receiver tcb hObjInvMsg hLink ((getTcb?_eq_some_iff stLinked receiver tcb).mp hTcb)
                    by_cases hRS : receiver = pair.1
                    · -- receiver = dequeued sender: at `st2` it is `.blockedOnReply` (sender-store).
                      have hIpcAt : tcbL.ipcState = .blockedOnReply endpointId :=
                        storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1 _ none hObjInvPop hMsg tcbL (hRS ▸ hTcbL)
                      rw [← hIpcL, hIpcAt] at hBlk; cases hBlk
                    · -- receiver ≠ sender: the receiver slot is untouched by the sender-store.
                      have hNeObj : receiver.toObjId ≠ pair.1.toObjId :=
                        fun h => hRS (ThreadId.toObjId_injective receiver pair.1 h)
                      have hTcbPop : pair.2.2.objects[receiver.toObjId]? = some (.tcb tcbL) := by
                        rwa [storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ none receiver.toObjId hNeObj hObjInvPop hMsg] at hTcbL
                      obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st pair.2.2 pair.1 receiver tcbL hObjInv hPop hTcbPop
                      exact hReceiverNotRecv tcb0 ((getTcb?_eq_some_iff st receiver tcb0).mpr hTcb0) ep' (by rw [hIpc0, hIpcL]; exact hBlk)
                  | error _ => simp
          | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnReply _ =>
            -- Send path: sender → `.ready`, complete receiver.
            simp only [hSenderIpc] at hStep
            cases hMsg : storeTcbIpcStateAndMessage pair.2.2 pair.1 .ready none with
            | error e => simp [hMsg] at hStep
            | ok st2 =>
              simp only [hMsg] at hStep
              have hObjInvMsg : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt pair.2.2 st2 pair.1 _ none hObjInvPop hMsg
              have hP2 : pendingReceiveReplyWellFormed st2 :=
                storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
                  pair.2.2 st2 pair.1 _ none hObjInvPop hP1 hHeadNotRecvPop hMsg
              have hObjInvEns : (ensureRunnable st2 pair.1).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
              have hP3 : pendingReceiveReplyWellFormed (ensureRunnable st2 pair.1) :=
                pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st2 pair.1) hP2
              revert hStep
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 pair.1) receiver .ready _ with
              | ok st4 =>
                intro h
                obtain ⟨_, hEq⟩ := Prod.mk.inj (Except.ok.inj h); subst hEq
                refine storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
                  (ensureRunnable st2 pair.1) st4 receiver .ready _ hObjInvEns hP3 ?_ hPend
                intro tcb hTcb ep' hBlk
                have hTcbRaw := (getTcb?_eq_some_iff (ensureRunnable st2 pair.1) receiver tcb).mp hTcb
                run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at tcb hTcbRaw
                have hTcbEns : st2.objects[receiver.toObjId]? = some (.tcb tcb) := hTcbRaw
                by_cases hRS : receiver = pair.1
                · -- receiver = dequeued sender: the sender-store left it `.ready`.
                  have hIpcAt : tcb.ipcState = .ready :=
                    storeTcbIpcStateAndMessage_ipcState_eq pair.2.2 st2 pair.1 _ none hObjInvPop hMsg tcb (hRS ▸ hTcbEns)
                  rw [hIpcAt] at hBlk; cases hBlk
                · have hNeObj : receiver.toObjId ≠ pair.1.toObjId :=
                    fun h => hRS (ThreadId.toObjId_injective receiver pair.1 h)
                  have hTcbPop : pair.2.2.objects[receiver.toObjId]? = some (.tcb tcb) := by
                    rwa [storeTcbIpcStateAndMessage_preserves_objects_ne pair.2.2 st2 pair.1 _ none receiver.toObjId hNeObj hObjInvPop hMsg] at hTcbEns
                  obtain ⟨tcb0, hTcb0, hIpc0⟩ := endpointQueuePopHead_tcb_ipcState_backward endpointId false st pair.2.2 pair.1 receiver tcb hObjInv hPop hTcbPop
                  exact hReceiverNotRecv tcb0 ((getTcb?_eq_some_iff st receiver tcb0).mpr hTcb0) ep' (by rw [hIpc0]; exact hBlk)
              | error _ => simp
      | none =>
        -- No-sender branch: cleanup → enqueue → block → establish stash.
        cases hChecked : cleanupPreReceiveDonationChecked st receiver with
        | error _ => simp [hHead, hChecked] at hStep
        | ok stClean =>
          have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
            (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
          simp only [hHead, hChecked] at hStep
          rw [hBridge] at hStep
          have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hPClean : pendingReceiveReplyWellFormed (cleanupPreReceiveDonation st receiver) :=
            cleanupPreReceiveDonation_preserves_pendingReceiveReplyWellFormed st receiver hObjInv hInv
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hObjInvEnq : st1.objects.invExt :=
              endpointQueueEnqueue_preserves_objects_invExt endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
            have hP1 : pendingReceiveReplyWellFormed st1 :=
              endpointQueueEnqueue_preserves_pendingReceiveReplyWellFormed endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hPClean hEnq
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hObjInv2 : st2.objects.invExt :=
                storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInvEnq hIpc
              have hP2 : pendingReceiveReplyWellFormed st2 :=
                storeTcbIpcStateAndMessage_preserves_pendingReceiveReplyWellFormed st1 st2 receiver _ none hObjInvEnq hP1
                  (fun _tcb _rid _hTcb _hStash => ⟨endpointId, rfl⟩) hIpc
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks st2 receiver) hP2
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
                cases hStash : storeObject receiver.toObjId (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId }) (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => simp [hStash] at hStep
                | ok pStash =>
                  obtain ⟨_, stStashed⟩ := pStash
                  simp only [hStash, Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  have hRecvObj : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
                    (getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
                  -- the receiver is now `.blockedOnReceive` (the prior store set it).
                  have hRecvBlk : rTcb.ipcState = .blockedOnReceive endpointId :=
                    storeTcbIpcStateAndMessage_ipcState_eq st1 st2 receiver _ none hObjInvEnq hIpc rTcb hRecvObj
                  have hPStash : pendingReceiveReplyWellFormed stStashed := by
                    cases hReplyId : replyId with
                    | none =>
                      -- stash cleared to `none`: C1/C2 obligations are vacuous (no new stash).
                      have hRec0 : st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver = st2 := by
                        rw [hReplyId]; rfl
                      rw [hRec0] at hStash
                      refine storeObject_tcb_preserves_pendingReceiveReplyWellFormed
                        st2 stStashed receiver rTcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId }
                        hObjInv2 hGetR hP2 ?_ ?_ ?_ hStash
                      · intro rid hStashSome; rw [hReplyId] at hStashSome; cases hStashSome
                      · intro rid hStashSome; rw [hReplyId] at hStashSome; cases hStashSome
                      · intro rid hStashSome; rw [hReplyId] at hStashSome; cases hStashSome
                    | some rid =>
                      -- establish a fresh stash; transport freshness of `rid` to `st2`.
                      have hFreshSt : replyIdEstablishFresh st rid := hReplyIdValid rid hReplyId
                      have hFreshClean : replyIdEstablishFresh (cleanupPreReceiveDonation st receiver) rid :=
                        cleanupPreReceiveDonation_preserves_replyIdEstablishFresh st receiver rid hObjInv hFreshSt
                      have hFreshEnq : replyIdEstablishFresh st1 rid :=
                        endpointQueueEnqueue_preserves_replyIdEstablishFresh endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 rid hObjInvClean hFreshClean hEnq
                      have hFresh2 : replyIdEstablishFresh st2 rid :=
                        storeTcbIpcStateAndMessage_preserves_replyIdEstablishFresh st1 st2 receiver _ none rid hObjInvEnq hFreshEnq hIpc
                      have hCode : SeLe4n.ReplyId.linkCode replyId = rid.word := by
                        rw [hReplyId]; rfl
                      rw [hCode] at hStash hObjInv2r
                      obtain ⟨⟨hFreeR, hUnstashed⟩, hRecorded⟩ :=
                        recordReplyStasher_establishFresh st2 rid receiver
                          (endpointQueueEnqueue_ok_link_ne hEnq) hObjInv2 hFresh2
                      refine storeObject_establishStash_pendingReceiveReplyWellFormed
                        _ stStashed receiver rTcb _ rid hObjInv2r
                        ((SystemState.recordReplyStasher_getTcb? st2 _ receiver hObjInv2 receiver).trans hGetR)
                        ?_ ?_ (let ⟨x, hx, hxc, _⟩ := hFreeR; ⟨x, hx, hxc⟩) hUnstashed hRecorded
                        (recordReplyStasher_preserves_pendingReceiveReplyWellFormed st2 rid receiver
                          hObjInv2 hP2 hFresh2) hStash
                      · obtain ⟨_, _, _, hr0⟩ := hFreeR
                        exact SeLe4n.ReplyId.ofLinkCode_linkCode (some rid) (fun e => hr0 (Option.some.inj e))
                      · exact ⟨endpointId, by rw [hRecvBlk]⟩
                  exact pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (removeRunnable_objectsAgreeOffRunLinks stStashed receiver) hPStash

open SeLe4n.Model.SystemState in
/-- D3 (Step 4): `ipcUnwrapCaps` frames `pendingReceiveReplyWellFormed`. Cap transfer
writes only CNode slots at the receive slot's CNode (and CDT lifecycle fields) — never a `.reply`
object and never any TCB's `pendingReceiveReply`. So C1 (stash ⇒ `.blockedOnReceive`
∧ reply-present-free) and C2 (injective) transport backward through the full-TCB
preservation `ipcUnwrapCaps_tcb_backward`, and C1's reply-present half forward through
`ipcUnwrapCaps_preserves_reply_objects`. -/
theorem ipcUnwrapCaps_preserves_pendingReceiveReplyWellFormed
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st
             = .ok (summary, st')) :
    pendingReceiveReplyWellFormed st' := by
  refine ⟨?_, ?_, ?_⟩
  · -- C1
    intro tid tcb rid hTcb hStash
    obtain ⟨t0, hTcbSt, hw⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
      st st' summary tid.toObjId tcb hObjInv hStep ((getTcb?_eq_some_iff st' tid tcb).mp hTcb)
    have hS0 : t0.pendingReceiveReply = some rid := by
      rw [← hStash]; exact TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) rfl
    obtain ⟨hBlk, r, hr, hrc⟩ := hInv.1 tid t0 rid ((getTcb?_eq_some_iff st tid t0).mpr hTcbSt) hS0
    have hI : tcb.ipcState = t0.ipcState := TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) rfl
    refine ⟨hI ▸ hBlk, r, ?_, hrc⟩
    rw [getReply?_eq_some_iff]
    exact ipcUnwrapCaps_preserves_reply_objects caps endpointId rtcb slot?
      st st' summary rid.toObjId r ((getReply?_eq_some_iff st rid r).mp hr) hObjInv hStep
  · -- C2 (injectivity)
    intro tid₁ tid₂ tcb₁ tcb₂ rid hTcb₁ hTcb₂ hStash₁ hStash₂
    obtain ⟨u₁, hTcbSt₁, hw₁⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
      st st' summary tid₁.toObjId tcb₁ hObjInv hStep ((getTcb?_eq_some_iff st' tid₁ tcb₁).mp hTcb₁)
    obtain ⟨u₂, hTcbSt₂, hw₂⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
      st st' summary tid₂.toObjId tcb₂ hObjInv hStep ((getTcb?_eq_some_iff st' tid₂ tcb₂).mp hTcb₂)
    have hS₁ : u₁.pendingReceiveReply = some rid := by
      rw [← hStash₁]; exact TCB.of_withoutLinks_eq hw₁ (fun _ => Iff.rfl) rfl
    have hS₂ : u₂.pendingReceiveReply = some rid := by
      rw [← hStash₂]; exact TCB.of_withoutLinks_eq hw₂ (fun _ => Iff.rfl) rfl
    exact hInv.2.1 tid₁ tid₂ u₁ u₂ rid ((getTcb?_eq_some_iff st tid₁ u₁).mpr hTcbSt₁)
      ((getTcb?_eq_some_iff st tid₂ u₂).mpr hTcbSt₂) hS₁ hS₂
  · -- C3 (the stasher record): TCBs pull back, Replies are kept.
    intro tid tcb rid hTcb hStash
    obtain ⟨t0, hTcbSt, hw⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
      st st' summary tid.toObjId tcb hObjInv hStep ((getTcb?_eq_some_iff st' tid tcb).mp hTcb)
    have hS0 : t0.pendingReceiveReply = some rid := by
      rw [← hStash]; exact TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) rfl
    obtain ⟨r, hr, hrs⟩ := hInv.2.2 tid t0 rid ((getTcb?_eq_some_iff st tid t0).mpr hTcbSt) hS0
    refine ⟨r, ?_, hrs⟩
    rw [getReply?_eq_some_iff]
    exact ipcUnwrapCaps_preserves_reply_objects caps endpointId rtcb slot?
      st st' summary rid.toObjId r ((getReply?_eq_some_iff st rid r).mp hr) hObjInv hStep

-- WS-SM SM6.D reply-fold (PR #827 review #3):
-- `endpointReplyRecv_preserves_pendingReceiveReplyWellFormed` moved below the
-- late `consumeCallerReply` frames (`pendingReceiveReplyWellFormed` /
-- `queueHeadBlockedConsistent`) it now peels through — see the folded-peel
-- section above the `ipcInvariantFull` bundles.

open SeLe4n.Model.SystemState in
/-- D3 (Step 5): `endpointReceiveDualWithCaps` **establishes** `pendingReceiveReplyWellFormed`
— the base `endpointReceiveDual` establishes it (carrying `hReplyIdValid` / `hReceiverNotRecv`
/ `hQHBC`), and the optional `ipcUnwrapCaps` cap-transfer frames it. -/
theorem endpointReceiveDualWithCaps_preserves_pendingReceiveReplyWellFormed
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hReplyIdValid : ∀ rid, replyId = some rid → replyIdEstablishFresh st rid)
    (hReceiverNotRecv : ∀ (tcb : TCB), st.getTcb? receiver = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hQHBC : queueHeadBlockedConsistent st)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    pendingReceiveReplyWellFormed st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hPMid := endpointReceiveDual_preserves_pendingReceiveReplyWellFormed st stMid endpointId
      receiver sid replyId hObjInv hInv hReplyIdValid hReceiverNotRecv hQHBC hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    -- PR #873 round 8: a receive that dequeued nothing returns the bare
    -- transition's post-state, so the clause is the one it already gives.
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hPMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      have hMidR := pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks hAR hPMid
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hMidR
      · exact ipcUnwrapCaps_preserves_pendingReceiveReplyWellFormed _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

open SeLe4n.Model.SystemState in
/-- D3: `endpointSendDualWithCaps` preserves `pendingReceiveReplyWellFormed` — the base
`endpointSendDual` frames it (`hSenderNotRecv`), and the optional cap-transfer leg
(`ipcUnwrapCaps`) frames it. -/
theorem endpointSendDualWithCaps_preserves_pendingReceiveReplyWellFormed
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hSenderNotRecv : ∀ (tcb : TCB), st.getTcb? sender = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    pendingReceiveReplyWellFormed st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hPMid := endpointSendDual_preserves_pendingReceiveReplyWellFormed st stMid endpointId
      sender payload hObjInv hInv hSenderNotRecv hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks hAR hPMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_pendingReceiveReplyWellFormed _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

open SeLe4n.Model.SystemState in
/-- D3: `endpointCallWithCaps` preserves `pendingReceiveReplyWellFormed` — the base
`endpointCall` frames it (`hCallerNotRecv`; no fresh stash is established, so the
pre-state PRR suffices), and the optional cap-transfer leg (`ipcUnwrapCaps`) frames it. -/
theorem endpointCallWithCaps_preserves_pendingReceiveReplyWellFormed
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hCallerNotRecv : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    pendingReceiveReplyWellFormed st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hPMid := endpointCall_preserves_pendingReceiveReplyWellFormed st stMid endpointId
      caller payload hObjInv hInv hCallerNotRecv hCall
    have hObjInvMid := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks hAR hPMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_pendingReceiveReplyWellFormed _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

-- WS-SM SM6.D reply-fold (PR #827 review #3):
-- `endpointReplyRecv_preserves_endpointQueueTailBlockedConsistent` moved below
-- the late `consumeCallerReply_preserves_queueHeadBlockedConsistent` frame it
-- now peels through — see the folded-peel section above the `ipcInvariantFull`
-- bundles.

-- ============================================================================
-- D4: transition-level frames for the cleanly-composing transitions
-- (no enqueue-to-blocking-state; see file note on the deferred transitions).
-- ============================================================================

-- WS-SM SM6.D reply-fold (PR #827 review #3):
-- `endpointReply_preserves_queueHeadBlockedConsistent` moved below the late
-- `consumeCallerReply_preserves_queueHeadBlockedConsistent` frame it now peels
-- through — see the folded-peel section above the `ipcInvariantFull` bundles.

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- `endpointSendDualWithCaps` keeps the notification binding reciprocity: the
send is a `kindPreservingWrite`, and the capability transfer writes CNodes only. -/
theorem endpointSendDualWithCaps_preserves_notificationBindingReciprocal
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hNBR : notificationBindingReciprocal st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    notificationBindingReciprocal st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := notificationBindingReciprocal.of_kindPreservingWrite
      (endpointSendDual_kindPreservingWrite st stMid endpointId sender payload hObjInv hSend) hNBR
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hMidR := notificationBindingReciprocal.of_codes (.of_objects_eq hO) hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact notificationBindingReciprocal.of_codes
        (ipcUnwrapCaps_sameNotificationBindings _ _ _ _ stR _ _
          (hO ▸ hObjInvMid) hU) hMidR
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- `endpointReceiveDualWithCaps` keeps the notification binding reciprocity. -/
theorem endpointReceiveDualWithCaps_preserves_notificationBindingReciprocal
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hNBR : notificationBindingReciprocal st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    notificationBindingReciprocal st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hMid := notificationBindingReciprocal.of_kindPreservingWrite
      (endpointReceiveDual_kindPreservingWrite st stMid endpointId receiver sid replyId hObjInv hRecv)
      hNBR
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hMid
    | some _ =>
    simp [hRv] at hStep
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hMidR := notificationBindingReciprocal.of_codes (.of_objects_eq hO) hMid
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hMidR
      · exact notificationBindingReciprocal.of_codes
          (ipcUnwrapCaps_sameNotificationBindings _ _ _ _ stR _ _
            (hO ▸ hObjInvMid) hU) hMidR
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- `endpointCallWithCaps` keeps the notification binding reciprocity. -/
theorem endpointCallWithCaps_preserves_notificationBindingReciprocal
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hNBR : notificationBindingReciprocal st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    notificationBindingReciprocal st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := notificationBindingReciprocal.of_kindPreservingWrite
      (endpointCall_kindPreservingWrite st stMid endpointId caller payload hObjInv hCall) hNBR
    have hObjInvMid := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hMidR := notificationBindingReciprocal.of_codes (.of_objects_eq hO) hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact notificationBindingReciprocal.of_codes
        (ipcUnwrapCaps_sameNotificationBindings _ _ _ _ stR _ _
          (hO ▸ hObjInvMid) hU) hMidR
open SeLe4n.Model.SystemState in

/-- IPC de-threading D2 (de-threaded): `endpointReceiveDual` preserves `ipcInvariantFull`,
**establishing** the `replyCallerLinkage` third clause rather than threading it.
`allPendingMessagesBounded` / `badgeWellFormed` derived internally. -/
theorem endpointReceiveDual_preserves_ipcInvariantFull
    (endpointId : SeLe4n.ObjId) (receiver senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    -- **WS-OD OD4.4**: the receive-block arm runs the pre-receive cleanup, whose
    -- pop hands the receiver's donated context to the outer caller its reply
    -- stack names once that stack is deeper than one frame.  This says that
    -- thread is a proper waiting donor nobody else owns — the one clause of the
    -- pop's outer-caller obligation no O(1) guard can decide.  Vacuous on every
    -- state whose context heads no stack, which is every state before OD4.1's
    -- push and every depth-1 state after it.
    (hStackValid : cleanupDonationStackValid st receiver)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hReplyIdValid : ∀ rid, replyId = some rid → replyIdEstablishFresh st rid)
    (hReceiverNotRecv : ∀ (tcb : TCB), st.getTcb? receiver = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the running receiver is `.ready` (establishes `donationOwnerValid`).
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` **established** from the pre-state — the rewritten
  -- sender is the sendQ head (`.blockedOnSend`/`.blockedOnCall` via `hQHBC`) and the running
  -- receiver is `.ready` (`hReceiverReady`); the blocking branch returns the receiver's *own*
  -- donation (`cleanupPreReceiveDonation`, sound by `donationOwnerUnique`).
  have hDOVest := endpointReceiveDual_preserves_donationOwnerValid st st' endpointId receiver senderId
    replyId hInv.donationOwnerValid hInv.donationOwnerUnique hStackValid
    hRings.queueHeadBlockedConsistent hReceiverReady hObjInv hStep
  exact ⟨endpointReceiveDual_preserves_ipcInvariant st st' endpointId receiver senderId replyId hInv.1 hObjInv hStep,
   endpointReceiveDual_preserves_allPendingMessagesBounded endpointId receiver senderId replyId st st' hInv.2.1 hObjInv hStep,
   endpointReceiveDual_preserves_badgeWellFormed endpointId receiver senderId replyId st st' hInv.2.2.1 hObjInv hStep,
   -- WS-RR RR3.3: `blockedThreadsPendingMessageConsistent` **established** from the pre-state.
   endpointReceiveDual_preserves_blockedThreadsPendingMessageConsistent st st' endpointId receiver
     senderId replyId hObjInv hInv.blockedThreadsPendingMessageConsistent hStep,
   endpointReceiveDual_preserves_blockedThreadTimeoutConsistent st st' endpointId receiver senderId replyId hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   endpointReceiveDual_preserves_donationBudgetTransfer st st' endpointId receiver senderId replyId hInv.donationBudgetTransfer hObjInv hStep,
   ⟨endpointReceiveDual_preserves_replyCallerLinkageReciprocal st st' endpointId receiver
      senderId replyId hObjInv hInv.replyCallerLinkage.1 hRings.queueHeadBlockedConsistent hReceiverReady hStep,
    endpointReceiveDual_establishes_blockedOnReplyHasReplyObject st st' endpointId
      receiver senderId replyId hInv.replyCallerLinkage.2 hObjInv hStep⟩,
   -- IPC de-threading D3: **establish** PRR from the pre-state (was threaded `hPRR'`).
   endpointReceiveDual_preserves_pendingReceiveReplyWellFormed st st' endpointId receiver senderId
     replyId hObjInv hInv.pendingReceiveReplyWellFormed hReplyIdValid hReceiverNotRecv
     hRings.queueHeadBlockedConsistent hStep,
   endpointReceiveDual_preserves_donationOwnerUnique st st' endpointId receiver senderId replyId
     hInv.donationOwnerUnique hObjInv hStackValid hStep,
   notificationBindingReciprocal.of_kindPreservingWrite
     (endpointReceiveDual_kindPreservingWrite st st' endpointId receiver senderId replyId hObjInv
       hStep) hInv.notificationBindingReciprocal⟩

/-- IPC de-threading D2 (de-threaded): `endpointCall` preserves `ipcInvariantFull`,
**establishing** the `replyCallerLinkage` third clause rather than threading it.
`allPendingMessagesBounded` / `badgeWellFormed` derived internally. -/
theorem endpointCall_preserves_ipcInvariantFull
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hCallerNotRecv : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the syscall caller is running, not awaiting a reply.
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` **established** from the pre-state — the rewritten
  -- receiver is the receiveQ head (`.blockedOnReceive` via `hRings.queueHeadBlockedConsistent`) and
  -- the caller is running (`hCallerNotReply`); the caller is *set* `.blockedOnReply` but was not
  -- one before, so no existing owner witness is lost.
  have hDOVest := endpointCall_preserves_donationOwnerValid st st' endpointId caller payload
    hObjInv hRings.queueHeadBlockedConsistent hCallerNotReply hInv.donationOwnerValid hStep
  exact ⟨endpointCall_preserves_ipcInvariant st st' endpointId caller payload hInv.1 hObjInv hStep,
   endpointCall_preserves_allPendingMessagesBounded st st' endpointId caller payload hInv.2.1 hObjInv hStep,
   endpointCall_preserves_badgeWellFormed st st' endpointId caller payload hInv.2.2.1 hObjInv hStep,
   -- WS-RR RR3.3: `blockedThreadsPendingMessageConsistent` **established** from the pre-state.
   endpointCall_preserves_blockedThreadsPendingMessageConsistent st st' endpointId caller payload
     hObjInv hInv.blockedThreadsPendingMessageConsistent hStep,
   endpointCall_preserves_blockedThreadTimeoutConsistent st st' endpointId caller payload hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   donationBudgetTransfer_of_sameSchedContextBindings
     (endpointCall_sameSchedContextBindings st st' endpointId caller payload hObjInv hStep)
     hInv.donationBudgetTransfer,
   ⟨endpointCall_preserves_replyCallerLinkageReciprocal st st' endpointId caller payload hObjInv
      hInv.replyCallerLinkage.1 hRings.queueHeadBlockedConsistent hCallerNotReply hStep,
    endpointCall_establishes_blockedOnReplyHasReplyObject st st' endpointId caller payload
      hInv.replyCallerLinkage.2 hObjInv hStep⟩,
   -- IPC de-threading D3: **establish** PRR from the pre-state (was threaded `hPRR'`).
   endpointCall_preserves_pendingReceiveReplyWellFormed st st' endpointId caller payload hObjInv
     hInv.pendingReceiveReplyWellFormed hCallerNotRecv hStep,
   donationOwnerUnique_of_sameSchedContextBindings
     (endpointCall_sameSchedContextBindings st st' endpointId caller payload hObjInv hStep)
     hInv.donationOwnerUnique,
   notificationBindingReciprocal.of_kindPreservingWrite
     (endpointCall_kindPreservingWrite st st' endpointId caller payload hObjInv hStep)
     hInv.notificationBindingReciprocal⟩

/-- IPC de-threading D2 (de-threaded): `endpointSendDual` preserves `ipcInvariantFull`,
*preserving* the `replyCallerLinkage` third clause (framed — `endpointSendDual` never
introduces a `.blockedOnReply` thread) rather than threading it.
`allPendingMessagesBounded` / `badgeWellFormed` derived internally. -/
theorem endpointSendDual_preserves_ipcInvariantFull
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hSenderNotRecv : ∀ (tcb : TCB), st.getTcb? sender = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the syscall caller is running, not awaiting a reply.
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` **established** from the pre-state — the only
  -- TCBs rewritten are the rendezvous receiver (the receiveQ head, `.blockedOnReceive` via
  -- `hRings.queueHeadBlockedConsistent`) and the running `sender` (`hSenderNotReply`), neither a
  -- `.blockedOnReply` donation owner.
  have hDOVest := endpointSendDual_preserves_donationOwnerValid st st' endpointId sender payload
    hObjInv hRings.queueHeadBlockedConsistent hSenderNotReply hInv.donationOwnerValid hStep
  exact ⟨endpointSendDual_preserves_ipcInvariant st st' endpointId sender payload hInv.1 hObjInv hStep,
   endpointSendDual_preserves_allPendingMessagesBounded st st' endpointId sender payload hInv.2.1 hObjInv hStep,
   endpointSendDual_preserves_badgeWellFormed st st' endpointId sender payload hInv.2.2.1 hObjInv hStep,
   -- WS-RR RR3.3: `blockedThreadsPendingMessageConsistent` **established** from the pre-state.
   endpointSendDual_preserves_blockedThreadsPendingMessageConsistent st st' endpointId sender payload
     hObjInv hInv.blockedThreadsPendingMessageConsistent hStep,
   endpointSendDual_preserves_blockedThreadTimeoutConsistent st st' endpointId sender payload hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   donationBudgetTransfer_of_sameSchedContextBindings
     (endpointSendDual_sameSchedContextBindings st st' endpointId sender payload hObjInv hStep)
     hInv.donationBudgetTransfer,
   ⟨endpointSendDual_preserves_replyCallerLinkageReciprocal st st' endpointId sender payload hObjInv
      hInv.replyCallerLinkage.1 hRings.queueHeadBlockedConsistent hSenderNotReply hStep,
    endpointSendDual_preserves_blockedOnReplyHasReplyObject st st' endpointId sender payload
      hInv.replyCallerLinkage.2 hObjInv hStep⟩,
   endpointSendDual_preserves_pendingReceiveReplyWellFormed st st' endpointId sender payload hObjInv
     hInv.pendingReceiveReplyWellFormed hSenderNotRecv hStep,
   donationOwnerUnique_of_sameSchedContextBindings
     (endpointSendDual_sameSchedContextBindings st st' endpointId sender payload hObjInv hStep)
     hInv.donationOwnerUnique,
   notificationBindingReciprocal.of_kindPreservingWrite
     (endpointSendDual_kindPreservingWrite st st' endpointId sender payload hObjInv hStep)
     hInv.notificationBindingReciprocal⟩

/-- IPC de-threading D2 (de-threaded): `notificationSignal` preserves `ipcInvariantFull`,
*preserving* the `replyCallerLinkage` third clause (framed) rather than threading it.
All four core components derived internally. -/
theorem notificationSignal_preserves_ipcInvariantFull
    (st st' : SystemState)
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt)
    -- IPC de-threading D1: `blockedThreadsPendingMessageConsistent` remains threaded — establisher
    -- downstream in `PerOperation`; de-threaded at the D8 layer.
    (hNWC : waitRingsConsistent st)
    -- IPC de-threading D5: no thread carries a timeout budget (dischargeable global precondition;
    -- no transition ever writes `timeoutBudget := some`).
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` **established** from the pre-state — the head
  -- waiter woken `.ready` is a notification-queue member (`hNWC`), never a `.blockedOnReply`
  -- donation owner, so every owner witness survives.
  have hDOVest := notificationSignal_preserves_donationOwnerValid st st' notificationId badge
    hObjInv hNWC hInv.donationOwnerValid hStep
  exact ⟨notificationSignal_preserves_ipcInvariant st st' notificationId badge hInv.1 hObjInv hStep,
   notificationSignal_preserves_allPendingMessagesBounded st st' notificationId badge hInv.2.1 hObjInv hStep,
   notificationSignal_preserves_badgeWellFormed st st' notificationId badge hInv.2.2.1 hObjInv hStep,
   -- WS-RR RR3.5: `blockedThreadsPendingMessageConsistent` **established** from the pre-state.
   notificationSignal_preserves_blockedThreadsPendingMessageConsistent st st' notificationId badge
     hObjInv hInv.blockedThreadsPendingMessageConsistent hStep,
   -- IPC de-threading D5: `blockedThreadTimeoutConsistent` **established** from `allTimeoutBudgetsNone`.
   notificationSignal_preserves_blockedThreadTimeoutConsistent st st' notificationId badge hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   donationBudgetTransfer_of_sameSchedContextBindings
     (notificationSignal_sameSchedContextBindings st st' notificationId badge hObjInv hStep)
     hInv.donationBudgetTransfer,
   ⟨notificationSignal_preserves_replyCallerLinkageReciprocal st st' notificationId badge hObjInv
      hNWC hInv.replyCallerLinkage.1 hStep,
    notificationSignal_preserves_blockedOnReplyHasReplyObject st st' notificationId badge
      hObjInv hInv.replyCallerLinkage.2 hStep⟩,
   notificationSignal_preserves_pendingReceiveReplyWellFormed st st' notificationId badge hObjInv
     hInv.pendingReceiveReplyWellFormed hNWC hStep,
   donationOwnerUnique_of_sameSchedContextBindings
     (notificationSignal_sameSchedContextBindings st st' notificationId badge hObjInv hStep)
     hInv.donationOwnerUnique,
   notificationBindingReciprocal.of_kindPreservingWrite
     (notificationSignal_kindPreservingWrite st st' notificationId badge hObjInv hStep)
     hInv.notificationBindingReciprocal⟩

/-- IPC de-threading D2 (de-threaded): `notificationWait` preserves `ipcInvariantFull`,
*preserving* the `replyCallerLinkage` third clause (framed) rather than threading it.
All four core components derived internally. -/
theorem notificationWaitPark_preserves_ipcInvariantFull
    (st st' : SystemState)
    (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (result : Option SeLe4n.Badge)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt)
    -- IPC de-threading D1: `blockedThreadsPendingMessageConsistent` remains threaded — establisher
    -- downstream in `PerOperation`; de-threaded at the D8 layer.
    (hWaiterNotRecv : ∀ (tcb : TCB), st.getTcb? waiter = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the syscall caller is running, not awaiting a reply.
    (hWaiterNotReply : ∀ (tcb : TCB), st.objects[waiter.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    -- IPC de-threading D5: no thread carries a timeout budget (dischargeable global precondition).
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hStep : notificationWaitPark notificationId waiter st = .ok (result, st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` **established** from the pre-state — the only
  -- TCB rewritten is the `waiter` (to `.ready`/`.blockedOnNotification`), which is not a
  -- `.blockedOnReply` donation owner (`hWaiterNotReply`), so every owner witness survives.
  have hDOVest := notificationWaitPark_preserves_donationOwnerValid st st' notificationId waiter result
    hObjInv hWaiterNotReply hInv.donationOwnerValid hStep
  exact ⟨notificationWaitPark_preserves_ipcInvariant st st' notificationId waiter result hInv.1 hObjInv hStep,
   notificationWaitPark_preserves_allPendingMessagesBounded st st' notificationId waiter result hInv.2.1 hObjInv hStep,
   notificationWaitPark_preserves_badgeWellFormed st st' notificationId waiter result hInv.2.2.1 hObjInv hStep,
   -- WS-RR RR3.5: `blockedThreadsPendingMessageConsistent` **established** from the pre-state — the
   -- block path now clears `pendingMessage` atomically with the block, so the conjunct's
   -- `.blockedOnNotification` obligation is discharged by the store rather than assumed.
   notificationWaitPark_preserves_blockedThreadsPendingMessageConsistent st st' notificationId waiter
     result hObjInv hInv.blockedThreadsPendingMessageConsistent hStep,
   -- IPC de-threading D5: `blockedThreadTimeoutConsistent` **established** from the pre-state.
   notificationWaitPark_preserves_blockedThreadTimeoutConsistent st st' notificationId waiter result hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   donationBudgetTransfer_of_sameSchedContextBindings
     (notificationWaitPark_sameSchedContextBindings st st' notificationId waiter result hObjInv hStep)
     hInv.donationBudgetTransfer,
   ⟨notificationWaitPark_preserves_replyCallerLinkageReciprocal st st' notificationId waiter result
      hObjInv hInv.replyCallerLinkage.1 hWaiterNotReply hStep,
    notificationWaitPark_preserves_blockedOnReplyHasReplyObject st st' notificationId waiter
      result hObjInv hInv.replyCallerLinkage.2 hStep⟩,
   notificationWaitPark_preserves_pendingReceiveReplyWellFormed st st' notificationId waiter result hObjInv
     hInv.pendingReceiveReplyWellFormed hWaiterNotRecv hStep,
   donationOwnerUnique_of_sameSchedContextBindings
     (notificationWaitPark_sameSchedContextBindings st st' notificationId waiter result hObjInv hStep)
     hInv.donationOwnerUnique,
   notificationBindingReciprocal.of_kindPreservingWrite
     (notificationWaitPark_kindPreservingWrite st st' notificationId waiter result hObjInv hStep)
     hInv.notificationBindingReciprocal⟩

-- ============================================================================
-- WS-SM SM6.D reply-fold (PR #827 review #3): folded `endpointReply*` peels
-- that consume the late per-conjunct `consumeCallerReply` frames
-- (`queueNextBlockingConsistent` / `queueHeadBlockedConsistent` /
-- `blockedOnReplyHasTarget` / `pendingReceiveReplyWellFormed`). Relocated
-- below those frames (definition-before-use within the file) and directly
-- above the `ipcInvariantFull` bundles that consume them.
-- ============================================================================

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- D3: `endpointReply` frames `pendingReceiveReplyWellFormed`. It unblocks the
`.blockedOnReply` target to `.ready`; that target — being `.blockedOnReply` in
the pre-state — does not stash, so the wake frames C1. `ensureRunnable` is an
object-store no-op, and the folded consume frees a reply / clears a
`replyObject` (neither an `ipcState` nor a `pendingReceiveReply`). -/
theorem endpointReply_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hMsg : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hMsg] at hStep
      | ok st'' =>
        simp only [hMsg] at hStep
        have hNotRecv : ∀ (tcb' : TCB), st.getTcb? target = some tcb' →
            ∀ ep, tcb'.ipcState ≠ .blockedOnReceive ep := by
          intro tcb' hTcb' ep h
          have hLookEq : st.getTcb? target = some tcb :=
            (getTcb?_eq_some_iff st target tcb).mpr (lookupTcb_some_objects st target tcb hLookup)
          rw [hLookEq] at hTcb'
          obtain rfl := Option.some.inj hTcb'
          rw [hIpc] at h; cases h
        have hP := storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
          st st'' target .ready (some msg) hObjInv hInv hNotRecv hMsg
        have hMid : pendingReceiveReplyWellFormed (ensureRunnable st'' target) :=
          pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks
            (ensureRunnable_objectsAgreeOffRunLinks st'' target) hP
        have hObjInvMid : (ensureRunnable st'' target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st'' target .ready (some msg) hObjInv hMsg
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]
          exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact removeCallerReplyFrame_preserves_pendingReceiveReplyWellFormed _ _ target rid
              hObjInvMid hMid hRm

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `replyIdEstablishFresh` for
the receive-leg reply id. The consume writes the consumed reply's
`caller := none` — which *re-establishes* the free half outright when the two
ids coincide — and the answered caller's `replyObject := none` (a TCB store
that never touches a `pendingReceiveReply`), so both halves transport. -/
theorem consumeCallerReply_preserves_replyIdEstablishFresh
    (st st' : SystemState) (caller : SeLe4n.ThreadId)
    (ridC ridR : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st ridR)
    (hStep : consumeCallerReply caller ridC st = .ok ((), st')) :
    replyIdEstablishFresh st' ridR := by
  obtain ⟨⟨r, hr, hrc⟩, hUn⟩ := hFresh
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply ridC st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨⟨⟩, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 := consumeReply_preserves_objects_invExt st st1 ridC hObjInv hCons
    -- Reply leg: the consumed reply's slot is either `ridR` itself (rewritten
    -- with `caller := none`, still free) or a different slot (framed).
    have hFresh1 : replyIdEstablishFresh st1 ridR := by
      unfold consumeReply at hCons
      cases hGetR : st.getReply? ridC with
      | none => rw [hGetR] at hCons; cases hCons; exact ⟨⟨r, hr, hrc⟩, hUn⟩
      | some r0 =>
        rw [hGetR] at hCons
        constructor
        · by_cases hEq : ridR.toObjId = ridC.toObjId
          · refine ⟨r0.consumed, ?_, Reply.consumed_caller r0, hrc.2⟩
            rw [getReply?_eq_some_iff, hEq]
            exact storeObject_objects_eq st st1 ridC.toObjId _ hObjInv hCons
          · refine ⟨r, ?_, hrc⟩
            rw [getReply?_eq_some_iff] at hr ⊢
            rw [storeObject_objects_ne st st1 ridC.toObjId ridR.toObjId _ hEq hObjInv hCons]
            exact hr
        · intro tid t hT hS
          rw [getTcb?_eq_some_iff] at hT
          by_cases hEq : tid.toObjId = ridC.toObjId
          · rw [hEq, storeObject_objects_eq st st1 ridC.toObjId _ hObjInv hCons] at hT
            cases hT
          · rw [storeObject_objects_ne st st1 ridC.toObjId tid.toObjId _ hEq hObjInv hCons] at hT
            exact hUn tid t ((getTcb?_eq_some_iff st tid t).mpr hT) hS
    obtain ⟨⟨r1, hr1, hrc1⟩, hUn1⟩ := hFresh1
    -- Caller leg: `replyObject := none` is a TCB store — reply-slot invisible
    -- and `pendingReceiveReply`-preserving.
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      rw [← hStep]; exact ⟨⟨r1, hr1, hrc1⟩, hUn1⟩
    | some tcbC =>
      simp only [hT] at hStep
      constructor
      · have hNe : ridR.toObjId ≠ caller.toObjId := by
          intro hEq
          have hTObj := (getTcb?_eq_some_iff st1 caller tcbC).mp hT
          rw [getReply?_eq_some_iff, hEq, hTObj] at hr1
          cases hr1
        refine ⟨r1, ?_, hrc1⟩
        rw [getReply?_eq_some_iff] at hr1 ⊢
        rw [storeObject_objects_ne st1 st' caller.toObjId ridR.toObjId _ hNe hObjInv1 hStep]
        exact hr1
      · intro tid t hT' hS
        rw [getTcb?_eq_some_iff] at hT'
        by_cases hEq : tid.toObjId = caller.toObjId
        · rw [hEq, storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep] at hT'
          cases hT'
          exact hUn1 caller tcbC hT hS
        · rw [storeObject_objects_ne st1 st' caller.toObjId tid.toObjId _ hEq hObjInv1 hStep] at hT'
          exact hUn1 tid t ((getTcb?_eq_some_iff st1 tid t).mpr hT') hS

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the splice frames the freshness pair.  It writes no
TCB, so the stash clause is untouched; it rewrites only stack links, so the
Reply's `caller` — the one field the free clause reads — survives
(`replyStackRewrite.caller_eq`). -/
theorem cutReplyFrameOutOrSelf_preserves_replyIdEstablishFresh
    (st : SystemState) (ridC ridR : SeLe4n.ReplyId) (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st ridR) :
    replyIdEstablishFresh (cutReplyFrameOutOrSelf st ridC) ridR := by
  obtain ⟨⟨r, hr, hrc⟩, hUn⟩ := hFresh
  obtain ⟨r', hr', hRw⟩ := cutReplyFrameOutOrSelf_reply_rewrite st ridC hObjInv
    ridR.toObjId r ((getReply?_eq_some_iff st ridR r).mp hr)
  refine ⟨⟨r', (getReply?_eq_some_iff _ ridR r').mpr hr', ⟨hRw.caller_eq.trans hrc.1, hrc.2⟩⟩, ?_⟩
  intro tid tcb hT
  exact hUn tid tcb ((cutReplyFrameOutOrSelf_getTcb?_eq st ridC hObjInv tid).symm.trans hT)

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the removal frames it — the splice, then the consume. -/
theorem removeCallerReplyFrame_preserves_replyIdEstablishFresh
    (st st' : SystemState) (caller : SeLe4n.ThreadId)
    (ridC ridR : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hFresh : replyIdEstablishFresh st ridR)
    (hStep : removeCallerReplyFrame caller ridC st = .ok ((), st')) :
    replyIdEstablishFresh st' ridR := by
  rw [removeCallerReplyFrame_eq] at hStep
  exact consumeCallerReply_preserves_replyIdEstablishFresh _ st' caller ridC ridR
    (cutReplyFrameOutOrSelf_preserves_objects_invExt st ridC hObjInv)
    (cutReplyFrameOutOrSelf_preserves_replyIdEstablishFresh st ridC ridR hObjInv hFresh) hStep

open SeLe4n.Model.SystemState in
/-- D3 (Step 5): `endpointReplyRecv` **establishes** `pendingReceiveReplyWellFormed`.
The reply leg (`storeTcbIpcStateAndMessage replyTarget .ready (some msg)` + `ensureRunnable`
+ the folded consume) frames PRR and transports the establish-preconditions
(`replyIdEstablishFresh`, `hReceiverNotRecv`, `queueHeadBlockedConsistent`) to the
intermediate state, where the folded `endpointReceiveDual` establishes the clause. -/
theorem endpointReplyRecv_preserves_pendingReceiveReplyWellFormed
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : pendingReceiveReplyWellFormed st)
    (hReplyIdValid : ∀ rid, replyId = some rid → replyIdEstablishFresh st rid)
    (hReceiverNotRecv : ∀ (tcb : TCB), st.getTcb? receiver = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    (hRings : waitRingsConsistent st)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    pendingReceiveReplyWellFormed st' := by
  unfold endpointReplyRecv at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready => simp [hIpc] at hStep
    | blockedOnSend _ => simp [hIpc] at hStep
    | blockedOnReceive _ => simp [hIpc] at hStep
    | blockedOnNotification _ => simp [hIpc] at hStep
    | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      revert hStep
      cases hMsg : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp
      | ok stReplied =>
        simp only
        have hObjInvR := storeTcbIpcStateAndMessage_preserves_objects_invExt st stReplied replyTarget _ _ hObjInv hMsg
        -- the reply leg frames PRR (`replyTarget` was `.blockedOnReply`, not stashing).
        have hPR : pendingReceiveReplyWellFormed stReplied :=
          storeTcbIpcStateAndMessage_notReceiving_preserves_pendingReceiveReplyWellFormed
            st stReplied replyTarget .ready (some msg) hObjInv hInv
            (fun t hT ep hBlk => by
              have hTObj := (getTcb?_eq_some_iff st replyTarget t).mp hT
              rw [lookupTcb_some_objects st replyTarget tcb hLookup] at hTObj
              obtain rfl : t = tcb := by
                simpa only [Option.some.injEq, KernelObject.tcb.injEq] using hTObj.symm
              rw [hIpc] at hBlk; cases hBlk) hMsg
        have hObjInvE : (ensureRunnable stReplied replyTarget).objects.invExt := ensureRunnable_objects_invExt _ _ (by assumption)
        have hPE : pendingReceiveReplyWellFormed (ensureRunnable stReplied replyTarget) :=
          pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks stReplied replyTarget) hPR
        -- `replyTarget` was `.blockedOnReply` and is now `.ready`: on no ring either side.
        have hQHBCE : waitRingsConsistent (ensureRunnable stReplied replyTarget) :=
          waitRingsConsistent_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks _ _)
            (storeTcbIpcStateAndMessage_preserves_waitRingsConsistent st stReplied replyTarget _ _
              hRings hObjInv hMsg (fun t hT => by
                rw [lookupTcb_some_objects st replyTarget tcb hLookup] at hT
                cases hT; rw [hIpc]; rfl) rfl)
        -- transport `replyIdEstablishFresh` to the intermediate state.
        have hReplyIdValidE : ∀ rid, replyId = some rid →
            replyIdEstablishFresh (ensureRunnable stReplied replyTarget) rid := by
          intro rid hRid
          have hF0 := hReplyIdValid rid hRid
          have hFR := storeTcbIpcStateAndMessage_preserves_replyIdEstablishFresh st stReplied
            replyTarget _ _ rid hObjInv hF0 hMsg
          obtain ⟨⟨r, hr, hrc⟩, hUn⟩ := hFR
          refine ⟨⟨r, ?_, hrc⟩, ?_⟩
          · rw [getReply?_eq_some_iff] at hr ⊢; exact (ensureRunnable_objectsAgreeOffRunLinks _ _).get_reply_iff.mpr hr
          · intro tid t hT hS
            rw [getTcb?_eq_some_iff] at hT; run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at t hT
            exact hUn tid t ((getTcb?_eq_some_iff stReplied tid t).mpr hT) hS
        -- transport `hReceiverNotRecv` to the intermediate state.
        have hReceiverNotRecvE : ∀ (t : TCB),
            (ensureRunnable stReplied replyTarget).getTcb? receiver = some t →
            ∀ ep, t.ipcState ≠ .blockedOnReceive ep := by
          intro t hT ep hBlk
          rw [getTcb?_eq_some_iff] at hT
          run_links_back (ensureRunnable_objectsAgreeOffRunLinks _ _) at t hT
          by_cases hRR : receiver = replyTarget
          · -- receiver = replyTarget: the reply store left it `.ready`.
            have hIpcAt := storeTcbIpcStateAndMessage_ipcState_eq st stReplied replyTarget _ _ hObjInv hMsg t (hRR ▸ hT)
            rw [hIpcAt] at hBlk; cases hBlk
          · have hNeObj : receiver.toObjId ≠ replyTarget.toObjId :=
              fun h => hRR (ThreadId.toObjId_injective receiver replyTarget h)
            have hTSt : st.objects[receiver.toObjId]? = some (.tcb t) := by
              rwa [storeTcbIpcStateAndMessage_preserves_objects_ne st stReplied replyTarget _ _ receiver.toObjId hNeObj hObjInv hMsg] at hT
            exact hReceiverNotRecv t ((getTcb?_eq_some_iff st receiver t).mpr hTSt) ep hBlk
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only
          cases hRecv : endpointReceiveDual endpointId receiver replyId
                ((ensureRunnable stReplied replyTarget)) with
          | error e => simp
          | ok pair =>
            intro hStep
            simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, rfl⟩ := hStep
            exact endpointReceiveDual_preserves_pendingReceiveReplyWellFormed
              ((ensureRunnable stReplied replyTarget)) pair.2 endpointId receiver pair.1 replyId
              (hObjInvE) (hPE) (hReplyIdValidE) (hReceiverNotRecvE) (hQHBCE.queueHeadBlockedConsistent) hRecv
        | some rid =>
          cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable stReplied replyTarget) with
          | error e => simp [hCons]
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons]
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInvE hCons
            have hP3 := removeCallerReplyFrame_preserves_pendingReceiveReplyWellFormed _ _ replyTarget rid hObjInvE hPE hCons
            have hReplyIdValid3 : ∀ rid', replyId = some rid' → replyIdEstablishFresh st3 rid' :=
              fun rid' hRid => removeCallerReplyFrame_preserves_replyIdEstablishFresh _ _ replyTarget rid rid'
                hObjInvE (hReplyIdValidE rid' hRid) hCons
            have hQHBC3 := removeCallerReplyFrame_preserves_waitRingsConsistent _ _ replyTarget rid hQHBCE hObjInvE hCons
            have hReceiverNotRecv3 : ∀ (t : TCB), st3.getTcb? receiver = some t →
                ∀ ep, t.ipcState ≠ .blockedOnReceive ep := by
              intro t hT ep hBlk
              rw [getTcb?_eq_some_iff] at hT
              obtain ⟨ty, hSt, hIS, _⟩ :=
                removeCallerReplyFrame_tcb_forward _ _ replyTarget rid hObjInvE hCons receiver.toObjId t hT
              exact hReceiverNotRecvE ty ((getTcb?_eq_some_iff _ receiver ty).mpr hSt) ep (hIS ▸ hBlk)
            cases hRecv : endpointReceiveDual endpointId receiver replyId
                (st3) with
            | error e => simp
            | ok pair =>
              intro hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, rfl⟩ := hStep
              exact endpointReceiveDual_preserves_pendingReceiveReplyWellFormed
                (st3) pair.2 endpointId receiver pair.1 replyId
                (hObjInv3) (hP3) (hReplyIdValid3) (hReceiverNotRecv3) (hQHBC3.queueHeadBlockedConsistent) hRecv

open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8 / **WS-RM (`v0.35.6`)**: the reply delivery's **object-level**
frame — every slot other than the answered caller's and its Reply's reads back to
the pre-state, *up to the stack links the removal's splice rewrites at the frames
either side of the cut*.  Lets the `.replyRecv` fold transport its receive leg's pre-state side
conditions (`queueHeadBlockedConsistent`, the receiver's readiness) across the
reply leg instead of restating them at an internal state no caller can see.

The disjunct is not slack: since `v0.35.6` the reply leg is seL4-MCS's
`reply_remove`, so it cuts the answered frame out from between its neighbours before
consuming the caller link, and that frame is a third key — one no reply-path
hypothesis names, which is why the honest statement tolerates a rewrite there
rather than excluding it.  Both projections a linkage conjunct reads survive it:
a Reply's `caller` (`replyStackRewrite.caller_eq`) and every TCB
(`replyDelivery_tcb_frame`). -/
theorem replyDelivery_objects_frame
    (st stMid st' : SystemState) (target : SeLe4n.ThreadId) (tcb : TCB)
    (hMidNe : ∀ x, x ≠ target.toObjId → stMid.objects[x]? = st.objects[x]?)
    (hObjInvMid : stMid.objects.invExt)
    (hCons : (match tcb.replyObject with
        | some rid => removeCallerReplyFrame target rid stMid
        | none => .ok ((), stMid)) = .ok ((), st')) :
    ∀ x, x ≠ target.toObjId →
      (∀ rid, tcb.replyObject = some rid → x ≠ rid.toObjId) →
      st'.objects[x]? = st.objects[x]? ∨
        ∃ r r', st.objects[x]? = some (.reply r) ∧ st'.objects[x]? = some (.reply r') ∧
          replyStackRewrite r' r := by
  intro x hxT hxR
  cases hRO : tcb.replyObject with
  | none =>
    simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hCons
    exact Or.inl (by rw [← hCons]; exact hMidNe x hxT)
  | some rid =>
    simp only [hRO] at hCons
    rcases removeCallerReplyFrame_objects_rewrite stMid st' target rid hObjInvMid hCons x
        (hxR rid hRO) hxT with h | ⟨r, r', hr, hr', hRw⟩
    · exact Or.inl (h.trans (hMidNe x hxT))
    · exact Or.inr ⟨r, r', (hMidNe x hxT) ▸ hr, hr', hRw⟩

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: the frame above holds a *Reply*, so at a TCB key the
reply delivery's frame is an equality — the projection every structural conjunct
that reads a thread consumes. -/
theorem replyDelivery_tcb_frame
    (st stMid st' : SystemState) (target : SeLe4n.ThreadId) (tcb : TCB)
    (hMidNe : ∀ x, x ≠ target.toObjId → stMid.objects[x]? = st.objects[x]?)
    (hObjInvMid : stMid.objects.invExt)
    (hCons : (match tcb.replyObject with
        | some rid => removeCallerReplyFrame target rid stMid
        | none => .ok ((), stMid)) = .ok ((), st')) :
    ∀ (x : SeLe4n.ObjId) (t : TCB), x ≠ target.toObjId →
      (∀ rid, tcb.replyObject = some rid → x ≠ rid.toObjId) →
      (st'.objects[x]? = some (.tcb t) ↔ st.objects[x]? = some (.tcb t)) := by
  intro x t hxT hxR
  rcases replyDelivery_objects_frame st stMid st' target tcb hMidNe hObjInvMid hCons x hxT hxR
    with h | ⟨r, r', hr, hr', _⟩
  · rw [h]
  · refine ⟨fun hT => ?_, fun hT => ?_⟩
    · rw [hr'] at hT; cases hT
    · rw [hr] at hT; cases hT

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: the reply delivery preserves `st.objects.invExt`. -/
theorem replyDelivery_preserves_objects_invExt
    (stMid st' : SystemState) (target : SeLe4n.ThreadId) (tcb : TCB)
    (hObjInvMid : stMid.objects.invExt)
    (hCons : (match tcb.replyObject with
        | some rid => removeCallerReplyFrame target rid stMid
        | none => .ok ((), stMid)) = .ok ((), st')) :
    st'.objects.invExt := by
  cases hRO : tcb.replyObject with
  | none =>
    simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hCons
    rw [← hCons]; exact hObjInvMid
  | some rid =>
    simp only [hRO] at hCons
    exact removeCallerReplyFrame_preserves_objects_invExt stMid st' target rid hObjInvMid hCons

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.8: **the reply delivery's linkage payoff, stated once.**

`endpointReply` and `endpointReplyRecv`'s reply leg do the same two things to the
linkage: wake the answered caller `.ready` (which alone would strand a Reply
naming a no-longer-`.blockedOnReply` thread) and then *consume* that caller's
edge — the fold makes the pair atomic, which is exactly why reciprocity survives.
Everything specific to either transition is abstracted into the mid-state
hypotheses, so there is one proof of the argument rather than one per caller.

`hMidTarget` / `hWokenReplyObject` / `hMidNe` say what the wake did to the object
map: the target slot holds the woken TCB with its `replyObject` unchanged, and
every other slot is untouched. -/
theorem replyDelivery_preserves_replyCallerLinkageReciprocal
    (st stA stMid st' : SystemState) (target : SeLe4n.ThreadId) (tcb tcbWoken : TCB)
    (hRecip : replyCallerLinkageReciprocal st)
    (hTargetObj : st.objects[target.toObjId]? = some (.tcb tcb))
    (hMidTarget : stA.objects[target.toObjId]? = some (.tcb tcbWoken))
    (hWokenReplyObject : tcbWoken.replyObject = tcb.replyObject)
    (hMidNe : ∀ x, x ≠ target.toObjId → stA.objects[x]? = st.objects[x]?)
    (hAgree : stMid.objectsAgreeOffRunLinks stA)
    (hObjInvMid : stMid.objects.invExt)
    (hCons : (match tcb.replyObject with
        | some rid => removeCallerReplyFrame target rid stMid
        | none => .ok ((), stMid)) = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
    cases hRO : tcb.replyObject with
    | none =>
      -- unlinked caller: by the pre-state backward clause no Reply names
      -- `target`, so the `.ready` wake preserves both clauses directly.
      simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hCons
      rw [← hCons]
      constructor
      · intro tid tcbX ridv hTid hRepX
        run_links_back hAgree at tcbX hTid
        by_cases hT : tid.toObjId = target.toObjId
        · rw [hT, hMidTarget] at hTid
          cases hTid
          -- the woken caller's `replyObject` is unchanged, hence `none`.
          have hRepX' : tcb.replyObject = some ridv := hWokenReplyObject ▸ hRepX
          rw [hRO] at hRepX'
          cases hRepX'
        · rw [hMidNe tid.toObjId hT] at hTid
          obtain ⟨r, hR, hRC⟩ := hRecip.1 tid tcbX ridv hTid hRepX
          have hRvNeT : ridv.toObjId ≠ target.toObjId := by
            intro hEq; rw [hEq, hTargetObj] at hR; cases hR
          refine ⟨r, ?_, hRC⟩
          rw [hAgree.get_reply_iff, hMidNe ridv.toObjId hRvNeT]; exact hR
      · intro ridv r tid hR hC
        rw [hAgree.get_reply_iff] at hR
        have hRvNeT : ridv.toObjId ≠ target.toObjId := by
          intro hEq; rw [hEq, hMidTarget] at hR; cases hR
        rw [hMidNe ridv.toObjId hRvNeT] at hR
        obtain ⟨tcbT, hT, hTR, hBlkEx⟩ := hRecip.2 ridv r tid hR hC
        have hTidNe : tid.toObjId ≠ target.toObjId := by
          intro hEq
          rw [hEq, hTargetObj] at hT
          injection hT with h1
          injection h1 with h2
          rw [← h2, hRO] at hTR
          cases hTR
        have hTA : stA.objects[tid.toObjId]? = some (.tcb tcbT) := by
          rw [hMidNe tid.toObjId hTidNe]; exact hT
        run_links_fwd hAgree at tcbT hTA
        exact ⟨_, hTA, hTR, hBlkEx⟩
    | some rid =>
      simp only [hRO] at hCons
      -- the mutual pre-link: the target's forward edge names `rid` back.
      obtain ⟨r0, hR0Obj, hR0C⟩ := hRecip.1 target tcb rid hTargetObj hRO
      have hRidNeT : rid.toObjId ≠ target.toObjId := by
        intro hEq; rw [hEq, hTargetObj] at hR0Obj; cases hR0Obj
      have hR0Mid : stMid.getReply? rid = some r0 := by
        rw [getReply?_eq_some_iff, hAgree.get_reply_iff, hMidNe rid.toObjId hRidNeT]; exact hR0Obj
      obtain ⟨rPost, hRPost, hRPostC⟩ :=
        removeCallerReplyFrame_getReply?_free _ target rid r0 hObjInvMid hR0Mid st' hCons
      have hRPostObj : st'.objects[rid.toObjId]? = some (.reply rPost) :=
        (getReply?_eq_some_iff st' rid _).mp hRPost
      have hCallerPost : ∃ t', st'.objects[target.toObjId]? = some (.tcb t') := by
        obtain ⟨tw, hTw, _⟩ := hAgree.get_tcb hMidTarget
        obtain ⟨tx, hTx, _⟩ := removeCallerReplyFrame_tcb_backward _ st' target rid
          hObjInvMid hCons target.toObjId _ hTw
        exact ⟨tx, hTx⟩
      -- WS-RM (`v0.35.6`): the removal cuts the frame out before it
      -- consumes, so outside `rid` and `target` a slot reads back to the
      -- pre-state *or* holds a Reply whose stack links moved.  Reciprocity
      -- reads a Reply's `caller` and a TCB, both of which survive a rewrite.
      have hFrame : ∀ x, x ≠ rid.toObjId → x ≠ target.toObjId →
          st'.objects[x]? = stMid.objects[x]? ∨
            ∃ r r', st.objects[x]? = some (.reply r) ∧
              st'.objects[x]? = some (.reply r') ∧ replyStackRewrite r' r := by
        intro x hxR hxC
        rcases removeCallerReplyFrame_objects_rewrite _ st' target rid hObjInvMid hCons x hxR hxC
          with h | ⟨r, r', hr, hr', hRw⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, r', by rw [← hMidNe x hxC, ← hAgree.get_reply_iff]; exact hr, hr', hRw⟩
      have hFrameTcb : ∀ (x : SeLe4n.ObjId) (t : TCB), x ≠ rid.toObjId → x ≠ target.toObjId →
          (st'.objects[x]? = some (.tcb t) ↔ stMid.objects[x]? = some (.tcb t)) := by
        intro x t hxR hxC
        rcases hFrame x hxR hxC with h | ⟨r, r', hr, hr', _⟩
        · rw [h]
        · have hrM : stMid.objects[x]? = some (.reply r) :=
            hAgree.get_reply_iff.mpr (by rw [hMidNe x hxC]; exact hr)
          refine ⟨fun hT => ?_, fun hT => ?_⟩
          · rw [hr'] at hT; cases hT
          · rw [hrM] at hT; cases hT
      constructor
      · intro tid tcbX ridv hTid hRepX
        by_cases hT : tid.toObjId = target.toObjId
        · exfalso
          rw [hT] at hTid
          have hNone := removeCallerReplyFrame_replyObject_none _ target rid hObjInvMid st'
            tcbX hCons ((getTcb?_eq_some_iff st' target tcbX).mpr hTid)
          rw [hNone] at hRepX; cases hRepX
        · have hTNeR : tid.toObjId ≠ rid.toObjId := by
            intro hEq; rw [hEq, hRPostObj] at hTid; cases hTid
          rw [hFrameTcb tid.toObjId tcbX hTNeR hT] at hTid
          run_links_back hAgree at tcbX hTid
          rw [hMidNe tid.toObjId hT] at hTid
          obtain ⟨r, hR, hRC⟩ := hRecip.1 tid tcbX ridv hTid hRepX
          have hRvNeRid : ridv.toObjId ≠ rid.toObjId := by
            intro hEq
            rw [hEq, hR0Obj] at hR
            injection hR with h1
            injection h1 with h2
            rw [← h2, hR0C] at hRC
            injection hRC with h3
            exact hT (congrArg SeLe4n.ThreadId.toObjId h3.symm)
          have hRvNeT : ridv.toObjId ≠ target.toObjId := by
            intro hEq; rw [hEq, hTargetObj] at hR; cases hR
          rcases hFrame ridv.toObjId hRvNeRid hRvNeT with hEq | ⟨r₀, r₀', hr₀, hr₀', hRw⟩
          · exact ⟨r, by rw [hEq, hAgree.get_reply_iff, hMidNe ridv.toObjId hRvNeT]; exact hR, hRC⟩
          · have hr₀r : r₀ = r := KernelObject.reply.inj (Option.some.inj (hr₀.symm.trans hR))
            subst hr₀r
            exact ⟨r₀', hr₀', hRw.caller_eq.trans hRC⟩
      · intro ridv r tid hR hC
        by_cases hRR : ridv.toObjId = rid.toObjId
        · exfalso
          rw [hRR, hRPostObj] at hR
          injection hR with h1
          injection h1 with h2
          rw [← h2, hRPostC] at hC
          cases hC
        · have hRvNeT : ridv.toObjId ≠ target.toObjId := by
            intro hEq
            obtain ⟨t', hT'⟩ := hCallerPost
            rw [hEq, hT'] at hR; cases hR
          obtain ⟨r₀, hR, hC⟩ : ∃ r₀, st.objects[ridv.toObjId]? = some (.reply r₀) ∧
              r₀.caller = some tid := by
            rcases hFrame ridv.toObjId hRR hRvNeT with hEq | ⟨r₀, r₀', hr₀, hr₀', hRw⟩
            · exact ⟨r, by
                rw [← hMidNe ridv.toObjId hRvNeT, ← hAgree.get_reply_iff, ← hEq]; exact hR, hC⟩
            · have : r₀' = r := KernelObject.reply.inj (Option.some.inj (hr₀'.symm.trans hR))
              subst this
              exact ⟨r₀, hr₀, hRw.caller_eq.symm.trans hC⟩
          obtain ⟨tcbT, hT, hTR, hBlkEx⟩ := hRecip.2 ridv r₀ tid hR hC
          have hTidNeTarget : tid.toObjId ≠ target.toObjId := by
            intro hEq
            rw [hEq, hTargetObj] at hT
            injection hT with h1
            injection h1 with h2
            rw [← h2, hRO] at hTR
            injection hTR with h3
            exact hRR (congrArg SeLe4n.ReplyId.toObjId h3.symm)
          have hTidNeRid : tid.toObjId ≠ rid.toObjId := by
            intro hEq; rw [hEq, hR0Obj] at hT; cases hT
          have hTA : stA.objects[tid.toObjId]? = some (.tcb tcbT) := by
            rw [hMidNe tid.toObjId hTidNeTarget]; exact hT
          run_links_fwd hAgree at tcbT hTA
          exact ⟨_, (hFrameTcb tid.toObjId _ hTidNeRid hTidNeTarget).mpr hTA, hTR, hBlkEx⟩

open SeLe4n.Model.SystemState in
/-- PR #827 review #3 (the fold's payoff): the folded `endpointReply` **preserves**
`replyCallerLinkageReciprocal` with **no post-state hypothesis** — the delivery
wakes the answered caller `.ready` and the folded consume tears down exactly its
(unique, by pre-state reciprocity) caller↔Reply edge, so reciprocity carries from
the pre-state. An unlinked caller (`replyObject = none`) has, by the pre-state
backward clause, no Reply naming it, so the wake alone preserves both clauses. -/
theorem endpointReply_preserves_replyCallerLinkageReciprocal
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hRecip : replyCallerLinkageReciprocal st)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hTargetObj : st.objects[target.toObjId]? = some (.tcb tcb) :=
          lookupTcb_some_objects st target tcb hLookup
        -- the delivery's object-level effect: the target slot now holds the
        -- woken TCB (same `replyObject`), every other slot is unchanged, and
        -- `ensureRunnable` is objects-invariant.
        have hMidTarget : st1.objects[target.toObjId]?
            = some (.tcb (TCB.setIpcState { tcb with pendingMessage := some msg } .ready)) := by
          unfold storeTcbIpcStateAndMessage modifyTcb at hStore
          simp only [hLookup] at hStore
          cases hSt : storeObject target.toObjId
              (.tcb (TCB.setIpcState { tcb with pendingMessage := some msg } .ready)) st with
          | error e => simp [hSt] at hStore
          | ok pair =>
            simp only [hSt] at hStore
            have := Except.ok.inj hStore; subst this
            exact storeObject_objects_eq' st target.toObjId _ pair hObjInv hSt
        have hMidNe : ∀ x, x ≠ target.toObjId →
            st1.objects[x]? = st.objects[x]? := by
          intro x hx
          exact storeTcbIpcStateAndMessage_preserves_objects_ne st st1 target .ready
            (some msg) x hx hObjInv hStore
        have hObjInvMid : (ensureRunnable st1 target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 target .ready
            (some msg) hObjInv hStore
        have hDel := hStep
        exact replyDelivery_preserves_replyCallerLinkageReciprocal st st1
            (ensureRunnable st1 target) st' target tcb
            (TCB.setIpcState { tcb with pendingMessage := some msg } .ready)
            hRecip hTargetObj hMidTarget rfl hMidNe
            (ensureRunnable_objectsAgreeOffRunLinks st1 target) hObjInvMid hDel

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.4: on a successful `endpointReplyRecv` the two thread arguments are
distinct — **derived from the transition, not assumed**. The `.ok` outcome forces
`replyTarget` to have been `.blockedOnReply` in the pre-state (every other
`ipcState` arm answers `.replyCapInvalid`), while `hReceiverReady` puts `receiver`
at `.ready`, and the two states are different constructors.

Used by the bundle to discharge the `receiver ≠ replyTarget` side condition of
`endpointReplyRecv_preserves_blockedThreadsPendingMessageConsistent` without
adding a precondition nothing establishes. -/
theorem endpointReplyRecv_ok_receiver_ne_replyTarget
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    receiver.toObjId ≠ replyTarget.toObjId := by
  intro hEq
  unfold endpointReplyRecv at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    -- The `.ok` outcome is only reachable through the `.blockedOnReply` arm.
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      -- ... and `receiver` is `.ready`, so it is a different thread.
      have hObjR : st.objects[receiver.toObjId]? = some (.tcb tcb) := by
        rw [hEq]; exact lookupTcb_some_objects st replyTarget tcb hLookup
      have := hReceiverReady tcb hObjR
      rw [this] at hIpc
      exact ThreadIpcState.noConfusion hIpc

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.9: **`endpointReplyRecv` is `endpointReply` then `endpointReceiveDual`.**

Stated because it is true and load-bearing, not merely convenient: the fold's
reply leg is byte-for-byte the reply transition (same bounds checks, same
authorisation check, same wake, same atomic consume), so every property already
proved of `endpointReply` and of `endpointReceiveDual` composes onto the fold
instead of being re-proved against its inlined copy. -/
theorem endpointReplyRecv_eq_reply_then_receive
    (endpointId : SeLe4n.ObjId) (receiver replyTarget : SeLe4n.ThreadId)
    (msg : IpcMessage) (replyId : Option SeLe4n.ReplyId) (st : SystemState) :
    endpointReplyRecv endpointId receiver replyTarget msg replyId st =
      (match endpointReply receiver replyTarget msg st with
       | .error e => .error e
       | .ok ((), st3) =>
           match endpointReceiveDual endpointId receiver replyId st3 with
           | .error e => .error e
           | .ok (_, st4) => .ok ((), st4)) := by
  unfold endpointReplyRecv endpointReply
  split
  · rfl
  · cases lookupTcb st replyTarget with
    | none => rfl
    | some tcb =>
      simp only
      cases tcb.ipcState with
      | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
        | blockedOnCall _ => rfl
      | blockedOnReply epId =>
        simp only
        cases storeTcbIpcStateAndMessage_fromTcb st replyTarget tcb .ready (some msg) with
        | error e => rfl
        | ok st' =>
          simp only
          cases tcb.replyObject with
          | none => rfl
          | some rid =>
            simp only
            cases removeCallerReplyFrame replyTarget rid (ensureRunnable st' replyTarget) with
            | error e => rfl
            | ok p => obtain ⟨⟨⟩, p⟩ := p; rfl

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.9: `endpointReply` preserves the object-store invariant. -/
theorem endpointReply_preserves_objects_invExt
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    st'.objects.invExt := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hObjInvMid : (ensureRunnable st1 target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 target .ready
            (some msg) hObjInv hStore
        have hDel := hStep
        exact replyDelivery_preserves_objects_invExt (ensureRunnable st1 target) st' target
            tcb hObjInvMid hDel

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.9: away from the answered caller, `endpointReply` leaves every
thread's `ipcState` alone. The reply writes the target TCB and its Reply; a slot
that still holds a TCB afterwards is neither, so it reads back to the pre-state. -/
theorem endpointReply_ipcState_backward_off_target
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st'))
    (x : SeLe4n.ThreadId) (hxNe : x.toObjId ≠ target.toObjId) (tcbX : TCB)
    (hTcbX : st'.objects[x.toObjId]? = some (.tcb tcbX)) :
    ∃ tPre, st.objects[x.toObjId]? = some (.tcb tPre) ∧ tcbX.ipcState = tPre.ipcState := by
  unfold endpointReply at hStep
  simp only [show ¬(maxMessageRegisters < msg.registers.size) from by
    intro h; simp [h] at hStep, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st target with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _
      | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply epId =>
      simp only [hIpc] at hStep
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hMidNe : ∀ y, y ≠ target.toObjId →
            st1.objects[y]? = st.objects[y]? := by
          intro y hy
          exact storeTcbIpcStateAndMessage_preserves_objects_ne st st1 target .ready
            (some msg) y hy hObjInv hStore
        have hObjInvMid : (ensureRunnable st1 target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 target .ready
            (some msg) hObjInv hStore
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep] at hTcbX
          run_links_back (ensureRunnable_objectsAgreeOffRunLinks st1 target) at tcbX hTcbX
          exact ⟨tcbX, by rw [← hMidNe x.toObjId hxNe]; exact hTcbX, rfl⟩
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          obtain ⟨ty, hTy, hIS, _⟩ := removeCallerReplyFrame_tcb_forward
            (ensureRunnable st1 target) st' target rid hObjInvMid hRm x.toObjId tcbX hTcbX
          run_links_back (ensureRunnable_objectsAgreeOffRunLinks st1 target) at ty hTy
          exact ⟨ty, by rw [← hMidNe x.toObjId hxNe]; exact hTy, hIS⟩

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.9: `endpointReplyRecv` **establishes** `replyCallerLinkageReciprocal`
from the pre-state, by composition rather than by re-proof.

`endpointReplyRecv_eq_reply_then_receive` reduces the fold to `endpointReply`
followed by `endpointReceiveDual`, and each leg already has its establisher. The
receive leg's two pre-state side conditions transport across the reply leg:
the wait rings by `endpointReply_preserves_waitRingsConsistent`,
and the receiver's readiness because the receiver is a different thread from the
answered caller (`endpointReplyRecv_ok_receiver_ne_replyTarget`, itself derived from
the transition) and the reply touches no other thread's `ipcState`. -/
theorem endpointReplyRecv_preserves_replyCallerLinkageReciprocal
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hInv : replyCallerLinkageReciprocal st)
    (hRings : waitRingsConsistent st)
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    replyCallerLinkageReciprocal st' := by
  have hNeq : receiver.toObjId ≠ replyTarget.toObjId :=
    endpointReplyRecv_ok_receiver_ne_replyTarget st st' endpointId receiver replyTarget msg
      replyId hReceiverReady hStep
  rw [endpointReplyRecv_eq_reply_then_receive] at hStep
  cases hReply : endpointReply receiver replyTarget msg st with
  | error e => simp [hReply] at hStep
  | ok pR =>
    obtain ⟨⟨⟩, st3⟩ := pR
    simp only [hReply] at hStep
    have hObjInv3 := endpointReply_preserves_objects_invExt st st3 receiver replyTarget msg
      hObjInv hReply
    have hRecip3 := endpointReply_preserves_replyCallerLinkageReciprocal st st3 receiver
      replyTarget msg hObjInv hInv hReply
    have hQHBC3 := (endpointReply_preserves_waitRingsConsistent st st3 receiver replyTarget
      msg hRings hObjInv hReply).queueHeadBlockedConsistent
    have hReady3 : ∀ (tcbR : TCB),
        st3.objects[receiver.toObjId]? = some (.tcb tcbR) → tcbR.ipcState = .ready := by
      intro tcbR hTcbR
      obtain ⟨tPre, hPre, hIS⟩ := endpointReply_ipcState_backward_off_target st st3 receiver
        replyTarget msg hObjInv hReply receiver hNeq tcbR hTcbR
      rw [hIS]; exact hReceiverReady tPre hPre
    cases hRecv : endpointReceiveDual endpointId receiver replyId st3 with
    | error e => simp [hRecv] at hStep
    | ok pRecv =>
      obtain ⟨sid, st4⟩ := pRecv
      simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, rfl⟩ := hStep
      exact endpointReceiveDual_preserves_replyCallerLinkageReciprocal st3 st4 endpointId receiver
        sid replyId hObjInv3 hRecip3 hQHBC3 hReady3 hRecv

/-- IPC de-threading D2 (de-threaded): `endpointReply` preserves `ipcInvariantFull`,
*preserving* the `replyCallerLinkage` third clause (framed — the reply only unblocks the
target) rather than threading it. All four core components derived internally.
PR #827 review #3 (reply-fold payoff): `replyCallerLinkageReciprocal` is likewise
**established internally** (`hRCLRecip'` de-threaded) — the folded single-use consume
tears down exactly the answered caller↔Reply edge, so a direct reply preserves
reciprocity with no post-state hypothesis. -/
theorem endpointReply_preserves_ipcInvariantFullExceptDonationOwner
    (st st' : SystemState)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    ipcInvariantFullExceptDonationOwner st' target :=
  ⟨endpointReply_preserves_ipcInvariant st st' replier target msg hInv.1 hObjInv hStep,
   endpointReply_preserves_allPendingMessagesBounded st st' replier target msg hInv.2.1 hObjInv hStep,
   endpointReply_preserves_badgeWellFormed st st' replier target msg hInv.2.2.1 hObjInv hStep,
   -- WS-RR RR3.4: `blockedThreadsPendingMessageConsistent` **established** from the pre-state.
   endpointReply_preserves_blockedThreadsPendingMessageConsistent st st' replier target msg
     hObjInv hInv.blockedThreadsPendingMessageConsistent hStep,
   -- IPC de-threading D5: `blockedThreadTimeoutConsistent` **established** from `allTimeoutBudgetsNone`.
   endpointReply_preserves_blockedThreadTimeoutConsistent st st' replier target msg hObjInv hAllBudgetsNone hStep,
   -- WS-RR RR3.12: `donationOwnerValid`, relaxed at the answered caller, is
   -- **established** from the pre-state (was the threaded post-state `hDOV'`), and
   -- `donationChainAcyclic` is derived from it — the relaxation drops only the owner's
   -- `.blockedOnReply` clause, and acyclicity reads its `.unbound` one.
   donationOwnerValidExcept_implies_donationChainAcyclic st' target
     (endpointReply_establishes_donationOwnerValidExcept st st' replier target msg hObjInv
       hInv.donationOwnerValid hStep),
   endpointReply_establishes_donationOwnerValidExcept st st' replier target msg hObjInv
     hInv.donationOwnerValid hStep,
   donationBudgetTransfer_of_sameSchedContextBindings
     (endpointReply_sameSchedContextBindings st st' replier target msg hObjInv hStep)
     hInv.donationBudgetTransfer,
   -- PR #827 review #3 (reply-fold payoff): reciprocity **established** from the pre-state —
   -- the folded consume tears down exactly the answered caller↔Reply edge.
   ⟨endpointReply_preserves_replyCallerLinkageReciprocal st st' replier target msg hObjInv
      hInv.replyCallerLinkage.1 hStep,
    endpointReply_preserves_blockedOnReplyHasReplyObject st st' replier target msg
      hObjInv hInv.replyCallerLinkage.2 hStep⟩,
   endpointReply_preserves_pendingReceiveReplyWellFormed st st' replier target msg hObjInv hInv.pendingReceiveReplyWellFormed hStep,
   donationOwnerUnique_of_sameSchedContextBindings
     (endpointReply_sameSchedContextBindings st st' replier target msg hObjInv hStep)
     hInv.donationOwnerUnique,
   notificationBindingReciprocal.of_kindPreservingWrite
     (endpointReply_kindPreservingWrite st st' replier target msg hObjInv hStep)
     hInv.notificationBindingReciprocal⟩

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.12: `endpointReply` **establishes** the full `donationOwnerValid` on a
reply that answers a caller which donated nothing. `hNoDonationOwnedBy` is a
condition on the *pre*-state, so it is dischargeable before the step, unlike the
post-state `hDOV'` it replaces; the reply preserves every `schedContextBinding`, so
it carries forward and closes the relaxation. -/
theorem endpointReply_establishes_donationOwnerValid_of_no_donation_owned_by
    (st st' : SystemState) (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hObjInv : st.objects.invExt)
    (hInv : donationOwnerValid st)
    (hNoDonationOwnedBy : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
      (scId : SeLe4n.SchedContextId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding ≠ .donated scId target)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    donationOwnerValid st' :=
  donationOwnerValid_of_except_of_no_donation_owned_by
    (endpointReply_establishes_donationOwnerValidExcept st st' replier target msg hObjInv
      hInv hStep)
    (fun tid tcb scId hTcb hBind => by
      obtain ⟨tcbPre, hPre, hEq⟩ :=
        endpointReply_sameSchedContextBindings st st' replier target msg hObjInv hStep tid tcb hTcb
      exact hNoDonationOwnedBy tid tcbPre scId hPre (hEq.trans hBind))

open SeLe4n.Model.SystemState in
/-- IPC de-threading D2 / WS-RR RR3.12 (de-threaded): `endpointReply` preserves
`ipcInvariantFull` on a reply whose answered caller donated nothing.

The threaded post-state `hDOV'` this replaces was worse than an assumption: on the
*donating* path — the ordinary seL4-MCS one — `donationOwnerValid` of this
transition's own post-state is **false** (the reply wakes the caller `.ready` while
the server still holds `.donated _ caller`), so the bundle asserted nothing exactly
there. `hNoDonationOwnedBy` is a pre-state condition, hence dischargeable, and
carves out precisely the path on which the full bundle is true of a bare reply.

The donating path is covered by
`endpointReply_preserves_ipcInvariantFullExceptDonationOwner` above, whose
conclusion the donation return upgrades
(`returnDonatedSchedContext_establishes_donationOwnerValid_of_except`) — which is
what the composite reply transitions use. -/
theorem endpointReply_preserves_ipcInvariantFull
    (st st' : SystemState)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hNoDonationOwnedBy : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
      (scId : SeLe4n.SchedContextId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding ≠ .donated scId target)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    ipcInvariantFull st' :=
  ipcInvariantFull_of_exceptDonationOwner
    (endpointReply_preserves_ipcInvariantFullExceptDonationOwner st st' replier target msg
      hInv hObjInv hAllBudgetsNone hStep)
    (endpointReply_establishes_donationOwnerValid_of_no_donation_owned_by st st' replier
      target msg hObjInv hInv.donationOwnerValid hNoDonationOwnedBy hStep)

open SeLe4n.Model.SystemState in
/-- WS-RR RR3.12: `endpointReplyRecv` **establishes** `donationOwnerValid` on a
composite whose answered caller donated nothing.

The reply leg establishes it from `hNoDonationOwnedBy`
(`endpointReply_establishes_donationOwnerValid_of_no_donation_owned_by`); the
receive leg then preserves it outright — the thread it wakes is the send-queue
head, which is `.blockedOnSend`/`.blockedOnCall` and so never a donation owner. -/
theorem endpointReplyRecv_establishes_donationOwnerValid_of_no_donation_owned_by
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hInv : ipcInvariantFull st)
    -- **WS-OD OD4.4**: stated on the state the receive leg's pre-receive cleanup
    -- actually runs on — the reply leg's own post-state, since by then the reply
    -- leg has unblocked the target and consumed its reply link, so a pre-state
    -- reading is a reading of a different store.  Keyed on `endpointReply`'s
    -- result rather than quantified over every `SystemState`, which would be
    -- vacuous: the predicate is false of some states.
    (hStackValid3 : ∀ s : SystemState,
      endpointReply receiver replyTarget msg st = .ok ((), s) →
      cleanupDonationStackValid s receiver)
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hNoDonationOwnedBy : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
      (scId : SeLe4n.SchedContextId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding ≠ .donated scId replyTarget)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    donationOwnerValid st' := by
  have hNeq : receiver.toObjId ≠ replyTarget.toObjId :=
    endpointReplyRecv_ok_receiver_ne_replyTarget st st' endpointId receiver replyTarget msg
      replyId hReceiverReady hStep
  rw [endpointReplyRecv_eq_reply_then_receive] at hStep
  cases hReply : endpointReply receiver replyTarget msg st with
  | error e => simp [hReply] at hStep
  | ok pR =>
    obtain ⟨⟨⟩, st3⟩ := pR
    simp only [hReply] at hStep
    have hObjInv3 := endpointReply_preserves_objects_invExt st st3 receiver replyTarget msg
      hObjInv hReply
    have hDOV3 := endpointReply_establishes_donationOwnerValid_of_no_donation_owned_by st st3
      receiver replyTarget msg hObjInv hInv.donationOwnerValid hNoDonationOwnedBy hReply
    have hUniq3 := donationOwnerUnique_of_sameSchedContextBindings
      (endpointReply_sameSchedContextBindings st st3 receiver replyTarget msg hObjInv hReply)
      hInv.donationOwnerUnique
    have hQHBC3 := (endpointReply_preserves_waitRingsConsistent st st3 receiver replyTarget
      msg hRings hObjInv hReply).queueHeadBlockedConsistent
    have hReady3 : ∀ (tcbR : TCB),
        st3.objects[receiver.toObjId]? = some (.tcb tcbR) → tcbR.ipcState = .ready := by
      intro tcbR hTcbR
      obtain ⟨tPre, hPre, hIS⟩ := endpointReply_ipcState_backward_off_target st st3 receiver
        replyTarget msg hObjInv hReply receiver hNeq tcbR hTcbR
      rw [hIS]; exact hReceiverReady tPre hPre
    cases hRecv : endpointReceiveDual endpointId receiver replyId st3 with
    | error e => simp [hRecv] at hStep
    | ok pRecv =>
      obtain ⟨sid, st4⟩ := pRecv
      simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, rfl⟩ := hStep
      exact endpointReceiveDual_preserves_donationOwnerValid st3 st4 endpointId receiver sid
        replyId hDOV3 hUniq3 (hStackValid3 st3 hReply) hQHBC3 hReady3 hObjInv3 hRecv

open SeLe4n.Model.SystemState in
/-- D6: `endpointReplyRecv` preserves `donationOwnerUnique` (reply leg unblocks `.ready`
[`sameSchedContextBindings`]; receive leg is `endpointReceiveDual`).

**WS-OD OD4.4**: the receive leg's pre-receive cleanup pops the receiver's
donation, and at reply-stack depth >= 2 hands the context to the outer caller
its stack names -- so the obligation is stated at the state that cleanup
actually runs on, which is the **reply leg's own post-state**.  Quantifying over
every `SystemState` would be *vacuous* rather than general: the predicate is
false of some states, so `forall s, ...` is a hypothesis no caller can discharge
and a theorem taking it asserts nothing.

Relocated here from the `donationOwnerUnique` block above so that the proof can
factor through `endpointReplyRecv_eq_reply_then_receive` rather than re-walking
the fold's inlined reply leg -- that factoring is what lets the hypothesis name
a state at all, and it is the one
`endpointReplyRecv_establishes_donationOwnerValid_of_no_donation_owned_by` uses
one theorem up. -/
theorem endpointReplyRecv_preserves_donationOwnerUnique
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : donationOwnerUnique st)
    (hStackValidE : ∀ s : SystemState,
      endpointReply receiver replyTarget msg st = .ok ((), s) →
      cleanupDonationStackValid s receiver)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    donationOwnerUnique st' := by
  rw [endpointReplyRecv_eq_reply_then_receive] at hStep
  cases hReply : endpointReply receiver replyTarget msg st with
  | error e => simp [hReply] at hStep
  | ok pR =>
    obtain ⟨⟨⟩, st3⟩ := pR
    simp only [hReply] at hStep
    have hObjInv3 := endpointReply_preserves_objects_invExt st st3 receiver replyTarget msg
      hObjInv hReply
    have hD3 := donationOwnerUnique_of_sameSchedContextBindings
      (endpointReply_sameSchedContextBindings st st3 receiver replyTarget msg hObjInv hReply) hInv
    cases hRecv : endpointReceiveDual endpointId receiver replyId st3 with
    | error e => simp [hRecv] at hStep
    | ok pRecv =>
      obtain ⟨sid, st4⟩ := pRecv
      simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨_, rfl⟩ := hStep
      exact endpointReceiveDual_preserves_donationOwnerUnique st3 st4 endpointId receiver sid
        replyId hD3 hObjInv3 (hStackValidE st3 hReply) hRecv

/-- IPC de-threading D2 (de-threaded): `endpointReplyRecv` preserves `ipcInvariantFull`,
*preserving* the `replyCallerLinkage` third clause (the unblock frames it, the receive leg
establishes it) rather than threading it. `allPendingMessagesBounded` / `badgeWellFormed`
derived internally. -/
theorem endpointReplyRecv_preserves_ipcInvariantFull
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    -- **WS-OD OD4.4**: the receive leg's pre-receive cleanup pops the receiver's
    -- donation, and at reply-stack depth ≥ 2 hands the context to the outer
    -- caller its stack names.  Stated at the reply leg's own post-state — the
    -- store the cleanup runs on — rather than quantified over every
    -- `SystemState`, which would be vacuous rather than general.
    (hStackValid : ∀ s : SystemState,
      endpointReply receiver replyTarget msg st = .ok ((), s) →
      cleanupDonationStackValid s receiver)
    -- IPC de-threading D1: `blockedThreadsPendingMessageConsistent` remains threaded — establisher
    -- downstream in `PerOperation`; de-threaded at the D8 layer.
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    -- WS-RR RR3.12: replaces the threaded post-state `hDOV'`, which no state on the
    -- donating path satisfies (the reply leg wakes the answered caller `.ready` while
    -- the server still holds its donation). A pre-state condition, hence
    -- dischargeable; the donating path is covered by the composite reply transitions,
    -- whose donation return upgrades the relaxed form back to the full one.
    (hNoDonationOwnedBy : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
      (scId : SeLe4n.SchedContextId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding ≠ .donated scId replyTarget)
    (hReplyIdValid : ∀ rid, replyId = some rid → replyIdEstablishFresh st rid)
    (hReceiverNotRecv : ∀ (tcb : TCB), st.getTcb? receiver = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the running receiver (the replyRecv server) is `.ready`.
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    ipcInvariantFull st' :=
  ⟨endpointReplyRecv_preserves_ipcInvariant st st' endpointId receiver replyTarget msg hInv.1 hObjInv replyId hStep,
   endpointReplyRecv_preserves_allPendingMessagesBounded st st' endpointId receiver replyTarget msg replyId hInv.2.1 hObjInv hStep,
   endpointReplyRecv_preserves_badgeWellFormed st st' endpointId receiver replyTarget msg replyId hInv.2.2.1 hObjInv hStep,
   -- WS-RR RR3.4: `blockedThreadsPendingMessageConsistent` **established** from the pre-state.
   -- The establisher's two side conditions are *derived*, not assumed: the `.ok` outcome forces
   -- `replyTarget` to have been `.blockedOnReply`, while `hReceiverReady` puts `receiver` at
   -- `.ready`, so the two threads are distinct and the receiver is in neither blocked-collect
   -- state.
   endpointReplyRecv_preserves_blockedThreadsPendingMessageConsistent st st' endpointId receiver
     replyTarget msg replyId hObjInv hInv.blockedThreadsPendingMessageConsistent
     hStep,
   endpointReplyRecv_preserves_blockedThreadTimeoutConsistent st st' endpointId receiver replyTarget msg replyId hObjInv hAllBudgetsNone hStep,
   -- WS-RR RR3.12: `donationOwnerValid` **established** from the pre-state (reply leg
   -- under `hNoDonationOwnedBy`, then the receive leg's own preservation).
   donationOwnerValid_implies_donationChainAcyclic st'
     (endpointReplyRecv_establishes_donationOwnerValid_of_no_donation_owned_by st st' endpointId
       receiver replyTarget msg replyId hObjInv hRings hInv hStackValid hReceiverReady hNoDonationOwnedBy
       hStep),
   endpointReplyRecv_establishes_donationOwnerValid_of_no_donation_owned_by st st' endpointId
     receiver replyTarget msg replyId hObjInv hRings hInv hStackValid hReceiverReady hNoDonationOwnedBy
     hStep,
   endpointReplyRecv_preserves_donationBudgetTransfer st st' endpointId receiver replyTarget msg replyId hObjInv hInv.donationBudgetTransfer hStep,
   ⟨endpointReplyRecv_preserves_replyCallerLinkageReciprocal st st' endpointId receiver
      replyTarget msg replyId hObjInv hInv.replyCallerLinkage.1 hRings
      hReceiverReady hStep,
    endpointReplyRecv_preserves_blockedOnReplyHasReplyObject st st' endpointId receiver
      replyTarget msg replyId hObjInv hInv.replyCallerLinkage.2 hStep⟩,
   -- IPC de-threading D3: **establish** PRR from the pre-state (was threaded `hPRR'`).
   endpointReplyRecv_preserves_pendingReceiveReplyWellFormed st st' endpointId receiver replyTarget
     msg replyId hObjInv hInv.pendingReceiveReplyWellFormed hReplyIdValid hReceiverNotRecv
     hRings hStep,
   endpointReplyRecv_preserves_donationOwnerUnique st st' endpointId receiver replyTarget msg replyId
     hObjInv hInv.donationOwnerUnique hStackValid hStep,
   notificationBindingReciprocal.of_kindPreservingWrite
     (endpointReplyRecv_kindPreservingWrite st st' endpointId receiver replyTarget msg replyId
       hObjInv hStep) hInv.notificationBindingReciprocal⟩

-- ============================================================================
-- IPC de-threading D8: `*WithCaps` wiring establishers for the cap-transfer-touched
-- conjuncts (`allPendingMessagesBounded` / `endpointQueueNoDup` /
-- `ipcStateQueueMembershipConsistent`). Each composes the base transition's
-- pre-state establish (`st → stMid`) with the cap-transfer frame (`stMid → st'`),
-- so the `*WithCaps` `ipcInvariantFull` bundles no longer thread these post-state
-- hypotheses.
-- ============================================================================

/-- IPC de-threading D8: `endpointSendDualWithCaps` establishes `allPendingMessagesBounded`
(base send establish + the `ipcUnwrapCaps` frame). -/
theorem endpointSendDualWithCaps_preserves_allPendingMessagesBounded
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : allPendingMessagesBounded st) (hObjInv : st.objects.invExt)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    allPendingMessagesBounded st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := endpointSendDual_preserves_allPendingMessagesBounded st stMid endpointId sender payload
      hInv hObjInv hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := allPendingMessagesBounded_of_objectsAgreeOffRunLinks hAR hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_allPendingMessagesBounded _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- WS-RR RR3.8: `endpointSendDualWithCaps` **establishes**
`replyCallerLinkageReciprocal` (base send establish + the `ipcUnwrapCaps` frame —
the cap transfer writes CNode slots and the CDT, never a `replyObject`, an
`ipcState` or a Reply). -/
theorem endpointSendDualWithCaps_preserves_replyCallerLinkageReciprocal
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : replyCallerLinkageReciprocal st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    replyCallerLinkageReciprocal st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := endpointSendDual_preserves_replyCallerLinkageReciprocal st stMid endpointId sender
      payload hObjInv hInv hQHBC
      hSenderNotReply hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := replyCallerLinkageReciprocal_of_frame (replyLinkageFrame.of_objectsAgreeOffRunLinks hAR) hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_replyCallerLinkageReciprocal _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- WS-RR RR3.8: `endpointCallWithCaps` **establishes** `replyCallerLinkageReciprocal`. -/
theorem endpointCallWithCaps_preserves_replyCallerLinkageReciprocal
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : replyCallerLinkageReciprocal st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    replyCallerLinkageReciprocal st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := endpointCall_preserves_replyCallerLinkageReciprocal st stMid endpointId caller
      payload hObjInv hInv hQHBC
      hCallerNotReply hCall
    have hObjInvMid := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := replyCallerLinkageReciprocal_of_frame (replyLinkageFrame.of_objectsAgreeOffRunLinks hAR) hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_replyCallerLinkageReciprocal _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- WS-RR RR3.8: `endpointReceiveDualWithCaps` **establishes**
`replyCallerLinkageReciprocal`. -/
theorem endpointReceiveDualWithCaps_preserves_replyCallerLinkageReciprocal
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : replyCallerLinkageReciprocal st)
    (hQHBC : queueHeadBlockedConsistent st)
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    replyCallerLinkageReciprocal st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hMid := endpointReceiveDual_preserves_replyCallerLinkageReciprocal st stMid endpointId
      receiver sid replyId hObjInv hInv hQHBC hReceiverReady hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      have hMidR := replyCallerLinkageReciprocal_of_frame (replyLinkageFrame.of_objectsAgreeOffRunLinks hAR) hMid
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hMidR
      · exact ipcUnwrapCaps_preserves_replyCallerLinkageReciprocal _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- WS-RR RR3.3: `endpointSendDualWithCaps` **establishes**
`blockedThreadsPendingMessageConsistent` (base send establish + the
`ipcUnwrapCaps` frame — the cap transfer writes only CNode slots and the CDT,
never a TCB's `ipcState` or `pendingMessage`). -/
theorem endpointSendDualWithCaps_preserves_blockedThreadsPendingMessageConsistent
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    blockedThreadsPendingMessageConsistent st' := by
  have hStepW := hStep
  simp only [endpointSendDualWithCaps] at hStep
  cases hSend : endpointSendDual endpointId sender payload st with
  | error e => simp [hSend] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := endpointSendDual_preserves_blockedThreadsPendingMessageConsistent st stMid endpointId sender
      payload hObjInv hInv hSend
    have hObjInvMid := endpointSendDual_preserves_objects_invExt st stMid endpointId sender payload hObjInv hSend
    obtain ⟨recvRoot, hT⟩ := endpointSendDualWithCaps_transfer_of hSend hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := blockedThreadsPendingMessageConsistent_of_objectsAgreeOffRunLinks hAR hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_blockedThreadsPendingMessageConsistent _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- WS-RR RR3.3: `endpointCallWithCaps` **establishes**
`blockedThreadsPendingMessageConsistent`. -/
theorem endpointCallWithCaps_preserves_blockedThreadsPendingMessageConsistent
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    blockedThreadsPendingMessageConsistent st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := endpointCall_preserves_blockedThreadsPendingMessageConsistent st stMid endpointId caller
      payload hObjInv hInv hCall
    have hObjInvMid := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := blockedThreadsPendingMessageConsistent_of_objectsAgreeOffRunLinks hAR hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_blockedThreadsPendingMessageConsistent _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- WS-RR RR3.3: `endpointReceiveDualWithCaps` **establishes**
`blockedThreadsPendingMessageConsistent`. -/
theorem endpointReceiveDualWithCaps_preserves_blockedThreadsPendingMessageConsistent
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt) (hInv : blockedThreadsPendingMessageConsistent st)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    blockedThreadsPendingMessageConsistent st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hMid := endpointReceiveDual_preserves_blockedThreadsPendingMessageConsistent st stMid
      endpointId receiver sid replyId hObjInv hInv hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      have hMidR := blockedThreadsPendingMessageConsistent_of_objectsAgreeOffRunLinks hAR hMid
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hMidR
      · exact ipcUnwrapCaps_preserves_blockedThreadsPendingMessageConsistent _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- IPC de-threading D8: `endpointReceiveDualWithCaps` establishes `allPendingMessagesBounded`
(base receive establish + the `ipcUnwrapCaps` frame). -/
theorem endpointReceiveDualWithCaps_preserves_allPendingMessagesBounded
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hInv : allPendingMessagesBounded st) (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    allPendingMessagesBounded st' := by
  simp only [endpointReceiveDualWithCaps] at hStep
  cases hRecv : endpointReceiveDual endpointId receiver replyId st with
  | error e => simp [hRecv] at hStep
  | ok pair =>
    rcases pair with ⟨sid, stMid⟩
    have hMid := endpointReceiveDual_preserves_allPendingMessagesBounded endpointId receiver sid
      replyId st stMid hInv hObjInv hRecv
    have hObjInvMid := endpointReceiveDual_preserves_objects_invExt st stMid endpointId receiver sid replyId hObjInv hRecv
    simp [hRecv] at hStep
    -- PR #873 round 8: a receive that dequeued nothing returns the bare
    -- transition's post-state, so the clause is the one it already gives.
    cases hRv : receiveRendezvousSender? st endpointId with
    | none => simp [hRv] at hStep; obtain ⟨⟨_, _⟩, rfl⟩ := hStep; exact hMid
    | some _ =>
    simp [hRv] at hStep
    -- WS-ZA ZA4.7: the dequeued sender's capabilities are resolved (CDT nodes
    -- only) and installed (`receiveTransferCaps_frame`).
    cases hT : receiveTransferCaps (receiveCapRequest st endpointId) endpointId (receiverCapTarget? st receiver) stMid with
    | error e => simp [hT] at hStep
    | ok pT =>
      obtain ⟨sT, stT⟩ := pT
      simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨⟨_, _⟩, rfl⟩ := hStep
      obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
      have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
      have hMidR := allPendingMessagesBounded_of_objectsAgreeOffRunLinks hAR hMid
      rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
      · exact hMidR
      · exact ipcUnwrapCaps_preserves_allPendingMessagesBounded _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- IPC de-threading D8: `endpointCallWithCaps` establishes `allPendingMessagesBounded`
(base call establish + the `ipcUnwrapCaps` frame). -/
theorem endpointCallWithCaps_preserves_allPendingMessagesBounded
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : allPendingMessagesBounded st) (hObjInv : st.objects.invExt)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    allPendingMessagesBounded st' := by
  have hStepW := hStep
  simp only [endpointCallWithCaps] at hStep
  cases hCall : endpointCall endpointId caller payload st with
  | error e => simp [hCall] at hStep
  | ok pair =>
    rcases pair with ⟨_, stMid⟩
    have hMid := endpointCall_preserves_allPendingMessagesBounded st stMid endpointId caller payload
      hInv hObjInv hCall
    have hObjInvMid := endpointCall_preserves_objects_invExt st stMid endpointId caller payload hObjInv hCall
    obtain ⟨recvRoot, hT⟩ := endpointCallWithCaps_transfer_of hCall hStepW
    obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame hT
    have hAR : stR.objectsAgreeOffRunLinks stMid := fun _ => by rw [hO]
    have hMidR := allPendingMessagesBounded_of_objectsAgreeOffRunLinks hAR hMid
    rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
    · exact hMidR
    · exact ipcUnwrapCaps_preserves_allPendingMessagesBounded _ _ _ _ stR _ _ (hO ▸ hObjInvMid) hMidR hU

/-- IPC de-threading D2 (de-threaded): `endpointSendDualWithCaps` preserves
`ipcInvariantFull`, *preserving* the `replyCallerLinkage` third clause rather than
threading it. -/
theorem endpointSendDualWithCaps_preserves_ipcInvariantFull
    (endpointId : SeLe4n.ObjId) (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hSenderNotRecv : ∀ (tcb : TCB), st.getTcb? sender = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the syscall caller is running, not awaiting a reply.
    (hSenderNotReply : ∀ (tcb : TCB), st.objects[sender.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointSendDualWithCaps endpointId sender payload
             st = .ok (summary, st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` established from the pre-state (base frame +
  -- the cap-transfer frame — `ipcUnwrapCaps` writes only CNode caps).
  have hDOVest := endpointSendDualWithCaps_preserves_donationOwnerValid endpointId sender payload
    st st' summary hObjInv
    hRings.queueHeadBlockedConsistent hSenderNotReply hInv.donationOwnerValid hStep
  exact ⟨endpointSendDualWithCaps_preserves_ipcInvariant endpointId sender payload
     st st' summary hInv.1 hObjInv hStep,
   -- IPC de-threading D8: allPendingMessagesBounded **established** (base + cap-transfer frame).
   endpointSendDualWithCaps_preserves_allPendingMessagesBounded endpointId sender payload
     st st' summary hInv.2.1 hObjInv hStep,
   -- WS-RR RR3.11: `badgeWellFormed` **established** (base send frame + the transfer's own
   -- frame; the caps it installs are resolved from the sender's CSpace).
   endpointSendDualWithCaps_preserves_badgeWellFormed endpointId sender payload
     st st' summary hInv.badgeWellFormed hObjInv hStep,
   -- WS-RR RR3.3: `blockedThreadsPendingMessageConsistent` **established** (base + cap-transfer frame).
   endpointSendDualWithCaps_preserves_blockedThreadsPendingMessageConsistent endpointId sender payload
     st st' summary hObjInv
     hInv.blockedThreadsPendingMessageConsistent hStep,
   endpointSendDualWithCaps_preserves_blockedThreadTimeoutConsistent endpointId sender payload st st' summary hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   donationBudgetTransfer_of_sameSchedContextBindings
     (endpointSendDualWithCaps_sameSchedContextBindings endpointId sender payload st st' summary hObjInv hStep)
     hInv.donationBudgetTransfer,
   ⟨endpointSendDualWithCaps_preserves_replyCallerLinkageReciprocal endpointId sender payload
      st st' summary hObjInv
      hInv.replyCallerLinkage.1 hRings.queueHeadBlockedConsistent hSenderNotReply hStep,
    endpointSendDualWithCaps_preserves_blockedOnReplyHasReplyObject endpointId sender payload
      st st' summary hInv.replyCallerLinkage.2 hObjInv hStep⟩,
   -- IPC de-threading D3: **preserve** PRR from the pre-state (was threaded `hPRR'`).
   endpointSendDualWithCaps_preserves_pendingReceiveReplyWellFormed endpointId sender payload
     st st' summary hObjInv hInv.pendingReceiveReplyWellFormed
     hSenderNotRecv hStep,
   donationOwnerUnique_of_sameSchedContextBindings
     (endpointSendDualWithCaps_sameSchedContextBindings endpointId sender payload
       st st' summary hObjInv hStep)
     hInv.donationOwnerUnique,
   endpointSendDualWithCaps_preserves_notificationBindingReciprocal endpointId sender payload
     st st' summary hInv.notificationBindingReciprocal hObjInv hStep⟩

/-- IPC de-threading D2 (de-threaded): `endpointReceiveDualWithCaps` preserves
`ipcInvariantFull`, **establishing** the `replyCallerLinkage` third clause (via the base
receive establish + the cap-transfer frame) rather than threading it. -/
theorem endpointReceiveDualWithCaps_preserves_ipcInvariantFull
    (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState) (senderId : SeLe4n.ThreadId) (summary : CapTransferSummary)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    -- **WS-OD OD4.4**: the receive-block arm runs the pre-receive cleanup, whose
    -- pop hands the receiver's donated context to the outer caller its reply
    -- stack names once that stack is deeper than one frame.  This says that
    -- thread is a proper waiting donor nobody else owns — the one clause of the
    -- pop's outer-caller obligation no O(1) guard can decide.  Vacuous on every
    -- state whose context heads no stack, which is every state before OD4.1's
    -- push and every depth-1 state after it.
    (hStackValid : cleanupDonationStackValid st receiver)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hReplyIdValid : ∀ rid, replyId = some rid → replyIdEstablishFresh st rid)
    (hReceiverNotRecv : ∀ (tcb : TCB), st.getTcb? receiver = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the running receiver is `.ready` (establishes `donationOwnerValid`).
    (hReceiverReady : ∀ (tcb : TCB), st.objects[receiver.toObjId]? = some (.tcb tcb) →
        tcb.ipcState = .ready)
    (hStep : endpointReceiveDualWithCaps endpointId receiver replyId st = .ok ((senderId, summary), st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` **established** from the pre-state (base receive
  -- establish + the cap-transfer frame — `ipcUnwrapCaps` writes only CNode caps).
  have hDOVest := endpointReceiveDualWithCaps_preserves_donationOwnerValid endpointId receiver replyId st st' senderId summary hInv.donationOwnerValid
    hInv.donationOwnerUnique hRings.queueHeadBlockedConsistent hReceiverReady hObjInv hStackValid
    hStep
  exact ⟨endpointReceiveDualWithCaps_preserves_ipcInvariant endpointId receiver replyId st st' senderId summary hInv.1 hObjInv hStep,
   -- IPC de-threading D8: allPendingMessagesBounded **established** (base + cap-transfer frame).
   endpointReceiveDualWithCaps_preserves_allPendingMessagesBounded endpointId receiver replyId st st' senderId summary hInv.2.1 hObjInv hStep,
   -- WS-RR RR3.11: `badgeWellFormed` **established** (base receive frame + the transfer's own
   -- frame, discharged by the sender CSpace's at-rest badge invariant).
   endpointReceiveDualWithCaps_preserves_badgeWellFormed endpointId receiver replyId st st' senderId summary hInv.badgeWellFormed hObjInv
     hStep,
   -- WS-RR RR3.3: `blockedThreadsPendingMessageConsistent` **established** (base + cap-transfer frame).
   endpointReceiveDualWithCaps_preserves_blockedThreadsPendingMessageConsistent endpointId receiver
     replyId st st' senderId summary hObjInv
     hInv.blockedThreadsPendingMessageConsistent hStep,
   endpointReceiveDualWithCaps_preserves_blockedThreadTimeoutConsistent endpointId receiver replyId st st' senderId summary hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   endpointReceiveDualWithCaps_preserves_donationBudgetTransfer endpointId receiver replyId st st' senderId summary hInv.donationBudgetTransfer hObjInv hStep,
   ⟨endpointReceiveDualWithCaps_preserves_replyCallerLinkageReciprocal endpointId receiver
      replyId st st' senderId summary hObjInv
      hInv.replyCallerLinkage.1 hRings.queueHeadBlockedConsistent hReceiverReady hStep,
    endpointReceiveDualWithCaps_establishes_blockedOnReplyHasReplyObject endpointId receiver
      replyId st st' senderId summary hInv.replyCallerLinkage.2 hObjInv hStep⟩,
   -- IPC de-threading D3: **establish** PRR from the pre-state (was threaded `hPRR'`).
   endpointReceiveDualWithCaps_preserves_pendingReceiveReplyWellFormed endpointId receiver replyId st st' senderId summary hObjInv
     hInv.pendingReceiveReplyWellFormed hReplyIdValid hReceiverNotRecv
     hRings.queueHeadBlockedConsistent hStep,
   endpointReceiveDualWithCaps_preserves_donationOwnerUnique endpointId receiver replyId st st' senderId summary hInv.donationOwnerUnique hObjInv
     hStackValid hStep,
   endpointReceiveDualWithCaps_preserves_notificationBindingReciprocal endpointId receiver replyId st st' senderId summary hInv.notificationBindingReciprocal
     hObjInv hStep⟩

/-- IPC de-threading D2 (de-threaded): `endpointCallWithCaps` preserves `ipcInvariantFull`,
**establishing** the `replyCallerLinkage` third clause (via the base call establish + the
cap-transfer frame) rather than threading it. -/
theorem endpointCallWithCaps_preserves_ipcInvariantFull
    (endpointId : SeLe4n.ObjId) (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hAllBudgetsNone : allTimeoutBudgetsNone st)
    (hCallerNotRecv : ∀ (tcb : TCB), st.getTcb? caller = some tcb →
        ∀ ep, tcb.ipcState ≠ .blockedOnReceive ep)
    -- IPC de-threading D6: the syscall caller is running, not awaiting a reply.
    (hCallerNotReply : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep)
    (hStep : endpointCallWithCaps endpointId caller payload
             st = .ok (summary, st')) :
    ipcInvariantFull st' := by
  -- IPC de-threading D6: `donationOwnerValid` established from the pre-state (base frame +
  -- the cap-transfer frame).
  have hDOVest := endpointCallWithCaps_preserves_donationOwnerValid endpointId caller payload
    st st' summary hObjInv
    hRings.queueHeadBlockedConsistent hCallerNotReply hInv.donationOwnerValid hStep
  exact ⟨endpointCallWithCaps_preserves_ipcInvariant endpointId caller payload
     st st' summary hInv.1 hObjInv hStep,
   -- IPC de-threading D8: allPendingMessagesBounded **established** (base + cap-transfer frame).
   endpointCallWithCaps_preserves_allPendingMessagesBounded endpointId caller payload
     st st' summary hInv.2.1 hObjInv hStep,
   -- WS-RR RR3.11: `badgeWellFormed` **established** (base call frame + the transfer's own
   -- frame; the caps it installs are resolved from the sender's CSpace).
   endpointCallWithCaps_preserves_badgeWellFormed endpointId caller payload
     st st' summary hInv.badgeWellFormed hObjInv hStep,
   -- WS-RR RR3.3: `blockedThreadsPendingMessageConsistent` **established** (base + cap-transfer frame).
   endpointCallWithCaps_preserves_blockedThreadsPendingMessageConsistent endpointId caller payload
     st st' summary hObjInv
     hInv.blockedThreadsPendingMessageConsistent hStep,
   endpointCallWithCaps_preserves_blockedThreadTimeoutConsistent endpointId caller payload st st' summary hObjInv hAllBudgetsNone hStep,
   donationOwnerValid_implies_donationChainAcyclic st' hDOVest, hDOVest,
   donationBudgetTransfer_of_sameSchedContextBindings
     (endpointCallWithCaps_sameSchedContextBindings endpointId caller payload st st' summary hObjInv hStep)
     hInv.donationBudgetTransfer,
   ⟨endpointCallWithCaps_preserves_replyCallerLinkageReciprocal endpointId caller payload
      st st' summary hObjInv
      hInv.replyCallerLinkage.1 hRings.queueHeadBlockedConsistent hCallerNotReply hStep,
    endpointCallWithCaps_establishes_blockedOnReplyHasReplyObject endpointId caller payload
      st st' summary hInv.replyCallerLinkage.2 hObjInv hStep⟩,
   -- IPC de-threading D3: **establish** PRR from the pre-state (was threaded `hPRR'`).
   endpointCallWithCaps_preserves_pendingReceiveReplyWellFormed endpointId caller payload
     st st' summary hObjInv hInv.pendingReceiveReplyWellFormed
     hCallerNotRecv hStep,
   donationOwnerUnique_of_sameSchedContextBindings
     (endpointCallWithCaps_sameSchedContextBindings endpointId caller payload
       st st' summary hObjInv hStep)
     hInv.donationOwnerUnique,
   endpointCallWithCaps_preserves_notificationBindingReciprocal endpointId caller payload
     st st' summary hInv.notificationBindingReciprocal hObjInv hStep⟩

end SeLe4n.Kernel
