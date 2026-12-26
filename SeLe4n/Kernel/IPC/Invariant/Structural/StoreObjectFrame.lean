-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.CallReplyRecv
import SeLe4n.Kernel.IPC.Invariant.NotificationPreservation
import SeLe4n.Kernel.IPC.Invariant.WaitingThreadHelpers
import SeLe4n.Kernel.IPC.Invariant.ReadViewAgreement

/-! # IPC Structural Preservation — Part 2 (StoreObjectFrame)

Extracted from `SeLe4n.Kernel.IPC.Invariant.Structural` as part of
AN3-C (IPC-M02 / Theme 4.7) to keep each module under the
2000-LOC maintenance ceiling.  Declarations are unchanged in order,
content, and proof; only the file boundary has moved.  The parent
`Structural.lean` re-exports every child so all existing
`import SeLe4n.Kernel.IPC.Invariant.Structural` consumers continue
to typecheck without modification.

Contains the per-operation preservation of `dualQueueSystemInvariant`
for the compound IPC entry points (`endpointSendDual`,
`endpointReceiveDual`, `endpointCall`, the `endpointQueueEnqueue` /
`endpointQueuePopHead` pair), plus the `contextMatchesCurrent`
preservation cluster and the `allPendingMessagesBounded` frame lemma
family (U4-K / WS-H12e).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A notification pop or unlink rewrites only a TCB's ring links, which no
pending message reads. -/
theorem allPendingMessagesBounded_of_ntfnLinksRewritten {st st' : SystemState}
    (h : ntfnLinksRewritten st st') (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' := by
  intro tid tcb msg hT hM
  ntfn_links_back h at tcb hT
  exact hInv tid tcb msg hT hM
open SeLe4n.Kernel.Concurrency (bootCoreId)

/-- A store over an object of one with the same slots keeps every key's slots. -/
theorem slotCap_back_of_storeObject {st st' : SystemState} {k : SeLe4n.ObjId}
    {obj old : KernelObject} (hObjInv : st.objects.invExt) (hPre : st.objects[k]? = some old)
    (hStore : storeObject k obj st = .ok ((), st')) (hEq : obj.slotCap = old.slotCap) :
    ∀ (oid : SeLe4n.ObjId) (o' : KernelObject), st'.objects[oid]? = some o' →
      ∃ o, st.objects[oid]? = some o ∧ o'.slotCap = o.slotCap := by
  intro oid o' h
  by_cases hk : oid = k
  · subst hk
    rw [storeObject_objects_eq st st' oid obj hObjInv hStore] at h
    cases h; exact ⟨old, hPre, hEq⟩
  · rw [storeObject_objects_ne st st' k oid obj hk hObjInv hStore] at h
    exact ⟨o', h, rfl⟩

-- ============================================================================
-- WS-SM SM6.D (#7.1 reply-objects fold): frame lemmas for the atomic reply-link
-- (`SystemState.linkCallerReply`) and the server-first stash store that the
-- folded `endpointReceiveDual` now performs.  `linkCallerReply` writes a
-- `.reply` (via `linkReply`) then a caller `.tcb` (only `replyObject`); the
-- stash writes a receiver `.tcb` (only `pendingReceiveReply`).  None of these
-- fields is read by `dualQueueSystemInvariant`, `badgeWellFormed`, or
-- `allPendingMessagesBounded`, so each store frames (preserves) those conjuncts.
-- The `.reply`-store frame lemma `storeObject_reply_preserves_dualQueueSystemInvariant`
-- (and the badge / pending-message generic store frames) live in QueueNextTransport
-- and NotificationPreservation, imported above.
-- ============================================================================

/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` preserves `badgeWellFormed`.
Neither the `.reply` store nor the caller `.tcb` store writes a notification
badge or a CNode capability badge. -/
private theorem linkCallerReply_preserves_badgeWellFormed
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    badgeWellFormed st' := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hInv1 : badgeWellFormed st1 := by
      obtain ⟨hNtfn, hCap⟩ := hInv
      unfold SystemState.linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => simp [hGetR] at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · exact ⟨storeObject_nonNotification_preserves_notificationBadgesWellFormed
                   st st1 rid.toObjId _ hNtfn hObjInv hLink (fun ntfn h => by cases h),
                 storeObject_preserves_capabilityBadgesWellFormed
                   st st1 rid.toObjId _ hCap hObjInv hLink
                   (fun _ _ h => by simp [KernelObject.slotCap] at h)⟩
        · simp at hLink
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · obtain ⟨hNtfn, hCap⟩ := hInv1
        exact ⟨storeObject_nonNotification_preserves_notificationBadgesWellFormed
                 st1 st' caller.toObjId _ hNtfn hObjInv1 hStep (fun ntfn h => by cases h),
               storeObject_preserves_capabilityBadgesWellFormed
                 st1 st' caller.toObjId _ hCap hObjInv1 hStep
                 (fun _ _ h => ⟨_, (SystemState.getTcb?_eq_some_iff _ _ _).mp hT, h⟩)⟩
      · simp at hStep

/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` preserves `allPendingMessagesBounded`.
The `.reply` store touches no TCB; the caller `.tcb` store leaves `pendingMessage`
unchanged (`{ tcb with replyObject := … }.pendingMessage = tcb.pendingMessage`). -/
private theorem linkCallerReply_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st'))
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P st' := by
  unfold SystemState.linkCallerReply at hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    -- The `.reply` store: a TCB present post-store sits at an OTHER slot.
    have hInv1 : pendingMessagesSatisfy P st1 := by
      unfold SystemState.linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => simp [hGetR] at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · intro t tcb msg hObj hMsg
          by_cases hEq : t.toObjId = rid.toObjId
          · rw [hEq, storeObject_objects_eq st st1 rid.toObjId _ hObjInv hLink] at hObj; cases hObj
          · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb) := by
              rwa [storeObject_objects_ne st st1 rid.toObjId t.toObjId _ hEq hObjInv hLink] at hObj
            exact hInv t tcb msg hObjPre hMsg
        · simp at hLink
    have hObjInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · -- Caller `.tcb` store: pendingMessage unchanged.
        intro t tcb' msg hObj hMsg
        by_cases hEq : t.toObjId = caller.toObjId
        · rw [hEq, storeObject_objects_eq st1 st' caller.toObjId _ hObjInv1 hStep] at hObj
          cases hObj
          have hTcbPre : st1.objects[caller.toObjId]? = some (.tcb tcb) :=
            (SystemState.getTcb?_eq_some_iff st1 caller tcb).mp hT
          -- `{ tcb with replyObject := some rid }.pendingMessage = tcb.pendingMessage`.
          exact hInv1 t tcb msg (by rw [hEq]; exact hTcbPre) (by simpa using hMsg)
        · have hObjPre : st1.objects[t.toObjId]? = some (.tcb tcb') := by
            rwa [storeObject_objects_ne st1 st' caller.toObjId t.toObjId _ hEq hObjInv1 hStep] at hObj
          exact hInv1 t tcb' msg hObjPre hMsg
      · simp at hStep

/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` preserves `allPendingMessagesBounded`
— the boundedness instance of the generic in-flight transport above. -/
private theorem linkCallerReply_preserves_allPendingMessagesBounded
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st'))
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  linkCallerReply_preserves_pendingMessagesSatisfy st st' caller rid hObjInv hStep hInv

/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` preserves `badgeWellFormed`.
None of its stores (the `linkCallerReply` `.reply`/`.tcb` writes, or the server
`.tcb` `pendingReceiveReply`-clear) writes a notification badge or a CNode
capability badge. -/
theorem linkServerStashedReply_preserves_badgeWellFormed
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st')) :
    badgeWellFormed st' := by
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
      have hInv1 := linkCallerReply_preserves_badgeWellFormed st st1 caller rid hInv hObjInv hLink
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hInv1
      | some sTcb =>
        simp only [hT] at hStep
        obtain ⟨hNtfn, hCap⟩ := hInv1
        exact ⟨storeObject_nonNotification_preserves_notificationBadgesWellFormed
                 st1 st' server.toObjId _ hNtfn hObjInv1 hStep (fun ntfn h => by cases h),
               storeObject_preserves_capabilityBadgesWellFormed
                 st1 st' server.toObjId _ hCap hObjInv1 hStep
                 (fun _ _ h => ⟨_, (SystemState.getTcb?_eq_some_iff _ _ _).mp hT, h⟩)⟩

/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` preserves
`allPendingMessagesBounded`.  The `linkCallerReply` leg leaves every TCB's
`pendingMessage` unchanged; the server `.tcb` store clears `pendingReceiveReply`,
which leaves `pendingMessage` unchanged
(`{ sTcb with pendingReceiveReply := none }.pendingMessage = sTcb.pendingMessage`). -/
theorem linkServerStashedReply_preserves_allPendingMessagesBounded
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkServerStashedReply caller server st = .ok ((), st'))
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' := by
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
      have hInv1 := linkCallerReply_preserves_allPendingMessagesBounded st st1 caller rid hObjInv hLink hInv
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hInv1
      | some sTcb =>
        simp only [hT] at hStep
        intro t tcb' msg hObj hMsg
        by_cases hEq : t.toObjId = server.toObjId
        · rw [hEq, storeObject_objects_eq st1 st' server.toObjId _ hObjInv1 hStep] at hObj
          cases hObj
          have hTcbPre : st1.objects[server.toObjId]? = some (.tcb sTcb) :=
            (SystemState.getTcb?_eq_some_iff st1 server sTcb).mp hT
          -- `{ sTcb with pendingReceiveReply := none }.pendingMessage = sTcb.pendingMessage`.
          exact hInv1 t sTcb msg (by rw [hEq]; exact hTcbPre) (by simpa using hMsg)
        · have hObjPre : st1.objects[t.toObjId]? = some (.tcb tcb') := by
            rwa [storeObject_objects_ne st1 st' server.toObjId t.toObjId _ hEq hObjInv1 hStep] at hObj
          exact hInv1 t tcb' msg hObjPre hMsg

-- ============================================================================
-- WS-H12e: allPendingMessagesBounded preservation (frame lemmas)
-- Deferred from WS-H12d — see CHANGELOG v0.14.1 line 77.
-- ============================================================================

/-- WS-H12c: `storeObject` preserves `contextMatchesCurrent` when the stored
object at the current thread's ID preserves `registerContext`.

Requires `currentThreadValid` to exclude the impossible case where the current
thread has no TCB in the object store. -/
theorem storeObject_preserves_contextMatchesCurrent
    (st st' : SystemState) (oid : SeLe4n.ObjId) (obj : KernelObject)
    (hInv : contextMatchesCurrent st)
    (hValid : currentThreadValid st)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid obj st = .ok ((), st'))
    (hRegCtx : ∀ tid tcb, (st.scheduler.currentOnCore bootCoreId) = some tid → tid.toObjId = oid →
      st.objects[oid]? = some (.tcb tcb) →
      ∃ tcb', obj = .tcb tcb' ∧ tcb'.registerContext = tcb.registerContext) :
    contextMatchesCurrent st' := by
  have hSched : st'.scheduler = st.scheduler := storeObject_scheduler_eq st st' oid obj hStore
  have hMach : st'.machine = st.machine := storeObject_machine_eq st st' oid obj hStore
  unfold contextMatchesCurrent at hInv ⊢; rw [hSched, hMach]
  cases hCur : (st.scheduler.currentOnCore bootCoreId) with
  | none => trivial
  | some tid =>
    simp only [hCur] at hInv ⊢
    simp only [currentThreadValid, hCur] at hValid
    obtain ⟨curTcb, hCurTcb⟩ := hValid
    by_cases hEq : tid.toObjId = oid
    · rw [hEq, storeObject_objects_eq st st' oid obj hObjInv hStore]
      obtain ⟨tcb', hNew, hReg⟩ := hRegCtx tid curTcb hCur hEq (hEq ▸ hCurTcb)
      rw [hNew]; simp only
      simp only [hCurTcb] at hInv; rw [hReg]; exact hInv
    · rw [storeObject_objects_ne st st' oid tid.toObjId obj hEq hObjInv hStore]; exact hInv

/-- WS-H12c: IPC TCB stores preserve `contextMatchesCurrent`. -/
theorem storeTcbIpcState_preserves_contextMatchesCurrent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hInv : contextMatchesCurrent st)
    (hValid : currentThreadValid st)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st') :
    contextMatchesCurrent st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore, Except.ok.injEq] at hStep; subst hStep
      exact storeObject_preserves_contextMatchesCurrent st pair.2 tid.toObjId _ hInv hValid hObjInv hStore
        (fun tid' tcb' hCur hEq hObj => by
          have hTcbObj := lookupTcb_some_objects st tid tcb hLookup
          rw [hTcbObj] at hObj; cases hObj
          exact ⟨(tcb.setIpcState ipc), rfl, rfl⟩)

theorem storeTcbIpcStateAndMessage_preserves_contextMatchesCurrent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hInv : contextMatchesCurrent st)
    (hValid : currentThreadValid st)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st') :
    contextMatchesCurrent st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore, Except.ok.injEq] at hStep; subst hStep
      exact storeObject_preserves_contextMatchesCurrent st pair.2 tid.toObjId _ hInv hValid hObjInv hStore
        (fun tid' tcb' hCur hEq hObj => by
          have hTcbObj := lookupTcb_some_objects st tid tcb hLookup
          rw [hTcbObj] at hObj; cases hObj
          exact ⟨(TCB.setIpcState { tcb with pendingMessage := msg } ipc), rfl, rfl⟩)

theorem storeTcbPendingMessage_preserves_contextMatchesCurrent
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hInv : contextMatchesCurrent st)
    (hValid : currentThreadValid st)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st') :
    contextMatchesCurrent st' := by
  unfold storeTcbPendingMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hStore : storeObject tid.toObjId (.tcb { tcb with pendingMessage := msg }) st with
    | error e => simp [hStore] at hStep
    | ok pair =>
      simp only [hStore, Except.ok.injEq] at hStep; subst hStep
      exact storeObject_preserves_contextMatchesCurrent st pair.2 tid.toObjId _ hInv hValid hObjInv hStore
        (fun tid' tcb' hCur hEq hObj => by
          have hTcbObj := lookupTcb_some_objects st tid tcb hLookup
          rw [hTcbObj] at hObj; cases hObj
          exact ⟨{ tcb with pendingMessage := msg }, rfl, rfl⟩)

/-- WS-ZA ZA4.5: a step writing only run-queue links, keeping the boot core's
current thread and the machine registers, keeps the saved context matching. -/
theorem contextMatchesCurrent_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (h : st'.objectsAgreeOffRunLinks st)
    (hCur : st'.scheduler.currentOnCore bootCoreId = st.scheduler.currentOnCore bootCoreId)
    (hRegs : st'.machine.regs = st.machine.regs) (hInv : contextMatchesCurrent st) :
    contextMatchesCurrent st' := by
  unfold contextMatchesCurrent at hInv ⊢
  rw [hCur, hRegs]
  cases hc : st.scheduler.currentOnCore bootCoreId with
  | none => trivial
  | some t =>
    rw [hc] at hInv
    dsimp only at hInv ⊢
    cases hO : st'.objects[t.toObjId]? with
    | none => trivial
    | some o => cases o with
      | tcb tcb' =>
        run_links_back h at tcb' hO
        rw [hO] at hInv; exact hInv
      | _ => trivial

/-- WS-H12c: `ensureRunnable` preserves `contextMatchesCurrent`. -/
theorem ensureRunnable_preserves_contextMatchesCurrent
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : contextMatchesCurrent st) :
    contextMatchesCurrent (ensureRunnable st tid) :=
  contextMatchesCurrent_of_objectsAgreeOffRunLinks (ensureRunnable_objectsAgreeOffRunLinks st tid)
    (ensureRunnable_scheduler_current st tid)
    (congrArg (fun s => s.machine.regs) (ensureRunnable_onlyObjectsSchedulerDiffer st tid).eq) hInv

/-- WS-H12c: `removeRunnable` preserves `contextMatchesCurrent`. -/
theorem removeRunnable_preserves_contextMatchesCurrent
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : contextMatchesCurrent st) :
    contextMatchesCurrent (removeRunnable st tid) := by
  by_cases hEq : (st.scheduler.currentOnCore bootCoreId) = some tid
  · unfold contextMatchesCurrent
    rw [removeRunnable_scheduler_current, ite_eq_left hEq]; trivial
  · exact contextMatchesCurrent_of_objectsAgreeOffRunLinks
      (removeRunnable_objectsAgreeOffRunLinks st tid)
      (by rw [removeRunnable_scheduler_current, ite_eq_right hEq])
      (congrArg (fun s => s.machine.regs) (removeRunnable_onlyObjectsSchedulerDiffer st tid).eq) hInv

-- ============================================================================
-- WS-H12e: allPendingMessagesBounded preservation (frame lemmas)
-- Deferred from WS-H12d — see CHANGELOG v0.14.1 line 77.
-- ============================================================================

/-- WS-H12e: ensureRunnable preserves allPendingMessagesBounded.
ensureRunnable only modifies scheduler state; the object store is unchanged. -/
theorem ensureRunnable_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P (ensureRunnable st tid) := by
  intro t tcb msg hObj hMsg
  run_links_back ensureRunnable_objectsAgreeOffRunLinks st tid at tcb hObj
  exact hInv t tcb msg hObj hMsg

/-- WS-H12e: ensureRunnable preserves allPendingMessagesBounded — the boundedness
instance of the generic in-flight transport above. -/
theorem ensureRunnable_preserves_allPendingMessagesBounded
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded (ensureRunnable st tid) :=
  ensureRunnable_preserves_pendingMessagesSatisfy st tid hInv

/-- WS-H12e: removeRunnable preserves allPendingMessagesBounded.
removeRunnable only modifies scheduler state; the object store is unchanged. -/
theorem removeRunnable_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P (removeRunnable st tid) := by
  intro t tcb msg hObj hMsg
  run_links_back (removeRunnable_objectsAgreeOffRunLinks _ _) at tcb hObj
  exact hInv t tcb msg hObj hMsg

/-- WS-H12e: removeRunnable preserves allPendingMessagesBounded — the boundedness
instance of the generic in-flight transport above. -/
theorem removeRunnable_preserves_allPendingMessagesBounded
    (st : SystemState) (tid : SeLe4n.ThreadId)
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded (removeRunnable st tid) :=
  removeRunnable_preserves_pendingMessagesSatisfy st tid hInv

/-- WS-H12e: storeTcbIpcState preserves allPendingMessagesBounded.
storeTcbIpcState only changes `ipcState`, not `pendingMessage`. -/
theorem storeTcbIpcState_preserves_allPendingMessagesBounded
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcState st tid ipc = .ok st')
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' := by
  unfold storeTcbIpcState modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId (.tcb (tcb.setIpcState ipc)) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
          simp only [hStore] at hStep; have := Except.ok.inj hStep; subst this
          have hTcbPre := lookupTcb_some_objects st tid tcb hLookup
          intro t tcb' msg hObj hMsg
          by_cases hEq : t.toObjId = tid.toObjId
          · rw [hEq, storeObject_objects_eq st pair.2 tid.toObjId _ hObjInv hStore] at hObj
            cases hObj; simp at hMsg
            -- pendingMessage is preserved: { tcb with ipcState := ipc }.pendingMessage = tcb.pendingMessage
            exact hInv t tcb msg (by rw [hEq]; exact hTcbPre) hMsg
          · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb') := by
              rwa [storeObject_objects_ne st pair.2 tid.toObjId t.toObjId _ hEq hObjInv hStore] at hObj
            exact hInv t tcb' msg hObjPre hMsg

/-- WS-H12e: storeTcbIpcStateAndMessage preserves allPendingMessagesBounded
when the new pending message (if any) satisfies `bounded`. -/
theorem storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hMsgP : ∀ m, msg = some m → P m)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P st' := by
  unfold storeTcbIpcStateAndMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId
        (.tcb (TCB.setIpcState { tcb with pendingMessage := msg } ipc)) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
          simp only [hStore] at hStep; have := Except.ok.inj hStep; subst this
          intro t tcb' m hObj hPend
          by_cases hEq : t.toObjId = tid.toObjId
          · rw [hEq, storeObject_objects_eq st pair.2 tid.toObjId _ hObjInv hStore] at hObj
            cases hObj; simp at hPend
            exact hMsgP m hPend
          · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb') := by
              rwa [storeObject_objects_ne st pair.2 tid.toObjId t.toObjId _ hEq hObjInv hStore] at hObj
            exact hInv t tcb' m hObjPre hPend

/-- The store of a thread a signal wakes holds no message (`TCB.signalWoken`), so every
in-flight message predicate survives it. -/
theorem storeTcbSignalWoken_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st')
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P st' := by
  obtain ⟨t0, _, _, hAt, hO⟩ := modifyTcb_objects hObjInv hStep
  intro t tcb' m hObj hPend
  by_cases hEq : t.toObjId = tid.toObjId
  · rw [hEq, hAt] at hObj; cases hObj; cases hPend
  · exact hInv t tcb' m (by rwa [hO _ hEq] at hObj) hPend

theorem storeTcbSignalWoken_preserves_allPendingMessagesBounded
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalWoken st tid badge = .ok st')
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  storeTcbSignalWoken_preserves_pendingMessagesSatisfy st st' tid badge hObjInv hStep hInv

/-- The store of a thread a signal wakes holds no message (`TCB.signalBoundWoken`), so every
in-flight message predicate survives it. -/
theorem storeTcbSignalBoundWoken_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st')
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P st' := by
  obtain ⟨t0, _, _, hAt, hO⟩ := modifyTcb_objects hObjInv hStep
  intro t tcb' m hObj hPend
  by_cases hEq : t.toObjId = tid.toObjId
  · rw [hEq, hAt] at hObj; cases hObj; cases hPend
  · exact hInv t tcb' m (by rwa [hO _ hEq] at hObj) hPend

theorem storeTcbSignalBoundWoken_preserves_allPendingMessagesBounded
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbSignalBoundWoken st tid badge = .ok st')
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  storeTcbSignalBoundWoken_preserves_pendingMessagesSatisfy st st' tid badge hObjInv hStep hInv

/-- WS-H12e: storeTcbIpcStateAndMessage preserves allPendingMessagesBounded when the
new pending message (if any) is bounded — the boundedness instance of the generic
in-flight transport above. -/
theorem storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hMsgBounded : ∀ m, msg = some m → m.bounded)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbIpcStateAndMessage st tid ipc msg = .ok st')
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy st st' tid ipc msg
    hMsgBounded hObjInv hStep hInv

/-- Finding F-1: `storeTcbReceiveComplete` preserves allPendingMessagesBounded
when the delivered message satisfies `bounded`.  Mirror of
`storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded`. -/
theorem storeTcbReceiveComplete_preserves_allPendingMessagesBounded
    (st st' : SystemState) (tid : SeLe4n.ThreadId)
    (msg : Option IpcMessage)
    (hMsgBounded : ∀ m, msg = some m → m.bounded)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbReceiveComplete st tid msg = .ok st')
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' := by
  unfold storeTcbReceiveComplete modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId
        (.tcb (TCB.setIpcState { tcb with pendingMessage := msg, pendingReceiveReplyCode := 0 } .ready)) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
          simp only [hStore] at hStep; have := Except.ok.inj hStep; subst this
          intro t tcb' m hObj hPend
          by_cases hEq : t.toObjId = tid.toObjId
          · rw [hEq, storeObject_objects_eq st pair.2 tid.toObjId _ hObjInv hStore] at hObj
            cases hObj; simp at hPend
            exact hMsgBounded m hPend
          · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb') := by
              rwa [storeObject_objects_ne st pair.2 tid.toObjId t.toObjId _ hEq hObjInv hStore] at hObj
            exact hInv t tcb' m hObjPre hPend

/-- WS-H12e: storeTcbPendingMessage preserves allPendingMessagesBounded
when the new pending message (if any) satisfies `bounded`. -/
theorem storeTcbPendingMessage_preserves_allPendingMessagesBounded
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (msg : Option IpcMessage)
    (hMsgBounded : ∀ m, msg = some m → m.bounded)
    (hObjInv : st.objects.invExt)
    (hStep : storeTcbPendingMessage st tid msg = .ok st')
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' := by
  unfold storeTcbPendingMessage modifyTcb at hStep
  cases hLookup : lookupTcb st tid with
  | none => simp [hLookup] at hStep
  | some tcb =>
      simp only [hLookup] at hStep
      cases hStore : storeObject tid.toObjId (.tcb { tcb with pendingMessage := msg }) st with
      | error e => simp [hStore] at hStep
      | ok pair =>
          simp only [hStore] at hStep; have := Except.ok.inj hStep; subst this
          intro t tcb' m hObj hPend
          by_cases hEq : t.toObjId = tid.toObjId
          · rw [hEq, storeObject_objects_eq st pair.2 tid.toObjId _ hObjInv hStore] at hObj
            cases hObj; simp at hPend
            exact hMsgBounded m hPend
          · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb') := by
              rwa [storeObject_objects_ne st pair.2 tid.toObjId t.toObjId _ hEq hObjInv hStore] at hObj
            exact hInv t tcb' m hObjPre hPend

/-- WS-H12e: storeObject for endpoint preserves allPendingMessagesBounded.
Endpoints don't carry pending messages, so the TCB predicate is unaffected. -/
theorem storeObject_endpoint_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok ((), st'))
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P st' := by
  intro t tcb msg hObj hMsg
  by_cases hEq : t.toObjId = oid
  · rw [hEq, storeObject_objects_eq st st' oid _ hObjInv hStore] at hObj; cases hObj
  · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb) := by
      rwa [storeObject_objects_ne st st' oid t.toObjId _ hEq hObjInv hStore] at hObj
    exact hInv t tcb msg hObjPre hMsg

/-- WS-H12e: storeObject for endpoint preserves allPendingMessagesBounded — the
boundedness instance of the generic in-flight transport above. -/
theorem storeObject_endpoint_preserves_allPendingMessagesBounded
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.endpoint ep) st = .ok ((), st'))
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  storeObject_endpoint_preserves_pendingMessagesSatisfy st st' oid ep hObjInv hStore hInv

/-- WS-H12e: storeObject for notification preserves allPendingMessagesBounded.
Notifications are not TCBs, so no TCB's pendingMessage is affected. -/
theorem storeObject_notification_preserves_allPendingMessagesBounded
    (st st' : SystemState) (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.notification ntfn) st = .ok ((), st'))
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' := by
  intro t tcb msg hObj hMsg
  by_cases hEq : t.toObjId = oid
  · rw [hEq, storeObject_objects_eq st st' oid _ hObjInv hStore] at hObj; cases hObj
  · have hObjPre : st.objects[t.toObjId]? = some (.tcb tcb) := by
      rwa [storeObject_objects_ne st st' oid t.toObjId _ hEq hObjInv hStore] at hObj
    exact hInv t tcb msg hObjPre hMsg

-- ============================================================================
-- U4-K: endpointQueuePopHead/Enqueue preservation
-- ============================================================================

/-- WS-WQ: an endpoint ring write keeps every in-flight message: it writes the
endpoint and ring links, never a pending message. -/
theorem EndpointRingWrite.pendingMessagesSatisfy {P : IpcMessage → Prop}
    {st st' : SystemState} {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e)
    (hObjInv : st.objects.invExt) (hInv : SeLe4n.Kernel.pendingMessagesSatisfy P st) :
    SeLe4n.Kernel.pendingMessagesSatisfy P st' := by
  intro t tcb msg hObj hMsg
  obtain ⟨t0, h0, hf⟩ := w.tcb_field_backward hObjInv TCB.pendingMessage
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hObj
  exact hInv t t0 msg h0 (hf.trans hMsg)

/-- WS-WQ: an endpoint ring write keeps every badge: notifications are kept and
every capability slot reads as before. -/
theorem EndpointRingWrite.badgeWellFormed {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt)
    (h : SeLe4n.Kernel.badgeWellFormed st) : SeLe4n.Kernel.badgeWellFormed st' :=
  ⟨fun oid ntfn b hN hB => h.1 oid ntfn b (w.notification_backward hObjInv hN) hB,
   capabilityBadgesWellFormed_of_slotCap_back h.2 fun oid o' hO => by
    by_cases hk : oid = e
    · subst hk
      obtain ⟨ep, hE⟩ := w.ep
      obtain ⟨ep', hE'⟩ := (w.objects hObjInv).2.1
      rw [hE'] at hO; cases hO
      exact ⟨.endpoint ep, hE, rfl⟩
    · cases o' with
      | tcb t' =>
        obtain ⟨t, ht, he⟩ := w.tcb_field_backward hObjInv (fun t => (t.spaceCells, t.spaceLinks))
          (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) hO
        exact ⟨.tcb t, ht, (KernelObject.slots_eq_of_tcbSlots (o := .tcb t) (o' := .tcb t') rfl
          (by simp [KernelObject.objectType]) (congrArg some he.symm)).1⟩
      | _ => exact ⟨_, w.non_tcb_backward hObjInv hk hO (fun _ h => by cases h), rfl⟩⟩

/-- WS-WQ: an endpoint ring write keeps every binding. -/
theorem EndpointRingWrite.sameSchedContextBindings {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt) :
    SeLe4n.Kernel.sameSchedContextBindings st st' := fun _ _ h =>
  w.tcb_field_backward hObjInv TCB.schedContextBinding
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) h

/-- WS-WQ: an endpoint ring write keeps every timeout budget. -/
theorem EndpointRingWrite.timeoutBudgetFrame {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt) :
    SeLe4n.Kernel.timeoutBudgetFrame st st' := fun _ _ h =>
  w.tcb_field_backward hObjInv TCB.timeoutBudget
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) h

/-- WS-WQ: an endpoint ring write keeps every reply-blocked caller's reply. -/
theorem EndpointRingWrite.blockedOnReplyHasReplyObject {st st' : SystemState}
    {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt)
    (hInv : SeLe4n.Kernel.blockedOnReplyHasReplyObject st) :
    SeLe4n.Kernel.blockedOnReplyHasReplyObject st' := by
  intro tid tcb ep h hB
  obtain ⟨t0, h0, hf⟩ := w.tcb_field_backward hObjInv (fun t => (t.ipcState, t.replyObject))
    (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) h
  simp only [Prod.mk.injEq] at hf
  rw [← hf.2]; exact hInv tid t0 ep h0 (hf.1.trans hB)

/-- WS-WQ: an endpoint ring write frames the reply linkage. -/
theorem EndpointRingWrite.replyLinkageFrame {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt) :
    SeLe4n.Kernel.replyLinkageFrame st st' where
  replyCallerAgree rid c := by
    constructor
    · rintro ⟨r, h, hc⟩
      exact ⟨r, (w.other_eq hObjInv (fun _ h => by cases h) (fun _ h => by cases h)).mp h, hc⟩
    · rintro ⟨r, h, hc⟩
      exact ⟨r, (w.other_eq hObjInv (fun _ h => by cases h) (fun _ h => by cases h)).mpr h, hc⟩
  pullback _ _ h := by
    obtain ⟨t0, h0, hf⟩ := w.tcb_field_backward hObjInv TCB.replyObject
      (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) h
    exact ⟨t0, h0, hf.symm⟩
  pushLinked _ _ _ h _ := by
    obtain ⟨t', h', hf⟩ := w.tcb_field_forward hObjInv (fun t => (t.ipcState, t.replyObject))
      (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) h
    simp only [Prod.mk.injEq] at hf
    exact ⟨t', h', hf.2.symm, fun ep hB => ⟨ep, hf.1.symm.trans hB⟩⟩

/-- WS-WQ: an endpoint ring write frames the donation owners. -/
theorem EndpointRingWrite.donationOwnerFrame {st st' : SystemState} {e : SeLe4n.ObjId}
    (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt) :
    SeLe4n.Kernel.donationOwnerFrame st st' where
  scForward _ sc h :=
    ⟨sc, (w.other_eq hObjInv (fun _ h => by cases h) (fun _ h => by cases h)).mpr h, rfl⟩
  ownerForward _ _ h hU hR := by
    obtain ⟨t', h', hf⟩ := w.tcb_field_forward hObjInv
      (fun t => (t.ipcState, t.schedContextBinding))
      (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl) h
    simp only [Prod.mk.injEq] at hf
    obtain ⟨ep, hEp⟩ := hR
    exact ⟨t', h', hf.2 ▸ hU, ep, hf.1.symm.trans hEp⟩

/-- WS-WQ: an endpoint ring write keeps every stashed reply. -/
theorem EndpointRingWrite.pendingReceiveReplyWellFormed {st st' : SystemState}
    {e : SeLe4n.ObjId} (w : EndpointRingWrite st st' e) (hObjInv : st.objects.invExt)
    (h : SeLe4n.Kernel.pendingReceiveReplyWellFormed st) :
    SeLe4n.Kernel.pendingReceiveReplyWellFormed st' := by
  have back : ∀ {t : SeLe4n.ThreadId} {tcb' : TCB}, st'.getTcb? t = some tcb' →
      ∃ tcb, st.getTcb? t = some tcb ∧ tcb'.ipcState = tcb.ipcState ∧
        tcb'.pendingReceiveReply = tcb.pendingReceiveReply := by
    intro t tcb' hT
    obtain ⟨t0, h0, hf⟩ := w.tcb_field_backward hObjInv
      (fun t => (t.ipcState, t.pendingReceiveReply))
      (tcbNtfnLinkRewrite_field _ fun _ _ _ _ _ => rfl)
      ((SystemState.getTcb?_eq_some_iff _ t tcb').mp hT)
    simp only [Prod.mk.injEq] at hf
    exact ⟨t0, (SystemState.getTcb?_eq_some_iff _ t t0).mpr h0, hf.1.symm, hf.2.symm⟩
  have hR : ∀ rid, st'.getReply? rid = st.getReply? rid := by
    intro rid
    unfold SystemState.getReply?
    cases h1 : st.objects[rid.toObjId]? with
    | some o =>
      cases o with
      | reply r => rw [(w.other_eq hObjInv (fun _ h => by cases h) (fun _ h => by cases h)).mpr h1]
      | _ =>
        cases h2 : st'.objects[rid.toObjId]? with
        | none => rfl
        | some o' =>
          cases o' with
          | reply r' =>
            rw [(w.other_eq hObjInv (fun _ h => by cases h) (fun _ h => by cases h)).mp h2] at h1
            cases h1
          | _ => rfl
    | none =>
      cases h2 : st'.objects[rid.toObjId]? with
      | none => rfl
      | some o' =>
        cases o' with
        | reply r' =>
          rw [(w.other_eq hObjInv (fun _ h => by cases h) (fun _ h => by cases h)).mp h2] at h1
          cases h1
        | _ => rfl
  refine ⟨fun tid tcb' rid hT hP => ?_, fun t1 t2 c1 c2 rid h1 h2 p1 p2 => ?_,
    fun tid tcb' rid hT hP => ?_⟩
  · obtain ⟨tcb, hT0, hI, hP0⟩ := back hT
    obtain ⟨⟨ep, hEp⟩, ⟨r, hr, hc⟩⟩ := h.1 tid tcb rid hT0 (hP0 ▸ hP)
    exact ⟨⟨ep, hI.trans hEp⟩, ⟨r, (hR rid).trans hr, hc⟩⟩
  · obtain ⟨d1, h1', _, q1⟩ := back h1
    obtain ⟨d2, h2', _, q2⟩ := back h2
    exact h.2.1 t1 t2 d1 d2 rid h1' h2' (q1 ▸ p1) (q2 ▸ p2)
  · obtain ⟨tcb, hT0, _, hP0⟩ := back hT
    obtain ⟨r, hr, hs⟩ := h.2.2 tid tcb rid hT0 (hP0 ▸ hP)
    exact ⟨r, (hR rid).trans hr, hs⟩

/-- U4-K: endpointQueuePopHead preserves every in-flight message. -/
theorem endpointQueuePopHead_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (headTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st'))
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P st' :=
  (endpointQueuePopHead_ringWrite hStep).pendingMessagesSatisfy hObjInv hInv

/-- U4-K: endpointQueuePopHead preserves allPendingMessagesBounded. -/
theorem endpointQueuePopHead_preserves_allPendingMessagesBounded
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (headTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st'))
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  endpointQueuePopHead_preserves_pendingMessagesSatisfy endpointId isReceiveQ st st' tid
    headTcb hObjInv hStep hInv

/-- U4-K: endpointQueuePopHead preserves badgeWellFormed. -/
theorem endpointQueuePopHead_preserves_badgeWellFormed
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool)
    (st st' : SystemState) (tid : SeLe4n.ThreadId) (headTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st'))
    (hInv : badgeWellFormed st) :
    badgeWellFormed st' :=
  (endpointQueuePopHead_ringWrite hStep).badgeWellFormed hObjInv hInv

/-- U4-K: endpointQueueEnqueue preserves every in-flight message. -/
theorem endpointQueueEnqueue_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (enqueueTid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P st' :=
  (endpointQueueEnqueue_ringWrite hStep).pendingMessagesSatisfy hObjInv hInv

/-- U4-K: endpointQueueEnqueue preserves allPendingMessagesBounded. -/
theorem endpointQueueEnqueue_preserves_allPendingMessagesBounded
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (enqueueTid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  endpointQueueEnqueue_preserves_pendingMessagesSatisfy endpointId isReceiveQ enqueueTid st st'
    hObjInv hStep hInv

/-- U4-K: endpointQueueEnqueue preserves badgeWellFormed. -/
theorem endpointQueueEnqueue_preserves_badgeWellFormed
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (enqueueTid : SeLe4n.ThreadId)
    (st st' : SystemState)
    (hObjInv : st.objects.invExt)
    (hStep : endpointQueueEnqueue endpointId isReceiveQ enqueueTid st = .ok st')
    (hInv : badgeWellFormed st) :
    badgeWellFormed st' :=
  (endpointQueueEnqueue_ringWrite hStep).badgeWellFormed hObjInv hInv

/-- WS-H12e: notificationSignal preserves allPendingMessagesBounded.
notificationSignal stores a notification object and calls storeTcbIpcState +
ensureRunnable. None of these modify any TCB's pendingMessage. -/
theorem notificationSignal_preserves_allPendingMessagesBounded
    (st st' : SystemState)
    (notificationId : SeLe4n.ObjId) (badge : SeLe4n.Badge)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : notificationSignal notificationId badge st = .ok ((), st')) :
    allPendingMessagesBounded st' := by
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
          simp only [hWaiters] at hStep
          revert hStep
          -- WS-WQ: the ring unlink comes first and rewrites wait-queue links only.
          have hD := detachNtfnHead_linksRewritten st waiter hObjInv
          cases hStore : storeObject notificationId
              (.notification (ntfn.withHeadPopped (ntfnSuccessor? st waiter)))
              (detachNtfnHead st waiter) with
          | error e => simp
          | ok pair =>
              simp only
              have hInv1 := storeObject_notification_preserves_allPendingMessagesBounded
                _ pair.2 notificationId _ hD.2.1 hStore
                (allPendingMessagesBounded_of_ntfnLinksRewritten hD hInv)
              -- R3-A/M-16: storeTcbIpcStateAndMessage replaces storeTcbIpcState
              cases hIpc : storeTcbSignalWoken pair.2 waiter badge with
              | error e => simp
              | ok st'' =>
                  simp only [Except.ok.injEq, Prod.mk.injEq]
                  intro ⟨_, hEq⟩; subst hEq
                  have hObjInvPair : pair.2.objects.invExt :=
                    storeObject_preserves_objects_invExt _ pair.2 notificationId _ hD.2.1 hStore
                  exact ensureRunnable_preserves_allPendingMessagesBounded _ waiter
                    (storeTcbSignalWoken_preserves_allPendingMessagesBounded
                      pair.2 st'' waiter _ hObjInvPair hIpc hInv1)
      | none =>
          simp only [hWaiters] at hStep
          exact storeObject_notification_preserves_allPendingMessagesBounded
            st st' notificationId _ hObjInv hStep hInv

/-- WS-H12e: notificationWait preserves allPendingMessagesBounded.
notificationWait stores a notification object and calls storeTcbIpcState +
ensureRunnable/removeRunnable. None of these modify any TCB's pendingMessage. -/
theorem notificationWaitPark_preserves_allPendingMessagesBounded
    (st st' : SystemState)
    (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (result : Option SeLe4n.Badge)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : notificationWaitPark notificationId waiter st = .ok (result, st')) :
    allPendingMessagesBounded st' := by
  unfold notificationWaitPark SystemState.getObject? at hStep
  cases hObj : st.objects[notificationId]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | endpoint _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | notification ntfn =>
      simp only [hObj] at hStep
      cases hBadge : ntfn.pendingBadge with
      | some badge =>
          simp only [hBadge] at hStep
          revert hStep
          cases hStore : storeObject notificationId
              (.notification
                { state := .idle, 
                  hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero, boundTCBCode := ntfn.boundTCBCode, taintTag0 := ntfn.taintTag0, taintTag1 := ntfn.taintTag1, taintTag2 := ntfn.taintTag2, taintTag3 := ntfn.taintTag3, taintTag4 := ntfn.taintTag4, taintTag5 := ntfn.taintTag5, taintTag6 := ntfn.taintTag6, taintTag7 := ntfn.taintTag7, taintCount := ntfn.taintCount, taintSaturated := ntfn.taintSaturated, schedContextCode := ntfn.schedContextCode }) st with
          | error e => simp
          | ok pair =>
              simp only
              have hInv1 := storeObject_notification_preserves_allPendingMessagesBounded
                st pair.2 notificationId _ hObjInv hStore hInv
              cases hIpc : storeTcbIpcState pair.2 waiter .ready with
              | error e => simp
              | ok st'' =>
                  simp only [Except.ok.injEq, Prod.mk.injEq]
                  intro ⟨_, hEq⟩; subst hEq
                  have hObjInvPair : pair.2.objects.invExt :=
                    storeObject_preserves_objects_invExt st pair.2 notificationId _ hObjInv hStore
                  exact storeTcbIpcState_preserves_allPendingMessagesBounded
                    pair.2 st'' waiter _ hObjInvPair hIpc hInv1
      | none =>
          simp only [hBadge] at hStep
          cases hLk : lookupTcb st waiter with
          | none => simp [hLk] at hStep
          | some tcb =>
              simp only [hLk] at hStep
              split at hStep
              · simp at hStep
              · revert hStep
                cases hStore : storeObject notificationId _ st with
                | error e => simp
                | ok pair =>
                    simp only
                    have hLk' := lookupTcb_preserved_by_storeObject_notification hLk hObj hObjInv hStore
                    simp only [storeTcbIpcStateAndMessage_fromTcb_eq hLk']
                    have hInv1 := storeObject_notification_preserves_allPendingMessagesBounded
                      st pair.2 notificationId _ hObjInv hStore hInv
                    have hObjInvPairN : pair.2.objects.invExt :=
                      storeObject_preserves_objects_invExt st pair.2 notificationId _ hObjInv hStore
                    cases hIpc : storeTcbIpcStateAndMessage pair.2 waiter
                        (.blockedOnNotification notificationId) none with
                    | error e => simp
                    | ok st'' =>
                        simp only [Except.ok.injEq, Prod.mk.injEq]
                        intro ⟨_, hEq⟩; subst hEq
                        have hInv2 := storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
                          pair.2 st'' waiter _ none (by simp) hObjInvPairN hIpc hInv1
                        exact removeRunnable_preserves_allPendingMessagesBounded st'' waiter hInv2

/-- WS-H12e, restated at WS-ZA ZA4.4: `notificationWait` preserves
`allPendingMessagesBounded` — the park does, and the link-in rewrites queue
links only, never a pending message. -/
theorem notificationWait_preserves_allPendingMessagesBounded
    (st st' : SystemState)
    (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (result : Option SeLe4n.Badge)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : notificationWait notificationId waiter st = .ok (result, st')) :
    allPendingMessagesBounded st' := by
  rcases notificationWait_ok_cases hStep with ⟨_, _, hP⟩ | ⟨_, stP, hP, hL⟩
  · exact notificationWaitPark_preserves_allPendingMessagesBounded st st' notificationId waiter _
      hInv hObjInv hP
  · have hP' := notificationWaitPark_preserves_allPendingMessagesBounded st stP notificationId
      waiter _ hInv hObjInv hP
    intro t tx msg hx hMsg
    obtain ⟨ty, hy, np, nn, lp, ln, rfl⟩ :=
      linkNtfnWaiter_tcb_backward (notificationWaitPark_preserves_objects_invExt hObjInv hP) hL _ tx hx
    exact hP' t ty msg hy hMsg

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `allPendingMessagesBounded` —
`pendingMessage` is among the TCB fields the consume's `replyObject := none`
write leaves unchanged. -/
theorem consumeCallerReply_preserves_allPendingMessagesBounded
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : allPendingMessagesBounded st)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    allPendingMessagesBounded st' := by
  have hFwd := consumeCallerReply_tcb_forward st st' caller rid hObjInv hStep
  intro tid tcb msg hObj hMsg
  obtain ⟨ty, hSt, _, hPM, _⟩ := hFwd tid.toObjId tcb hObj
  exact hInv tid ty msg hSt (hPM ▸ hMsg)

open SeLe4n.Model.SystemState in
/-- PR #827 #3 fold: `consumeCallerReply` preserves `badgeWellFormed` — both
clauses read `.notification` objects and object slots, which its kind-preserving
writes keep. -/
theorem consumeCallerReply_preserves_badgeWellFormed
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : badgeWellFormed st)
    (hStep : consumeCallerReply caller rid st = .ok ((), st')) :
    badgeWellFormed st' := by
  have hNT := consumeCallerReply_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  obtain ⟨hNB, hCB⟩ := hInv
  refine ⟨?_, ?_⟩
  · intro oid ntfn badge hObj hBadge
    exact hNB oid ntfn badge ((hNT oid (.notification ntfn)
      (fun tt => by exact KernelObject.noConfusion)
      (fun rr => by exact KernelObject.noConfusion)).mp hObj) hBadge
  · exact capabilityBadgesWellFormed_of_slotCap_back hCB fun _ _ hO =>
      (SystemState.consumeCallerReply_kindPreservingWrite st st' caller rid hObjInv hStep).slotCap_back hO

open SeLe4n.Model.SystemState in
/-- **WS-RM (`v0.35.6`)**: and the removal preserves the three above.  Each reads
TCB fields the removal keeps, or object kinds it never writes — the splice's
stores are all `.reply`. -/
theorem removeCallerReplyFrame_preserves_allPendingMessagesBounded
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : allPendingMessagesBounded st)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    allPendingMessagesBounded st' := by
  have hFwd := removeCallerReplyFrame_tcb_forward st st' caller rid hObjInv hStep
  intro tid tcb msg hObj hMsg
  obtain ⟨ty, hSt, _, hPM, _⟩ := hFwd tid.toObjId tcb hObj
  exact hInv tid ty msg hSt (hPM ▸ hMsg)

open SeLe4n.Model.SystemState in
theorem removeCallerReplyFrame_preserves_badgeWellFormed
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt) (hInv : badgeWellFormed st)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    badgeWellFormed st' := by
  have hNT := removeCallerReplyFrame_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  obtain ⟨hNB, hCB⟩ := hInv
  refine ⟨?_, ?_⟩
  · intro oid ntfn badge hObj hBadge
    exact hNB oid ntfn badge ((hNT oid (.notification ntfn)
      (fun tt => by exact KernelObject.noConfusion)
      (fun rr => by exact KernelObject.noConfusion)).mp hObj) hBadge
  · exact capabilityBadgesWellFormed_of_slotCap_back hCB fun _ _ hO =>
      (removeCallerReplyFrame_kindPreservingWrite st st' caller rid hObjInv hStep).slotCap_back hO

/-- WS-H12e: endpointReply preserves allPendingMessagesBounded.
endpointReply bounds-checks the message at entry, then stores it in the target
TCB via storeTcbIpcStateAndMessage with (some msg) where msg.bounded follows
from the entry-point bounds check. -/
theorem endpointReply_preserves_allPendingMessagesBounded
    (st st' : SystemState)
    (replier target : SeLe4n.ThreadId)
    (msg : IpcMessage)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    allPendingMessagesBounded st' := by
  unfold endpointReply at hStep
  -- WS-H12d: Extract bounds facts, then eliminate branches
  have hReg : ¬(maxMessageRegisters < msg.registers.size) := by intro h; simp [h] at hStep
  simp only [hReg, ↓reduceIte] at hStep
  have hMsgBounded : msg.bounded := by unfold IpcMessage.bounded; omega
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
          -- authorized = true
          cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
          | error e => simp [hStore] at hStep
          | ok st1 =>
              simp only [hStore] at hStep
              have hMid : allPendingMessagesBounded (ensureRunnable st1 target) :=
                ensureRunnable_preserves_allPendingMessagesBounded st1 target
                  (storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
                    st st1 target _ _ (by intro m hm; cases hm; exact hMsgBounded)
                    hObjInv hStore hInv)
              have hObjInvMid : (ensureRunnable st1 target).objects.invExt := by
                apply ensureRunnable_objects_invExt
                exact storeTcbIpcStateAndMessage_preserves_objects_invExt
                  st st1 target .ready (some msg) hObjInv hStore
              -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
              cases hRO : tcb.replyObject with
              | none =>
                simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
                rw [← hStep]
                exact hMid
              | some rid =>
                simp only [hRO] at hStep
                have hRm := hStep
                exact removeCallerReplyFrame_preserves_allPendingMessagesBounded _ _ target rid
                    hObjInvMid hMid hRm

-- ============================================================================
-- R3-B: Notification operation dualQueueSystemInvariant preservation
-- ============================================================================

-- ============================================================================
-- R3-B: Endpoint operation badgeWellFormed preservation
-- Endpoint operations only modify TCB and endpoint objects (never notifications
-- or CNodes), so badge well-formedness is preserved by construction.
-- ============================================================================

/-- R3-B: endpointReply preserves badgeWellFormed.
Calls storeTcbIpcStateAndMessage + ensureRunnable — neither stores a
notification or CNode. -/
theorem endpointReply_preserves_badgeWellFormed
    (st st' : SystemState)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    badgeWellFormed st' := by
  -- Mirror the structure of endpointReply_preserves_dualQueueSystemInvariant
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
      | blockedOnReply epId' =>
          simp only [hIpc] at hStep
          -- authorized = true
          cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
          | error e => simp [hStore] at hStep
          | ok st1 =>
            simp only [hStore] at hStep
            have hInv1 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
              st st1 target .ready (some msg) hInv hObjInv hStore
            have hMid : badgeWellFormed (ensureRunnable st1 target) :=
              ensureRunnable_preserves_badgeWellFormed st1 target hInv1
            have hObjInvMid : (ensureRunnable st1 target).objects.invExt := by
              apply ensureRunnable_objects_invExt
              exact storeTcbIpcStateAndMessage_preserves_objects_invExt
                st st1 target .ready (some msg) hObjInv hStore
            -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
            cases hRO : tcb.replyObject with
            | none =>
              simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
              rw [← hStep]
              exact hMid
            | some rid =>
              simp only [hRO] at hStep
              have hRm := hStep
              exact removeCallerReplyFrame_preserves_badgeWellFormed _ _ target rid
                  hObjInvMid hMid hRm

-- ============================================================================
-- U4-K: Endpoint operation allPendingMessagesBounded preservation
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- WS-ZA ZA4.4: `consumeCallerReply` writes a reply and at most the caller's
reply link, so every TCB, read in either direction, keeps its IPC state and its
notification-queue links. -/
theorem consumeCallerReply_tcb_ntfnLinks
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.consumeCallerReply caller rid st = .ok ((), st')) :
    (∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty) ∧
    (∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
      ∃ ty, st.objects[k]? = some (.tcb ty) ∧ tx.ipcState = ty.ipcState ∧
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) := by
  unfold consumeCallerReply at hStep
  cases hCons : consumeReply rid st with
  | error e => simp [hCons] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hCons] at hStep
    have hObjInv1 := consumeReply_preserves_objects_invExt st st1 rid hObjInv hCons
    have hLeg : ∀ (k : SeLe4n.ObjId) (t : TCB),
        st1.objects[k]? = some (.tcb t) ↔ st.objects[k]? = some (.tcb t) := by
      intro k t
      unfold consumeReply at hCons
      cases hGet : st.getReply? rid with
      | none => rw [hGet] at hCons; cases hCons; exact Iff.rfl
      | some r =>
        rw [hGet] at hCons
        by_cases hs : k = rid.toObjId
        · subst hs
          rw [storeObject_objects_eq st st1 rid.toObjId _ hObjInv hCons,
            (getReply?_eq_some_iff st rid r).mp hGet]
          constructor <;> intro h <;> cases h
        · rw [storeObject_objects_ne st st1 rid.toObjId k _ hs hObjInv hCons]
    cases hT : st1.getTcb? caller with
    | none =>
      simp only [hT, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
      subst hStep
      exact ⟨fun k ty hy => ⟨ty, (hLeg k ty).mpr hy, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun k tx hx => ⟨tx, (hLeg k tx).mp hx, rfl, rfl, rfl⟩⟩
    | some tcb =>
      simp only [hT] at hStep
      have hC := (getTcb?_eq_some_iff st1 caller tcb).mp hT
      refine ⟨fun k ty hy => ?_, fun k tx hx => ?_⟩
      · by_cases hs : k = caller.toObjId
        · subst hs
          have h1 := (hLeg _ ty).mpr hy
          rw [hC] at h1; cases h1
          exact ⟨_, storeObject_objects_eq st1 st' _ _ hObjInv1 hStep, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨ty, by
            rw [storeObject_objects_ne st1 st' _ k _ hs hObjInv1 hStep]
            exact (hLeg k ty).mpr hy, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases hs : k = caller.toObjId
        · subst hs
          rw [storeObject_objects_eq st1 st' _ _ hObjInv1 hStep] at hx; cases hx
          exact ⟨tcb, (hLeg _ tcb).mp hC, rfl, rfl, rfl⟩
        · rw [storeObject_objects_ne st1 st' _ k _ hs hObjInv1 hStep] at hx
          exact ⟨tx, (hLeg k tx).mp hx, rfl, rfl, rfl⟩

/-- WS-ZA ZA4.4: the frame cut writes no TCB, so `removeCallerReplyFrame`
keeps every TCB's IPC state and notification-queue links as the consume does. -/
theorem removeCallerReplyFrame_tcb_ntfnLinks
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    (∀ (k : SeLe4n.ObjId) (ty : TCB), st.objects[k]? = some (.tcb ty) →
      ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
        WaitRing.SameRingFields tx ty) ∧
    (∀ (k : SeLe4n.ObjId) (tx : TCB), st'.objects[k]? = some (.tcb tx) →
      ∃ ty, st.objects[k]? = some (.tcb ty) ∧ tx.ipcState = ty.ipcState ∧
        tx.waitPrevCode = ty.waitPrevCode ∧ tx.waitNextCode = ty.waitNextCode) := by
  rw [removeCallerReplyFrame_eq] at hStep
  obtain ⟨hF, hB⟩ := consumeCallerReply_tcb_ntfnLinks _ st' caller rid
    (cutReplyFrameOutOrSelf_preserves_objects_invExt st rid hObjInv) hStep
  refine ⟨fun k ty hy => hF k ty (cutReplyFrameOutOrSelf_tcb_eq st rid hObjInv k ty hy),
    fun k tx hx => ?_⟩
  obtain ⟨ty, hy, h⟩ := hB k tx hx
  exact ⟨ty, cutReplyFrameOutOrSelf_tcb_backward st rid hObjInv k ty hy, h⟩

/-- PR #827 #3 fold: `consumeCallerReply` preserves `waitRingsConsistent`
— notifications are untouched by the consume's two writes and every TCB keeps
the fields the queues read. -/
theorem consumeCallerReply_preserves_waitRingsConsistent
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hConsist : waitRingsConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.consumeCallerReply caller rid st = .ok ((), st')) :
    waitRingsConsistent st' := by
  have hNT := SystemState.consumeCallerReply_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  obtain ⟨hF, hB⟩ := consumeCallerReply_tcb_ntfnLinks st st' caller rid hObjInv hStep
  exact waitRingsConsistent_of_tcbLinkFrame hConsist
    (fun k o h hH => (hNT k o hH.ne_tcb hH.ne_reply).mp h)
    (fun k o h hH => (hNT k o hH.ne_tcb hH.ne_reply).mpr h) hF hB

theorem removeCallerReplyFrame_preserves_waitRingsConsistent
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hConsist : waitRingsConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    waitRingsConsistent st' := by
  have hNT := removeCallerReplyFrame_nonTcbNonReply_agree st st' caller rid hObjInv hStep
  obtain ⟨hF, hB⟩ := removeCallerReplyFrame_tcb_ntfnLinks st st' caller rid hObjInv hStep
  exact waitRingsConsistent_of_tcbLinkFrame hConsist
    (fun k o h hH => (hNT k o hH.ne_tcb hH.ne_reply).mp h)
    (fun k o h hH => (hNT k o hH.ne_tcb hH.ne_reply).mpr h) hF hB

/-- R3-C.2/M-19: endpointReply preserves waitRingsConsistent.
The target thread has `ipcState = .blockedOnReply`, so by
`waitRingsConsistent` it is not in any notification wait list.
`storeTcbIpcStateAndMessage` + `ensureRunnable` therefore do not affect
any notification waiter's TCB. -/
theorem endpointReply_preserves_waitRingsConsistent
    (st st' : SystemState)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (hConsist : waitRingsConsistent st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReply replier target msg st = .ok ((), st')) :
    waitRingsConsistent st' := by
  -- Unfold endpointReply and extract the storeTcbIpcStateAndMessage + ensureRunnable steps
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
    | blockedOnReply epId' =>
      simp only [hIpc] at hStep
      -- authorized = true
      cases hStore : storeTcbIpcStateAndMessage st target .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        -- The target is `.blockedOnReply`, so it is blocked on no notification.
        have hConsist1 := storeTcbIpcStateAndMessage_preserves_waitRingsConsistent
          st st1 target .ready (some msg) hConsist hObjInv hStore
          (fun t hT => by
            rw [lookupTcb_some_objects st target tcb hLookup] at hT; cases hT
            rw [hIpc]; rfl)
          rfl
        have hMid : waitRingsConsistent (ensureRunnable st1 target) :=
          waitRingsConsistent_of_objectsAgreeOffRunLinks
            (ensureRunnable_objectsAgreeOffRunLinks st1 target) hConsist1
        have hObjInvMid : (ensureRunnable st1 target).objects.invExt := by
          apply ensureRunnable_objects_invExt
          exact storeTcbIpcStateAndMessage_preserves_objects_invExt
            st st1 target .ready (some msg) hObjInv hStore
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO, Except.ok.injEq, Prod.mk.injEq, true_and] at hStep
          rw [← hStep]
          exact hMid
        | some rid =>
          simp only [hRO] at hStep
          have hRm := hStep
          exact removeCallerReplyFrame_preserves_waitRingsConsistent _ _ target rid
              hMid hObjInvMid hRm

-- ============================================================================
-- U4-K: Endpoint operation allPendingMessagesBounded preservation
-- ============================================================================

/-- U4-K: endpointSendDual preserves allPendingMessagesBounded.
Path A: PopHead + storeTcbIpcStateAndMessage(receiver, msg) + ensureRunnable.
Path B: Enqueue + storeTcbIpcStateAndMessage(sender, msg) + removeRunnable. -/
theorem endpointSendDual_preserves_allPendingMessagesBounded
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    allPendingMessagesBounded st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  have hMsgBounded := sendPayloadMessage_bounded st sender payload
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj =>
    simp only [hObj] at hStep
    cases obj with
    | tcb _ | cnode _ | vspaceRoot _ | notification _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp at hStep
    | endpoint ep =>
      cases hHead : ep.recvHead with
      | some rcvr =>
        simp only [hHead] at hStep
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping.  It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hPop] at hStep
          obtain ⟨receiver, headTcb, stPop⟩ := pair
          have hInv1 := endpointQueuePopHead_preserves_allPendingMessagesBounded
            endpointId true st stPop receiver headTcb hObjInv hPop hInv
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st stPop receiver headTcb hObjInv hPop
          cases hStore : storeTcbReceiveComplete stPop receiver (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact ensureRunnable_preserves_allPendingMessagesBounded st2 receiver
              (storeTcbReceiveComplete_preserves_allPendingMessagesBounded
                stPop st2 receiver _ (by intro m hm; cases hm; exact hMsgBounded)
                hObjInv1 hStore hInv1)
      | none =>
        simp only [hHead] at hStep
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hEnq] at hStep
        | ok st1 =>
          simp only [hEnq] at hStep
          have hInv1 := endpointQueueEnqueue_preserves_allPendingMessagesBounded
            endpointId false sender st st1 hObjInv hEnq hInv
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt
            endpointId false sender st st1 hObjInv hEnq
          cases hStore : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact allPendingMessagesBounded_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_allPendingMessagesBounded st2 sender
              (storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
                st1 st2 sender _ _ (by intro m hm; cases hm)
                hObjInv1 hStore hInv1)

/-- U4-K: endpointSendDual preserves badgeWellFormed.
All steps store TCBs or endpoints (not notifications, not CNodes). -/
theorem endpointSendDual_preserves_badgeWellFormed
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointSendDual endpointId sender payload st = .ok ((), st')) :
    badgeWellFormed st' := by
  unfold endpointSendDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj =>
    simp only [hObj] at hStep
    cases obj with
    | tcb _ | cnode _ | vspaceRoot _ | notification _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp at hStep
    | endpoint ep =>
      cases hHead : ep.recvHead with
      | some rcvr =>
        simp only [hHead] at hStep
        -- PR #873 round 17: the rendezvous arm resolves the sender before
        -- popping.  It never did, so a send naming a nonexistent thread
        -- delivered anyway and the receiver held a message attributed to it.
        cases hSnd : st.getTcb? sender with
        | none => simp [hSnd] at hStep
        | some _ =>
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hSnd, hPop] at hStep
        | ok pair =>
          simp only [hSnd, hPop] at hStep
          obtain ⟨receiver, headTcb, stPop⟩ := pair
          have hInv1 := endpointQueuePopHead_preserves_badgeWellFormed
            endpointId true st stPop receiver headTcb hObjInv hPop hInv
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st stPop receiver headTcb hObjInv hPop
          cases hStore : storeTcbReceiveComplete stPop receiver (some (sendPayloadMessage st sender payload)) with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact ensureRunnable_preserves_badgeWellFormed st2 receiver
              (storeTcbReceiveComplete_preserves_badgeWellFormed
                stPop st2 receiver _ hInv1 hObjInv1 hStore)
      | none =>
        simp only [hHead] at hStep
        cases hEnq : endpointQueueEnqueue endpointId false sender st with
        | error e => simp [hEnq] at hStep
        | ok st1 =>
          simp only [hEnq] at hStep
          have hInv1 := endpointQueueEnqueue_preserves_badgeWellFormed
            endpointId false sender st st1 hObjInv hEnq hInv
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt
            endpointId false sender st st1 hObjInv hEnq
          cases hStore : storeTcbIpcStateAndMessage st1 sender (.blockedOnSend endpointId) none with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact badgeWellFormed_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_badgeWellFormed st2 sender
              (storeTcbIpcStateAndMessage_preserves_badgeWellFormed
                st1 st2 sender _ _ hInv1 hObjInv1 hStore)

/-- U4-K: endpointReceiveDual preserves allPendingMessagesBounded.
Path A (sender waiting): PopHead + storeTcbIpcStateAndMessage(sender, none) +
  [ensureRunnable|id] + storeTcbPendingMessage(receiver, senderMsg).
  The senderMsg was bounded in the pre-state by the invariant.
Path B (no sender): Enqueue + storeTcbIpcState + removeRunnable. -/
theorem endpointReceiveDual_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (endpointId : SeLe4n.ObjId) (receiver senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState)
    (hInv : pendingMessagesSatisfy P st)
    -- WS-ZA ZA4.7: the delivered message is the one read out of the blocked
    -- sender's registers, so the property has to hold of that read.
    (hBSM : ∀ s t u, P (blockedSenderMessage s t u))
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    pendingMessagesSatisfy P st' := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj =>
    simp only [hObj] at hStep
    cases obj with
    | tcb _ | cnode _ | vspaceRoot _ | notification _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp at hStep
    | endpoint ep =>
      cases hHead : ep.sendHead with
      | some _ =>
        simp only [hHead] at hStep
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          obtain ⟨sender, senderTcb, stPop⟩ := pair
          have hInv1 := endpointQueuePopHead_preserves_pendingMessagesSatisfy
            endpointId false st stPop sender senderTcb hObjInv hPop hInv
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId false st stPop sender senderTcb hObjInv hPop
          -- WS-ZA ZA4.7: the delivered message is read out of the sender's registers.
          have hSenderMsgP : ∀ m, some (blockedSenderMessage stPop sender senderTcb) = some m → P m := by
            intro m hm; cases hm; exact hBSM _ _ _
          -- Now trace through the Call/Send path split
          split at hStep
          · -- Call path: storeTcbIpcStateAndMessage(sender, none) + reply-link + storeTcbIpcStateAndMessage(receiver, senderMsg)
            by_cases hLk :
              ((senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome) = true
            case neg =>
              -- A `Call` that links no reply: the caller is completed `Inactive`.
              rw [ite_eq_right hLk] at hStep
              cases hStore : storeTcbIpcStateAndMessage stPop sender .ready none with
              | error e => simp [hStore] at hStep
              | ok st2 =>
                simp only [hStore] at hStep
                have hInv2 := storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
                  stPop st2 sender _ _ (by intro m hm; cases hm) hObjInv1 hStore hInv1
                have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInv1 hStore
                have hInv3 := pendingMessagesSatisfy_of_readViewAgreement
                  (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall st2 sender true hObjInv2) hInv2
                have hObjInv3 := SystemState.updateTcb_preserves_objects_invExt st2 sender
                  ((TCB.inactiveAfterCall true)) hObjInv2
                cases hPend : storeTcbIpcStateAndMessage
                    (st2.updateTcb sender (TCB.inactiveAfterCall true)) receiver .ready
                    (some (blockedSenderMessage stPop sender senderTcb)) with
                | error e => simp [hPend] at hStep
                | ok st4 =>
                  simp [hPend] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  exact storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
                    _ st4 receiver .ready _ hSenderMsgP hObjInv3 hPend hInv3
            rw [ite_eq_left hLk] at hStep
            cases hStore : storeTcbIpcStateAndMessage stPop sender (.blockedOnReply endpointId) none with
            | error e => simp [hStore] at hStep
            | ok st2 =>
              simp only [hStore] at hStep
              have hInv2 := storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
                stPop st2 sender _ _ (by intro m hm; cases hm) hObjInv1 hStore hInv1
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInv1 hStore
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
                    linkCallerReply_preserves_objects_invExt st2 stLinked sender rid hObjInv2 hLink
                  have hInvLink := linkCallerReply_preserves_pendingMessagesSatisfy
                    st2 stLinked sender rid hObjInv2 hLink hInv2
                  -- AK1-D: atomic (.ready, senderMsg) receiver update
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready (some (blockedSenderMessage stPop sender senderTcb)) with
                  | error e => simp [hPend] at hStep
                  | ok st3 =>
                    simp [hPend] at hStep
                    obtain ⟨_, hEq⟩ := hStep; subst hEq
                    exact storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
                      stLinked st3 receiver .ready _ hSenderMsgP hObjInvLink hPend hInvLink
          · -- Send path: storeTcbIpcStateAndMessage(sender, none) + ensureRunnable + storeTcbPendingMessage(receiver, senderMsg)
            cases hStore : storeTcbIpcStateAndMessage stPop sender .ready none with
            | error e => simp [hStore] at hStep
            | ok st2 =>
              simp only [hStore] at hStep
              have hInv2 := storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
                stPop st2 sender _ _ (by intro m hm; cases hm) hObjInv1 hStore hInv1
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInv1 hStore
              have hInv3 := ensureRunnable_preserves_pendingMessagesSatisfy st2 sender hInv2
              have hObjInv3 : (ensureRunnable st2 sender).objects.invExt := by
                exact ensureRunnable_objects_invExt _ _ hObjInv2
              -- AK1-D: atomic (.ready, senderMsg) receiver update
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 sender) receiver .ready (some (blockedSenderMessage stPop sender senderTcb)) with
              | error e => simp [hPend] at hStep
              | ok st4 =>
                simp [hPend] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
                  _ st4 receiver .ready _ hSenderMsgP hObjInv3 hPend hInv3
      | none =>
        -- AI4-A: cleanupPreReceiveDonation before enqueue
        -- AK1-A (I-H01): Destructure checked variant, bridge to defensive form.
        simp only [hHead] at hStep
        cases hChecked : cleanupPreReceiveDonationChecked st receiver with
        | error _ => simp [hChecked] at hStep
        | ok stClean =>
          have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
            (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
          simp only [hChecked] at hStep
          rw [hBridge] at hStep
          have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hInvClean := cleanupPreReceiveDonation_preserves_pendingMessagesSatisfy st receiver hObjInv hInv
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hInv1 := endpointQueueEnqueue_preserves_pendingMessagesSatisfy
              endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq hInvClean
            have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt
              endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              -- PR #873 round 11: the block now clears `pendingMessage`, so the
              -- boundedness obligation on the stored message is vacuous.
              have hInv2 := storeTcbIpcStateAndMessage_preserves_pendingMessagesSatisfy
                st1 st2 receiver _ none (fun _ h => by cases h) hObjInv1 hIpc hInv1
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInv1 hIpc
              -- WS-SM SM6.D (#7.1 fold): server-first stash store on the blocked receiver.
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact removeRunnable_preserves_pendingMessagesSatisfy st2 receiver hInv2
              | some rTcb =>
                simp only [hGetR] at hStep
                -- WS-SM SM6.D (PR #827 review #6): the `.ok` outcome forces the stash guard
                -- true; strip it to recover the pre-guard store reduction.
                have hValid : st.replyStashValid replyId = true := by
                  cases hb : st.replyStashValid replyId with
                  | false => simp [hb] at hStep
                  | true => rfl
                rw [ite_eq_left hValid] at hStep
                cases hStash : storeObject receiver.toObjId
                    (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId })
                    (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => simp [hStash] at hStep
                | ok pStash =>
                  obtain ⟨_, stStashed⟩ := pStash
                  simp only [hStash, Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  have hTcbPre : st2.objects[receiver.toObjId]? = some (.tcb rTcb) :=
                    (SystemState.getTcb?_eq_some_iff st2 receiver rTcb).mp hGetR
                  have hObjInv2r := SystemState.recordReplyStasher_objects_invExt st2
                    (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2
                  -- The stash store leaves `pendingMessage` unchanged.
                  have hInv3 : pendingMessagesSatisfy P stStashed := by
                    intro t tcb' m hObjT hPend
                    by_cases hEqT : t.toObjId = receiver.toObjId
                    · rw [hEqT, storeObject_objects_eq _ stStashed receiver.toObjId _ hObjInv2r hStash] at hObjT
                      cases hObjT
                      exact hInv2 t rTcb m (by rw [hEqT]; exact hTcbPre) (by simpa using hPend)
                    · have hObjPre : st2.objects[t.toObjId]? = some (.tcb tcb') := by
                        rw [storeObject_objects_ne _ stStashed receiver.toObjId t.toObjId _ hEqT hObjInv2r hStash,
                          SystemState.recordReplyStasher_getElem?_tcb_iff _ _ _ hObjInv2] at hObjT
                        exact hObjT
                      exact hInv2 t tcb' m hObjPre hPend
                  exact removeRunnable_preserves_pendingMessagesSatisfy stStashed receiver hInv3

/-- U4-K: endpointReceiveDual preserves allPendingMessagesBounded — the boundedness
instance of the generic in-flight transport above. -/
theorem endpointReceiveDual_preserves_allPendingMessagesBounded
    (endpointId : SeLe4n.ObjId) (receiver senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    allPendingMessagesBounded st' :=
  endpointReceiveDual_preserves_pendingMessagesSatisfy endpointId receiver senderId replyId
    st st' hInv blockedSenderMessage_bounded hObjInv hStep

/-- U4-K: endpointReceiveDual preserves badgeWellFormed. -/
theorem endpointReceiveDual_preserves_badgeWellFormed
    (endpointId : SeLe4n.ObjId) (receiver senderId : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId)
    (st st' : SystemState)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReceiveDual endpointId receiver replyId st = .ok (senderId, st')) :
    badgeWellFormed st' := by
  unfold endpointReceiveDual SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj =>
    simp only [hObj] at hStep
    cases obj with
    | tcb _ | cnode _ | vspaceRoot _ | notification _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp at hStep
    | endpoint ep =>
      cases hHead : ep.sendHead with
      | some _ =>
        simp only [hHead] at hStep
        cases hPop : endpointQueuePopHead endpointId false st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          obtain ⟨sender, senderTcb, stPop⟩ := pair
          have hInv1 := endpointQueuePopHead_preserves_badgeWellFormed
            endpointId false st stPop sender senderTcb hObjInv hPop hInv
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId false st stPop sender senderTcb hObjInv hPop
          split at hStep
          · -- Call path
            by_cases hLk :
              ((senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome) = true
            case neg =>
              -- A `Call` that links no reply: the caller is completed `Inactive`.
              rw [ite_eq_right hLk] at hStep
              cases hStore : storeTcbIpcStateAndMessage stPop sender .ready none with
              | error e => simp [hStore] at hStep
              | ok st2 =>
                simp only [hStore] at hStep
                have hInv2 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
                  stPop st2 sender _ _ hInv1 hObjInv1 hStore
                have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInv1 hStore
                have hInv3 := badgeWellFormed_of_updateTcb_inactiveAfterCall sender true hObjInv2 hInv2
                have hObjInv3 := SystemState.updateTcb_preserves_objects_invExt st2 sender
                  ((TCB.inactiveAfterCall true)) hObjInv2
                cases hPend : storeTcbIpcStateAndMessage
                    (st2.updateTcb sender (TCB.inactiveAfterCall true)) receiver .ready
                    (some (blockedSenderMessage stPop sender senderTcb)) with
                | error e => simp [hPend] at hStep
                | ok st4 =>
                  simp [hPend] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  exact storeTcbIpcStateAndMessage_preserves_badgeWellFormed _ st4 receiver .ready _ hInv3 hObjInv3 hPend
            rw [ite_eq_left hLk] at hStep
            cases hStore : storeTcbIpcStateAndMessage stPop sender (.blockedOnReply endpointId) none with
            | error e => simp [hStore] at hStep
            | ok st2 =>
              simp only [hStore] at hStep
              have hInv2 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
                stPop st2 sender _ _ hInv1 hObjInv1 hStore
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInv1 hStore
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
                    linkCallerReply_preserves_objects_invExt st2 stLinked sender rid hObjInv2 hLink
                  have hInvLink := linkCallerReply_preserves_badgeWellFormed
                    st2 stLinked sender rid hInv2 hObjInv2 hLink
                  -- AK1-D: atomic (.ready, senderMsg) receiver update
                  cases hPend : storeTcbIpcStateAndMessage stLinked receiver .ready (some (blockedSenderMessage stPop sender senderTcb)) with
                  | error e => simp [hPend] at hStep
                  | ok st3 =>
                    simp [hPend] at hStep
                    obtain ⟨_, hEq⟩ := hStep; subst hEq
                    exact storeTcbIpcStateAndMessage_preserves_badgeWellFormed stLinked st3 receiver .ready _ hInvLink hObjInvLink hPend
          · -- Send path
            cases hStore : storeTcbIpcStateAndMessage stPop sender .ready none with
            | error e => simp [hStore] at hStep
            | ok st2 =>
              simp only [hStore] at hStep
              have hInv2 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
                stPop st2 sender _ _ hInv1 hObjInv1 hStore
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 sender _ _ hObjInv1 hStore
              have hInv3 := ensureRunnable_preserves_badgeWellFormed st2 sender hInv2
              have hObjInv3 : (ensureRunnable st2 sender).objects.invExt := by
                exact ensureRunnable_objects_invExt _ _ hObjInv2
              -- AK1-D: atomic (.ready, senderMsg) receiver update
              cases hPend : storeTcbIpcStateAndMessage (ensureRunnable st2 sender) receiver .ready (some (blockedSenderMessage stPop sender senderTcb)) with
              | error e => simp [hPend] at hStep
              | ok st4 =>
                simp [hPend] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact storeTcbIpcStateAndMessage_preserves_badgeWellFormed _ st4 receiver .ready _ hInv3 hObjInv3 hPend
      | none =>
        -- AI4-A: cleanupPreReceiveDonation before enqueue
        -- AK1-A (I-H01): Destructure checked variant, bridge to defensive form.
        simp only [hHead] at hStep
        cases hChecked : cleanupPreReceiveDonationChecked st receiver with
        | error _ => simp [hChecked] at hStep
        | ok stClean =>
          have hBridge : stClean = cleanupPreReceiveDonation st receiver :=
            (cleanupPreReceiveDonationChecked_ok_eq_cleanup st stClean receiver hChecked).symm
          simp only [hChecked] at hStep
          rw [hBridge] at hStep
          have hObjInvClean := cleanupPreReceiveDonation_preserves_objects_invExt st receiver hObjInv
          have hInvClean := cleanupPreReceiveDonation_preserves_badgeWellFormed st receiver hObjInv hInv
          cases hEnq : endpointQueueEnqueue endpointId true receiver (cleanupPreReceiveDonation st receiver) with
          | error e => simp [hEnq] at hStep
          | ok st1 =>
            simp only [hEnq] at hStep
            have hInv1 := endpointQueueEnqueue_preserves_badgeWellFormed
              endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq hInvClean
            have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt
              endpointId true receiver (cleanupPreReceiveDonation st receiver) st1 hObjInvClean hEnq
            cases hIpc : storeTcbIpcStateAndMessage st1 receiver (.blockedOnReceive endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st2 =>
              simp only [hIpc] at hStep
              have hInv2 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed st1 st2 receiver _ _ hInv1 hObjInv1 hIpc
              have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt st1 st2 receiver _ _ hObjInv1 hIpc
              -- WS-SM SM6.D (#7.1 fold): server-first stash store on the blocked receiver.
              cases hGetR : st2.getTcb? receiver with
              | none =>
                simp only [hGetR, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                exact removeRunnable_preserves_badgeWellFormed st2 receiver hInv2
              | some rTcb =>
                simp only [hGetR] at hStep
                -- WS-SM SM6.D (PR #827 review #6): the `.ok` outcome forces the stash guard
                -- true; strip it to recover the pre-guard store reduction.
                have hValid : st.replyStashValid replyId = true := by
                  cases hb : st.replyStashValid replyId with
                  | false => simp [hb] at hStep
                  | true => rfl
                rw [ite_eq_left hValid] at hStep
                cases hStash : storeObject receiver.toObjId
                    (.tcb { rTcb with pendingReceiveReplyCode := SeLe4n.ReplyId.linkCode replyId })
                    (st2.recordReplyStasher (SeLe4n.ReplyId.linkCode replyId) receiver) with
                | error e => simp [hStash] at hStep
                | ok pStash =>
                  obtain ⟨_, stStashed⟩ := pStash
                  simp only [hStash, Except.ok.injEq, Prod.mk.injEq] at hStep
                  obtain ⟨_, hEq⟩ := hStep; subst hEq
                  obtain ⟨hNtfn, hCap⟩ := hInv2
                  have hObjInv2r := SystemState.recordReplyStasher_objects_invExt st2
                    (SeLe4n.ReplyId.linkCode replyId) receiver hObjInv2
                  have hNtfnR := recordReplyStasher_of_store (code := SeLe4n.ReplyId.linkCode replyId)
                    (recv := receiver) hNtfn (fun _ _ _ _ hS =>
                      storeObject_nonNotification_preserves_notificationBadgesWellFormed
                        _ _ _ _ hNtfn hObjInv2 hS (fun ntfn h => by cases h))
                  have hCapR := recordReplyStasher_of_store (code := SeLe4n.ReplyId.linkCode replyId)
                    (recv := receiver) hCap (fun _ r _ hR hS =>
                      storeObject_preserves_capabilityBadgesWellFormed _ _ _ _ hCap hObjInv2 hS
                        (fun s c h => ⟨_, hR, by simp [KernelObject.slotCap] at h⟩))
                  exact removeRunnable_preserves_badgeWellFormed stStashed receiver
                    ⟨storeObject_nonNotification_preserves_notificationBadgesWellFormed
                       _ stStashed receiver.toObjId _ hNtfnR hObjInv2r hStash (fun ntfn h => by cases h),
                     storeObject_preserves_capabilityBadgesWellFormed
                       _ stStashed receiver.toObjId _ hCapR hObjInv2r hStash
                       (fun _ _ h => ⟨_, (SystemState.recordReplyStasher_getElem?_tcb_iff _ _ _ hObjInv2).mpr
                         ((SystemState.getTcb?_eq_some_iff _ _ _).mp hGetR), h⟩)⟩

/-- U4-K: endpointCall preserves allPendingMessagesBounded.
Path A: PopHead + storeTcbIpcStateAndMessage(receiver, msg) + ensureRunnable +
  storeTcbIpcState(caller) + removeRunnable.
Path B: Enqueue + storeTcbIpcStateAndMessage(caller, msg) + removeRunnable. -/
theorem endpointCall_preserves_allPendingMessagesBounded
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    allPendingMessagesBounded st' := by
  unfold endpointCall SystemState.getObject? at hStep
  have hMsgBounded := sendPayloadMessage_bounded st caller payload
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj =>
    simp only [hObj] at hStep
    cases obj with
    | tcb _ | cnode _ | vspaceRoot _ | notification _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp at hStep
    | endpoint ep =>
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
            obtain ⟨receiver, _tcb, stPop⟩ := pair
            have hInv1 := endpointQueuePopHead_preserves_allPendingMessagesBounded
              endpointId true st stPop receiver _tcb hObjInv hPop hInv
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
              endpointId true st stPop receiver _tcb hObjInv hPop
            cases hStore : storeTcbReceiveComplete stPop receiver (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hStore] at hStep
            | ok st2 =>
              simp only [hStore] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              have hObjInv2 := storeTcbReceiveComplete_preserves_objects_invExt stPop st2 receiver _ hObjInv1 hStore
              exact allPendingMessagesBounded_of_readViewAgreement
                (ipcReadViewAgreement.of_updateTcb_inactiveAfterCall _ caller payload.rewindsCaller
                  (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt st2 receiver hObjInv2)))
                (removeRunnable_preserves_allPendingMessagesBounded _ caller
                  (ensureRunnable_preserves_allPendingMessagesBounded st2 receiver
                    (storeTcbReceiveComplete_preserves_allPendingMessagesBounded stPop st2 receiver _
                      (by intro m hm; cases hm; exact hMsgBounded) hObjInv1 hStore hInv1)))
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          obtain ⟨receiver, _tcb, stPop⟩ := pair
          have hInv1 := endpointQueuePopHead_preserves_allPendingMessagesBounded
            endpointId true st stPop receiver _tcb hObjInv hPop hInv
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st stPop receiver _tcb hObjInv hPop
          cases hStore : storeTcbIpcStateAndMessage stPop receiver .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore] at hStep
            have hInv2 := storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
              stPop st2 receiver _ _ (by intro m hm; cases hm; exact hMsgBounded) hObjInv1 hStore hInv1
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 receiver _ _ hObjInv1 hStore
            have hInv3 := ensureRunnable_preserves_allPendingMessagesBounded st2 receiver hInv2
            have hObjInv3 : (ensureRunnable st2 receiver).objects.invExt := by
              exact ensureRunnable_objects_invExt _ _ hObjInv2
            -- AK1-C (I-M01): storeTcbIpcStateAndMessage atomically clears caller's pendingMessage
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 receiver) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hInvSt4 := storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
                  _ st4 caller _ none (fun _ h => by cases h) hObjInv3 hIpc hInv3
              have hObjInvSt4 := storeTcbIpcStateAndMessage_preserves_objects_invExt
                  _ st4 caller _ none hObjInv3 hIpc
              -- WS-SM SM6.D (#7.3 fold): thread the server-first reply link.
              cases hLink : SystemState.linkServerStashedReply caller receiver st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hInvSt5 := linkServerStashedReply_preserves_allPendingMessagesBounded
                  st4 st5 caller receiver hObjInvSt4 hLink hInvSt4
                exact removeRunnable_preserves_allPendingMessagesBounded st5 caller hInvSt5
      | none =>
        simp only [hHead] at hStep
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hEnq] at hStep
        | ok st1 =>
          simp only [hEnq] at hStep
          have hInv1 := endpointQueueEnqueue_preserves_allPendingMessagesBounded
            endpointId false caller st st1 hObjInv hEnq hInv
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt
            endpointId false caller st st1 hObjInv hEnq
          cases hStore : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact allPendingMessagesBounded_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_allPendingMessagesBounded st2 caller
              (storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
                st1 st2 caller _ _ (by intro m hm; cases hm)
                hObjInv1 hStore hInv1)

/-- U4-K: endpointCall preserves badgeWellFormed. -/
theorem endpointCall_preserves_badgeWellFormed
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId) (payload : SendPayload)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointCall endpointId caller payload st = .ok ((), st')) :
    badgeWellFormed st' := by
  unfold endpointCall SystemState.getObject? at hStep
  cases hObj : st.objects[endpointId]? with
  | none => simp [hObj] at hStep
  | some obj =>
    simp only [hObj] at hStep
    cases obj with
    | tcb _ | cnode _ | vspaceRoot _ | notification _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp at hStep
    | endpoint ep =>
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
            obtain ⟨receiver, _tcb, stPop⟩ := pair
            have hInv1 := endpointQueuePopHead_preserves_badgeWellFormed
              endpointId true st stPop receiver _tcb hObjInv hPop hInv
            have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
              endpointId true st stPop receiver _tcb hObjInv hPop
            cases hStore : storeTcbReceiveComplete stPop receiver (some (sendPayloadMessage st caller payload)) with
            | error e => simp [hStore] at hStep
            | ok st2 =>
              simp only [hStore] at hStep
              split at hStep
              · cases hStep
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              have hObjInv2 := storeTcbReceiveComplete_preserves_objects_invExt stPop st2 receiver _ hObjInv1 hStore
              exact badgeWellFormed_of_updateTcb_inactiveAfterCall caller payload.rewindsCaller
                (removeRunnable_objects_invExt _ caller (ensureRunnable_objects_invExt st2 receiver hObjInv2))
                (removeRunnable_preserves_badgeWellFormed _ caller
                  (ensureRunnable_preserves_badgeWellFormed st2 receiver
                    (storeTcbReceiveComplete_preserves_badgeWellFormed stPop st2 receiver _ hInv1 hObjInv1 hStore)))
        rw [ite_eq_left hLk] at hStep
        cases hPop : endpointQueuePopHead endpointId true st with
        | error e => simp [hPop] at hStep
        | ok pair =>
          simp only [hPop] at hStep
          obtain ⟨receiver, _tcb, stPop⟩ := pair
          have hInv1 := endpointQueuePopHead_preserves_badgeWellFormed
            endpointId true st stPop receiver _tcb hObjInv hPop hInv
          have hObjInv1 := endpointQueuePopHead_preserves_objects_invExt
            endpointId true st stPop receiver _tcb hObjInv hPop
          cases hStore : storeTcbIpcStateAndMessage stPop receiver .ready (some (sendPayloadMessage st caller payload)) with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore] at hStep
            have hInv2 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
              stPop st2 receiver _ _ hInv1 hObjInv1 hStore
            have hObjInv2 := storeTcbIpcStateAndMessage_preserves_objects_invExt stPop st2 receiver _ _ hObjInv1 hStore
            have hInv3 := ensureRunnable_preserves_badgeWellFormed st2 receiver hInv2
            have hObjInv3 : (ensureRunnable st2 receiver).objects.invExt := by
              exact ensureRunnable_objects_invExt _ _ hObjInv2
            -- AK1-C (I-M01): storeTcbIpcStateAndMessage atomically clears caller's pendingMessage
            cases hIpc : storeTcbIpcStateAndMessage (ensureRunnable st2 receiver) caller (.blockedOnReply endpointId) none with
            | error e => simp [hIpc] at hStep
            | ok st4 =>
              simp only [hIpc] at hStep
              have hInvSt4 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed _ st4 caller _ none hInv3 hObjInv3 hIpc
              have hObjInvSt4 := storeTcbIpcStateAndMessage_preserves_objects_invExt _ st4 caller _ none hObjInv3 hIpc
              -- WS-SM SM6.D (#7.3 fold): thread the server-first reply link.
              cases hLink : SystemState.linkServerStashedReply caller receiver st4 with
              | error e => simp [hLink] at hStep
              | ok pL =>
                obtain ⟨_, st5⟩ := pL
                simp only [hLink, Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, hEq⟩ := hStep; subst hEq
                have hInvSt5 := linkServerStashedReply_preserves_badgeWellFormed
                  st4 st5 caller receiver hInvSt4 hObjInvSt4 hLink
                exact removeRunnable_preserves_badgeWellFormed st5 caller hInvSt5
      | none =>
        simp only [hHead] at hStep
        cases hEnq : endpointQueueEnqueue endpointId false caller st with
        | error e => simp [hEnq] at hStep
        | ok st1 =>
          simp only [hEnq] at hStep
          have hInv1 := endpointQueueEnqueue_preserves_badgeWellFormed
            endpointId false caller st st1 hObjInv hEnq hInv
          have hObjInv1 := endpointQueueEnqueue_preserves_objects_invExt
            endpointId false caller st st1 hObjInv hEnq
          cases hStore : storeTcbIpcStateAndMessage st1 caller (.blockedOnCall endpointId) none with
          | error e => simp [hStore] at hStep
          | ok st2 =>
            simp only [hStore, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact badgeWellFormed_of_objectsAgreeOffRunLinks (recordSendCap_objectsAgreeOffRunLinks _ _ _ _ _) <| removeRunnable_preserves_badgeWellFormed st2 caller
              (storeTcbIpcStateAndMessage_preserves_badgeWellFormed
                st1 st2 caller _ _ hInv1 hObjInv1 hStore)

/-- U4-K: endpointReplyRecv preserves allPendingMessagesBounded.
Reply part: storeTcbIpcStateAndMessage(replyTarget, msg) + ensureRunnable.
Then delegates to endpointReceiveDual. -/
theorem endpointReplyRecv_preserves_allPendingMessagesBounded
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : allPendingMessagesBounded st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    allPendingMessagesBounded st' := by
  unfold endpointReplyRecv at hStep
  have hReg : ¬(maxMessageRegisters < msg.registers.size) := by intro h; simp [h] at hStep
  simp only [hReg, ↓reduceIte] at hStep
  have hMsgBounded : msg.bounded := by unfold IpcMessage.bounded; omega
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply _ =>
      simp only [hIpc] at hStep
      rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
      -- authorized = true
      cases hStore : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hInv1 := storeTcbIpcStateAndMessage_preserves_allPendingMessagesBounded
          st st1 replyTarget _ _ (by intro m hm; cases hm; exact hMsgBounded) hObjInv hStore hInv
        have hObjInv1 := storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 replyTarget _ _ hObjInv hStore
        have hInv2 := ensureRunnable_preserves_allPendingMessagesBounded st1 replyTarget hInv1
        have hObjInv2 : (ensureRunnable st1 replyTarget).objects.invExt := by
          exact ensureRunnable_objects_invExt _ _ hObjInv1
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO] at hStep
          cases hRecv : endpointReceiveDual endpointId receiver replyId ((ensureRunnable st1 replyTarget)) with
          | error e => simp [hRecv] at hStep
          | ok pair =>
            simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact endpointReceiveDual_preserves_allPendingMessagesBounded
              endpointId receiver pair.1 replyId _ _ (hInv2) (hObjInv2) hRecv
        | some rid =>
          simp only [hRO] at hStep
          cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable st1 replyTarget) with
          | error e => simp [hCons] at hStep
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons] at hStep
            have hInv3 := removeCallerReplyFrame_preserves_allPendingMessagesBounded _ _ replyTarget rid hObjInv2 hInv2 hCons
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInv2 hCons
            cases hRecv : endpointReceiveDual endpointId receiver replyId (st3) with
            | error e => simp [hRecv] at hStep
            | ok pair =>
              simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              exact endpointReceiveDual_preserves_allPendingMessagesBounded
                endpointId receiver pair.1 replyId _ _ (hInv3) (hObjInv3) hRecv

/-- U4-K: endpointReplyRecv preserves badgeWellFormed. -/
theorem endpointReplyRecv_preserves_badgeWellFormed
    (st st' : SystemState) (endpointId : SeLe4n.ObjId)
    (receiver replyTarget : SeLe4n.ThreadId) (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId)
    (hInv : badgeWellFormed st)
    (hObjInv : st.objects.invExt)
    (hStep : endpointReplyRecv endpointId receiver replyTarget msg replyId st = .ok ((), st')) :
    badgeWellFormed st' := by
  unfold endpointReplyRecv at hStep
  have hReg : ¬(maxMessageRegisters < msg.registers.size) := by intro h; simp [h] at hStep
  simp only [hReg, ↓reduceIte] at hStep
  cases hLookup : lookupTcb st replyTarget with
  | none => simp [hLookup] at hStep
  | some tcb =>
    simp only [hLookup] at hStep
    cases hIpc : tcb.ipcState with
    | ready | blockedOnSend _ | blockedOnReceive _ | blockedOnNotification _ | blockedOnCall _ => simp [hIpc] at hStep
    | blockedOnReply _ =>
      simp only [hIpc] at hStep
      rw [storeTcbIpcStateAndMessage_fromTcb_eq hLookup] at hStep
      -- authorized = true
      cases hStore : storeTcbIpcStateAndMessage st replyTarget .ready (some msg) with
      | error e => simp [hStore] at hStep
      | ok st1 =>
        simp only [hStore] at hStep
        have hInv1 := storeTcbIpcStateAndMessage_preserves_badgeWellFormed
          st st1 replyTarget _ _ hInv hObjInv hStore
        have hObjInv1 := storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 replyTarget _ _ hObjInv hStore
        have hInv2 := ensureRunnable_preserves_badgeWellFormed st1 replyTarget hInv1
        have hObjInv2 : (ensureRunnable st1 replyTarget).objects.invExt := by
          exact ensureRunnable_objects_invExt _ _ hObjInv1
        -- PR #827 #3 fold: peel the atomic consume (no-op when unlinked).
        cases hRO : tcb.replyObject with
        | none =>
          simp only [hRO] at hStep
          cases hRecv : endpointReceiveDual endpointId receiver replyId ((ensureRunnable st1 replyTarget)) with
          | error e => simp [hRecv] at hStep
          | ok pair =>
            simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
            obtain ⟨_, hEq⟩ := hStep; subst hEq
            exact endpointReceiveDual_preserves_badgeWellFormed
              endpointId receiver pair.1 replyId _ _ (hInv2) (hObjInv2) hRecv
        | some rid =>
          simp only [hRO] at hStep
          cases hCons : removeCallerReplyFrame replyTarget rid (ensureRunnable st1 replyTarget) with
          | error e => simp [hCons] at hStep
          | ok p3 =>
            obtain ⟨⟨⟩, st3⟩ := p3
            simp only [hCons] at hStep
            have hInv3 := removeCallerReplyFrame_preserves_badgeWellFormed _ _ replyTarget rid hObjInv2 hInv2 hCons
            have hObjInv3 := removeCallerReplyFrame_preserves_objects_invExt _ _ replyTarget rid hObjInv2 hCons
            cases hRecv : endpointReceiveDual endpointId receiver replyId (st3) with
            | error e => simp [hRecv] at hStep
            | ok pair =>
              simp only [hRecv, Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, hEq⟩ := hStep; subst hEq
              exact endpointReceiveDual_preserves_badgeWellFormed
                endpointId receiver pair.1 replyId _ _ (hInv3) (hObjInv3) hRecv

end SeLe4n.Kernel
