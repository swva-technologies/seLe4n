/-
Copyright (c) 2026 seLe4n contributors. All rights reserved.
Released under GPL-3.0-or-later license as described in the file LICENSE.
-/
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Readiness

/-!
# Notification, reply and reply-receive keep the run-queue link agreement

WS-ZA ZA4.5 part 2.  The notification signal and the ordinary reply are
`RunQueueStage`s: each wakes a blocked thread through the stages
`IPC.Invariant.RunQueueAgreement` proves.  The notification wait, the fault reply
and the reply-receive are kernel entries (`SystemState.RunQueueEntryStage`): the
wait blocks core `c`'s current thread and deschedules it, the abandon deschedules
the faulted thread where it is placed before it marks it inactive, and the
reply-receive's receive may block its caller.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Model.SystemState (RunQueueStage)

macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_ (storeTcbIpcState_runQueueStage (by with_reducible assumption) rfl))
macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_ (storeTcbQueueLinks_runQueueStage (by with_reducible assumption)))

macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_ (endpointQueueRemoveStep_runQueueStage (by with_reducible assumption)))

/-- A notification stored over a notification. -/
theorem storeObject_notificationOver_runQueueStage {st st' : SystemState} {k : SeLe4n.ObjId}
    {n n' : Notification} (hOld : st.getNotification? k = some n)
    (hS : storeObject k (.notification n') st = .ok ((), st'))
    (hC : n'.schedContextCode = n.schedContextCode := by first | rfl | simp_all) : RunQueueStage st st' :=
  RunQueueStage.storeObject hS (fun c => by
    rw [(SystemState.getNotification?_eq_some_iff st k n).mp hOld]; rfl)
    (SystemState.objStateMono_nonTcb
      (by rw [(SystemState.getNotification?_eq_some_iff st k n).mp hOld]; rfl) rfl)
    (fun c => by rw [(SystemState.getNotification?_eq_some_iff st k n).mp hOld]; rfl)
    (by rw [(SystemState.getNotification?_eq_some_iff st k n).mp hOld]; rfl)
    (by rw [(SystemState.getNotification?_eq_some_iff st k n).mp hOld]; rfl)
    (by rw [(SystemState.getNotification?_eq_some_iff st k n).mp hOld]
        simp only [objNotificationLinkCodes, hC])

macro_rules | `(tactic| run_queue_stage_step) => `(tactic|
  refine RunQueueStage.trans ?_
    (storeObject_notificationOver_runQueueStage (by with_reducible assumption)
      (by with_reducible assumption)))

/-- A join keeps the run-queue agreement when it writes no queued thread
(`hK`: WS-WQ WQ3.3, the run links share the pair it writes). -/
theorem linkNtfnWaiter_runQueueStage {st st' : SystemState} {w : SeLe4n.ThreadId}
    {headCode : UInt32} (h : linkNtfnWaiter st w headCode = st')
    (hK : st.objects.invExt → st.runQueueRefined → ∀ (k : SeLe4n.ObjId) (t0 : TCB),
      st.objects[k]? = some (.tcb t0) → t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores →
      (linkNtfnWaiter st w headCode).objects[k]? = st.objects[k]?) :
    RunQueueStage st st' := by
  subst h
  exact runQueueStage_of_ntfnLinksRewritten (linkNtfnWaiter_linksRewritten st w headCode) hK

/-- WS-WQ WQ3.3: detaching a notification's first waiter leaves every queued
thread as it was: it writes members of the notification's ring alone. -/
theorem detachNtfnHead_queuedKept {st : SystemState} (hRings : waitRingsConsistent st)
    {nid : SeLe4n.ObjId} {ntfn : Notification}
    (hN : st.getNotification? nid = some ntfn) {w : SeLe4n.ThreadId}
    (hH : ntfn.waitHead = some w) (k : SeLe4n.ObjId) (t0 : TCB)
    (h0 : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    (detachNtfnHead st w).objects[k]? = st.objects[k]? := by
  have hNo := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
  obtain ⟨q, hq⟩ := hRings.holderRing hNo trivial
  have hq' : waitRing st nid ntfn.waitHeadCode q := hq
  have hm := hq'.waitHead_mem hH
  have hc : ntfn.waitHeadCode = w.word := by
    have := congrArg SeLe4n.ThreadId.linkCode hH
    rw [Notification.linkCode_waitHead] at this
    simpa [SeLe4n.ThreadId.linkCode] using this
  rw [hc] at hq'
  exact hRings.removeLinks_get_queued_of_members hq' hm
    (fun _ _ ty hy => ⟨ty, hy, WaitRing.SameRingFields.refl ty⟩) h0 hQ

/-- The detach of a notification's first waiter keeps the run-queue agreement. -/
theorem detachNtfnHead_runQueueStage {st : SystemState} (hRings : waitRingsConsistent st)
    {nid : SeLe4n.ObjId} {ntfn : Notification}
    (hN : st.getNotification? nid = some ntfn) {w : SeLe4n.ThreadId}
    (hH : ntfn.waitHead = some w) : RunQueueStage st (detachNtfnHead st w) :=
  runQueueStage_of_ntfnLinksRewritten (detachNtfnHead_linksRewritten st w)
    fun _ _ => detachNtfnHead_queuedKept hRings hN hH

/-- The bound thread a signal delivers to is current nowhere: it is blocked in
a receive. -/
theorem blockedCurrentNowhere.boundTarget {st : SystemState}
    (h : blockedCurrentNowhere st) {nid : SeLe4n.ObjId} {t : SeLe4n.ThreadId} {e : SeLe4n.ObjId}
    (hB : boundDeliveryTarget? st nid = some (t, e)) : st.currentNowhere t :=
  let ⟨_, hT, hS⟩ := boundDeliveryTarget?_some st nid t e hB
  h.blockedOnReceive hT hS

macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  exact notificationHeadsWakeable.head (by assumption) (by assumption) (by assumption))
macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  refine SystemState.currentNowhere.of_scheduler_eq
    (endpointQueueRemoveStep_scheduler_eq _ _ _ _ _ (by with_reducible assumption)) ?_)
macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  exact blockedCurrentNowhere.boundTarget (by assumption) (by assumption))

/-- The bound thread a signal delivers to is blocked in a receive. -/
theorem boundTarget_blockedAt {st : SystemState} {nid : SeLe4n.ObjId} {t : SeLe4n.ThreadId}
    {e : SeLe4n.ObjId} (hB : boundDeliveryTarget? st nid = some (t, e)) : blockedAt st t :=
  let ⟨tcb, hT, hS⟩ := boundDeliveryTarget?_some st nid t e hB
  ⟨tcb, hT, by rw [hS]; exact fun h => by cases h⟩
macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  refine SystemState.currentNowhere.of_scheduler_eq (detachNtfnHead_scheduler _ _) ?_)
macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  refine SystemState.currentNowhere.of_scheduler_eq
    (storeTcbSignalWoken_scheduler_eq _ _ _ _ (by with_reducible assumption)) ?_)
macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  refine SystemState.currentNowhere.of_scheduler_eq
    (storeTcbSignalBoundWoken_scheduler_eq _ _ _ _ (by with_reducible assumption)) ?_)

/-- The signal: the waiter it wakes is the notification's head, which
`hHeads` says is blocked and current nowhere. -/
theorem notificationSignalOnCore_runQueueStage (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (c : Concurrency.CoreId) (st : SystemState)
    (hHeads : notificationHeadsWakeable st) (hRings : waitRingsConsistent st) :
    RunQueueStage st (notificationSignalOnCore notificationId badge c st).1 := by
  unfold notificationSignalOnCore
  split
  · rename_i ntfn hN
    split
    · rename_i w hH
      dsimp only
      split
      · exact RunQueueStage.refl _
      · rename_i st1 hS
        split
        · exact RunQueueStage.refl _
        · rename_i st2 hT
          refine (((detachNtfnHead_runQueueStage hRings hN hH).trans
            (storeObject_notificationOver_runQueueStage
              (by rw [detachNtfnHead_getNotification?]; exact hN) hS)).trans
            (storeTcbSignalWoken_runQueueStage hT)).then_wake c ?_
            (notificationHeadsWakeable.blocked hHeads hN hH)
          run_queue_current_nowhere
    · repeat' (first | split | dsimp only)
      all_goals first
        | exact RunQueueStage.refl _
        | exact storeObject_notificationOver_runQueueStage hN (by assumption)
  · split <;> exact RunQueueStage.refl _

/-- WS-WQ WQ3.3: the bound thread a signal delivers to waits on the endpoint
it receives on, so through that endpoint's ring. -/
theorem boundDeliveryTarget?_ringWait {st : SystemState} {nid : SeLe4n.ObjId}
    {t : SeLe4n.ThreadId} {e : SeLe4n.ObjId} (h : boundDeliveryTarget? st nid = some (t, e)) :
    ∀ x, st.objects[t.toObjId]? = some (.tcb x) → x.ipcState.ringWait? = some e := by
  intro x hx
  obtain ⟨tcb, hT, hS⟩ := boundDeliveryTarget?_some st nid t e h
  rw [(SystemState.getTcb?_eq_some_iff st t tcb).mp hT] at hx; cases hx
  rw [hS]; rfl

/-- The signal to a bound thread blocked in a receive, or the plain signal. -/
theorem notificationSignalBoundOnCore_runQueueStage (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (c : Concurrency.CoreId) (st : SystemState)
    (hHeads : notificationHeadsWakeable st) (hBlk : blockedCurrentNowhere st)
    (hRings : waitRingsConsistent st) :
    RunQueueStage st (notificationSignalBoundOnCore notificationId badge c st).1 := by
  unfold notificationSignalBoundOnCore
  repeat' (first | split | dsimp only)
  all_goals first
    | exact RunQueueStage.refl _
    | exact notificationSignalOnCore_runQueueStage _ _ _ _ hHeads hRings
    | (refine ((endpointQueueRemoveStep_runQueueStage (by assumption) hRings
         (boundDeliveryTarget?_ringWait (by assumption))).trans
         (storeTcbSignalBoundWoken_runQueueStage (by assumption))).then_wake _ ?_
         (boundTarget_blockedAt (by assumption))
       run_queue_current_nowhere; done)

/-- The reply-frame cut rewrites Reply objects only. -/
theorem cutReplyFrameOutOrSelf_runQueueStage (st : SystemState) (rid : SeLe4n.ReplyId) :
    RunQueueStage st (cutReplyFrameOutOrSelf st rid) := by
  rcases cutReplyFrameOutOrSelf_cases st rid with h | h
  · rw [h]; exact RunQueueStage.refl _
  · refine RunQueueStage.of_slots (fun hInv =>
      ⟨cutReplyFrameOut_preserves_objects_invExt hInv h, fun oid c => ?_, fun oid => ?_,
       cutReplyFrameOut_scheduler_eq h⟩) (fun hInv oid c => ?_) (fun hInv oid => ?_) (fun hInv oid => ?_)
      (fun hInv oid => ?_) (by rw [cutReplyFrameOut_machine_eq h])
    · rcases cutReplyFrameOut_objects_rewrite hInv h oid with e | ⟨_, _, h1, h2, _⟩
      · rw [e]
      · rw [h1, h2]; rfl
    · rcases cutReplyFrameOut_objects_rewrite hInv h oid with e | ⟨_, _, h1, h2, _⟩
      · exact SystemState.slotStateMono.of_eq e
      · exact SystemState.slotStateMono.of_obj h2
          (SystemState.objStateMono_nonTcb (by rw [h1]; rfl) rfl)
    · rcases cutReplyFrameOut_objects_rewrite hInv h oid with e | ⟨_, _, h1, h2, _⟩
      · rw [e]
      · rw [h1, h2]; rfl
    · rcases cutReplyFrameOut_objects_rewrite hInv h oid with e | ⟨_, _, h1, h2, _⟩
      · rw [e]
      · rw [h1, h2]; rfl
    · rcases cutReplyFrameOut_objects_rewrite hInv h oid with e | ⟨_, _, h1, h2, _⟩
      · rw [e]
      · rw [h1, h2]; rfl
    · rcases cutReplyFrameOut_objects_rewrite hInv h oid with e | ⟨_, _, h1, h2, _⟩
      · rw [e]
      · rw [h1, h2]; rfl

theorem removeCallerReplyFrame_runQueueStage {caller : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}
    {st st' : SystemState} (h : removeCallerReplyFrame caller rid st = .ok ((), st')) :
    RunQueueStage st st' :=
  (cutReplyFrameOutOrSelf_runQueueStage st rid).trans (consumeCallerReply_runQueueStage h)

/-- A state write from a TCB record read from the same state. -/
theorem storeTcbIpcStateAndMessage_fromTcb_runQueueStage {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {s : ThreadIpcState} {m : Option IpcMessage}
    (hT : lookupTcb st tid = some tcb)
    (h : storeTcbIpcStateAndMessage_fromTcb st tid tcb s m = .ok st') (hs : s = .ready) :
    RunQueueStage st st' := by
  subst hs
  unfold storeTcbIpcStateAndMessage_fromTcb at h
  split at h
  · cases h
  · rename_i hS; cases h
    exact RunQueueStage.storeObject_tcb hS (lookupTcb_some_objects _ _ _ hT) (fun _ => rfl)

theorem storeTcbIpcStateAndMessage_fromTcb_scheduler_eq {st st' : SystemState}
    {tid : SeLe4n.ThreadId} {tcb : TCB} {s : ThreadIpcState} {m : Option IpcMessage}
    (h : storeTcbIpcStateAndMessage_fromTcb st tid tcb s m = .ok st') :
    st'.scheduler = st.scheduler := by
  unfold storeTcbIpcStateAndMessage_fromTcb at h
  split at h
  · cases h
  · rename_i hS; cases h; exact storeObject_scheduler_eq _ _ _ _ hS

/-- WS-WQ WQ3.3: **the wait's link moves no queued thread**: it writes only
members of the notification's ring, which the block's stores leave as the
entry state held them, and the waiter, which is on no run queue. -/
theorem notificationWait_link_keepsQueued {st st1 st2 : SystemState}
    {notificationId : SeLe4n.ObjId} {ntfn n' : Notification} {waiter : SeLe4n.ThreadId}
    {tcb : TCB} {s : ThreadIpcState} {m : Option IpcMessage} {headCode : UInt32}
    (hN : st.getNotification? notificationId = some ntfn)
    (hT : lookupTcb st waiter = some tcb)
    (hS1 : storeObject notificationId (.notification n') st = .ok ((), st1))
    (hS2 : storeTcbIpcStateAndMessage_fromTcb st1 waiter tcb s m = .ok st2)
    (hHd : headCode = ntfn.waitHeadCode) (hRings : waitRingsConsistent st)
    (hU : SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode) (hInv : st.objects.invExt) :
    st2.objects.invExt → st2.runQueueRefined → ∀ (k : SeLe4n.ObjId) (t0 : TCB),
      st2.objects[k]? = some (.tcb t0) → t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores →
      (linkNtfnWaiter st2 waiter headCode).objects[k]? = st2.objects[k]? := by
  intro _ _ k t0 h0 hQ
  · have hNo := (SystemState.getNotification?_eq_some_iff st notificationId ntfn).mp hN
    have hTo := lookupTcb_some_objects st waiter tcb hT
    have hInv1 : st1.objects.invExt := storeObject_preserves_objects_invExt' st _ _ _ hInv hS1
    unfold storeTcbIpcStateAndMessage_fromTcb at hS2
    split at hS2
    · cases hS2
    rename_i hS; cases hS2
    have hW2 := storeObject_objects_eq st1 _ _ _ hInv1 hS
    have hOff : ∀ j : SeLe4n.ObjId, j ≠ waiter.toObjId → (∃ y, st.objects[j]? = some (.tcb y)) →
        st2.objects[j]? = st.objects[j]? := fun j hj ⟨y, hy⟩ => by
      have hjn : j ≠ notificationId := fun e => by rw [e, hNo] at hy; cases hy
      rw [storeObject_objects_ne st1 _ _ _ _ hj hInv1 hS,
        storeObject_objects_ne st _ _ _ _ hjn hInv hS1]
    have hkw : k ≠ waiter.toObjId := fun e => by
      subst e; rw [hW2] at h0; cases h0
      exact absurd hQ (Nat.not_lt.mpr hU)
    have h1 : st1.objects[k]? = some (.tcb t0) := by
      rw [← storeObject_objects_ne st1 _ _ _ _ hkw hInv1 hS]; exact h0
    have hkn : k ≠ notificationId := fun e => by
      rw [e, storeObject_objects_eq st _ _ _ hInv hS1] at h1; cases h1
    have hk0 : st.objects[k]? = some (.tcb t0) := by
      rw [← storeObject_objects_ne st _ _ _ _ hkn hInv hS1]; exact h1
    obtain ⟨q, hq⟩ := hRings.holderRing hNo trivial
    have hM : ∀ x ∈ q, ∀ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
        ∃ tx, st2.objects[WaitRing.keyOf x]? = some (.tcb tx) ∧ WaitRing.SameRingFields tx ty := by
      intro x _ ty hy
      by_cases hx : WaitRing.keyOf x = waiter.toObjId
      · rw [hx, hTo] at hy; cases hy
        rw [hx]; exact ⟨_, hW2, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨ty, (hOff _ hx ⟨ty, hy⟩).trans hy, WaitRing.SameRingFields.refl ty⟩
    have hkt : k.word ≠ waiter.word := fun e => hkw (by cases k; cases waiter; cases e; rfl)
    subst hHd
    exact hRings.insertLinks_get_queued_of_members hq waiter.word hM hk0 hQ hkt

/-- **The wait's block**: the notification store, the waiter's block write from
the TCB read before it (the store wrote the notification's own slot), its link
onto the waiter list, then its deschedule — core `c`'s current thread blocked
and descheduled. -/
theorem notificationWait_block_runQueueEntryStage {st st1 st2 : SystemState}
    {notificationId : SeLe4n.ObjId} {ntfn n' : Notification} {waiter : SeLe4n.ThreadId}
    {tcb : TCB} {s : ThreadIpcState} {m : Option IpcMessage} {headCode : UInt32}
    {c : Concurrency.CoreId}
    (hN : st.getNotification? notificationId = some ntfn)
    (hT : lookupTcb st waiter = some tcb)
    (hS1 : storeObject notificationId (.notification n') st = .ok ((), st1))
    (hCode : n'.schedContextCode = ntfn.schedContextCode)
    (hS2 : storeTcbIpcStateAndMessage_fromTcb st1 waiter tcb s m = .ok st2)
    (hCur : st.scheduler.currentOnCore c = some waiter) (hNI : isIdleThreadId waiter = false)
    (hHd : headCode = ntfn.waitHeadCode) (hRings : waitRingsConsistent st)
    (hU : SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode) :
    SystemState.RunQueueEntryStage st
      (removeRunnableOnCore (linkNtfnWaiter st2 waiter headCode) waiter c) := by
  refine SystemState.RunQueueEntryStage.of_invExt fun hInv => ?_
  have hC1 : st1.scheduler.currentOnCore c = some waiter :=
    currentOnCore_of_scheduler_eq (storeObject_scheduler_eq _ _ _ _ hS1) hCur
  have hC2 : st2.scheduler.currentOnCore c = some waiter :=
    currentOnCore_of_scheduler_eq (storeTcbIpcStateAndMessage_fromTcb_scheduler_eq hS2) hC1
  have hC3 : (linkNtfnWaiter st2 waiter headCode).scheduler.currentOnCore c = some waiter := hC2
  have w : SystemState.RunQueueWindowStage (.block c) st st2 :=
    SystemState.RunQueueWindowStage.of_invExt fun hInv => by
      have hNo := (SystemState.getNotification?_eq_some_iff st notificationId ntfn).mp hN
      have hTo := lookupTcb_some_objects st waiter tcb hT
      have hNe : waiter.toObjId ≠ notificationId := by
        intro hEq; rw [hEq, hNo] at hTo; cases hTo
      have hT1 : st1.objects[waiter.toObjId]? = some (.tcb tcb) := by
        rw [storeObject_objects_ne _ _ _ _ _ hNe hInv hS1, hTo]
      unfold storeTcbIpcStateAndMessage_fromTcb at hS2
      split at hS2
      · cases hS2
      · rename_i hS; cases hS2
        exact ((storeObject_notificationOver_runQueueStage hN hS1 hCode).window _).trans
          (SystemState.RunQueueWindowStage.storeObject_block hS
            ((SystemState.getTcb?_eq_some_iff st1 waiter tcb).mpr hT1) (fun _ => rfl) rfl hC1 hNI)
  have hK := notificationWait_link_keepsQueued hN hT hS1 hS2 hHd hRings hU hInv
  exact (w.trans ((linkNtfnWaiter_runQueueStage rfl hK).window _)).dispatch
    (SystemState.RunQueueDispatchStage.descheduleCurrent _ c waiter hC3)

/-- The wait of core `c`'s current thread: a pending badge is taken with a
`.ready` mark; otherwise the waiter blocks. -/
theorem notificationWaitOnCore_runQueueEntryStage (notificationId : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) (c : Concurrency.CoreId) (st : SystemState)
    (hCur : st.scheduler.currentOnCore c = some waiter) (hNI : isIdleThreadId waiter = false)
    (hRings : waitRingsConsistent st)
    (hU : ∀ x : TCB, st.objects[waiter.toObjId]? = some (.tcb x) →
      SeLe4n.Kernel.Concurrency.numCores ≤ x.runCoreCode) :
    SystemState.RunQueueEntryStage st (notificationWaitOnCore notificationId waiter c st).1 := by
  unfold notificationWaitOnCore
  repeat' (first | split | dsimp only)
  all_goals first
    | exact (RunQueueStage.refl _).entry
    | exact ((storeObject_notificationOver_runQueueStage (by assumption) (by assumption)).trans
         (storeTcbIpcState_runQueueStage (by assumption) rfl)).entry
    | exact notificationWait_block_runQueueEntryStage (by assumption) (by assumption)
         (by assumption) (by first | rfl | simp_all) (by assumption) hCur hNI rfl hRings
         (hU _ (lookupTcb_some_objects _ _ _ (by assumption)))

/-- A wait that takes a pending badge links nothing and unlinks nothing: the
notification's store and the waiter's `.ready` mark, whichever core it runs on
and whoever is current there (the reply-receive's receive leg, run after its
reply leg has answered the caller). -/
theorem notificationWaitOnCore_consumed_runQueueStage {notificationId : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {c : Concurrency.CoreId} {st st' : SystemState}
    {badge : SeLe4n.Badge}
    (h : notificationWaitOnCore notificationId waiter c st = (st', .ok (some badge))) :
    RunQueueStage st st' := by
  unfold notificationWaitOnCore at h
  repeat' (first | split at h | dsimp only at h)
  all_goals first | (cases h; done) | skip
  all_goals
    cases h
    exact (storeObject_notificationOver_runQueueStage (by assumption) (by assumption)).trans
      (storeTcbIpcState_runQueueStage (by assumption) rfl)

macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  refine SystemState.currentNowhere.of_scheduler_eq
    (storeTcbIpcStateAndMessage_fromTcb_scheduler_eq (by with_reducible assumption)) ?_)
macro_rules | `(tactic| run_queue_current_nowhere_step) => `(tactic|
  exact blockedCurrentNowhere.blockedOnReply (by assumption) (by assumption) (by assumption))

/-- A thread blocked on a reply is blocked. -/
theorem blockedAt_of_blockedOnReply {st : SystemState} {t : SeLe4n.ThreadId} {tcb : TCB}
    {e : SeLe4n.ObjId} (hT : lookupTcb st t = some tcb)
    (hS : tcb.ipcState = .blockedOnReply e) : blockedAt st t :=
  ⟨tcb, getTcb?_of_lookupTcb st t tcb hT, by rw [hS]; exact fun h => by cases h⟩

/-- The reply: the thread it wakes is blocked on the reply, which `hBlk` says is
current nowhere. -/
theorem endpointReplyOnCore_runQueueStage (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (c : Concurrency.CoreId) (st : SystemState) (hBlk : blockedCurrentNowhere st) :
    RunQueueStage st (endpointReplyOnCore replier target msg c st).1 := by
  unfold endpointReplyOnCore
  repeat' (first | split | dsimp only)
  all_goals first
    | exact RunQueueStage.refl _
    | (first
        | (refine (storeTcbIpcStateAndMessage_fromTcb_runQueueStage (by assumption)
              (by assumption) rfl).then_wake _ ?_
              (blockedAt_of_blockedOnReply (by assumption) (by assumption))
           run_queue_current_nowhere; done)
        | (refine ((storeTcbIpcStateAndMessage_fromTcb_runQueueStage (by assumption)
            (by assumption) rfl).then_wake _ ?_
              (blockedAt_of_blockedOnReply (by assumption) (by assumption))).trans
            (removeCallerReplyFrame_runQueueStage (by assumption))
           run_queue_current_nowhere; done))

theorem applyReplyDonationOnCore_runQueueStage {st st' : SystemState} {rid : SeLe4n.ReplyId}
    {targetV : SeLe4n.ValidThreadId} {ownerHome : Concurrency.CoreId} {keep : Bool}
    {c : Concurrency.CoreId}
    (h : applyReplyDonationOnCore st rid targetV ownerHome keep c = .ok st') :
    RunQueueStage st st' := by
  unfold applyReplyDonationOnCore at h
  dsimp only at h
  split at h
  · exact popUnheldReplyHead_runQueueStage h
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | exact keepDonatedSchedContextResolved_runQueueStage h
    | (cases h; exact RunQueueStage.refl _)
    | (cases h; done)
    | (cases h
       rename_i hRet
       exact (SchedContextOps.settleReturnedContext_runQueueStage
         (returnDonatedSchedContextResolved_runQueueFrameStage hRet)
         (fun S hs hI hS _ => returnDonatedSchedContextResolved_wellFormed hI hRet hs hS)).trans
         (descheduleReturnedHolder_induct (fun a b => RunQueueStage a b) _ _ _ _
           (RunQueueStage.refl _) (descheduleAt_runQueueStage _ _ _)))

theorem endpointReplyCrossCoreDispatch_runQueueStage (replier target : SeLe4n.ThreadId)
    (msg : IpcMessage) (c : Concurrency.CoreId) (st : SystemState)
    (hBlk : blockedCurrentNowhere st) (keep : Bool := false) :
    RunQueueStage st (endpointReplyCrossCoreDispatch replier target msg c st keep).1 := by
  have hE := endpointReplyOnCore_runQueueStage replier target msg c st hBlk
  unfold endpointReplyCrossCoreDispatch
  generalize endpointReplyOnCore replier target msg c st = p at hE ⊢
  obtain ⟨st1, r⟩ := p
  dsimp only at hE
  cases r <;> dsimp only
  · exact RunQueueStage.refl _
  repeat' (first | split | dsimp only)
  all_goals first
    | exact RunQueueStage.refl _
    | exact hE
    | exact hE
    | exact (hE.trans (applyReplyDonationOnCore_runQueueStage (by assumption)))
    | exact hE.trans (applyReplyDonationOnCore_runQueueStage (by assumption))

theorem endpointReplyCrossCoreDispatchChecked_runQueueStage (ctx : LabelingContext)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage) (c : Concurrency.CoreId)
    (st : SystemState) (hBlk : blockedCurrentNowhere st) (keep : Bool := false) :
    RunQueueStage st (endpointReplyCrossCoreDispatchChecked ctx replier target msg c st keep).1 := by
  unfold endpointReplyCrossCoreDispatchChecked
  split
  · exact endpointReplyCrossCoreDispatch_runQueueStage _ _ _ _ _ hBlk keep
  · exact RunQueueStage.refl _

/-- A reply dispatch that succeeds ran a reply that succeeded. -/
theorem endpointReplyCrossCoreDispatch_ok_reply {replier target : SeLe4n.ThreadId}
    {keep : Bool}
    {msg : IpcMessage} {c : Concurrency.CoreId} {st : SystemState}
    {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hOk : (endpointReplyCrossCoreDispatch replier target msg c st keep).2 = .ok sgi?) :
    ∃ s, (endpointReplyOnCore replier target msg c st).2 = .ok s := by
  unfold endpointReplyCrossCoreDispatch at hOk
  cases hRep : endpointReplyOnCore replier target msg c st with
  | mk st1 res =>
    rw [hRep] at hOk
    cases res with
    | error e => exact absurd hOk (by simp)
    | ok s => exact ⟨s, rfl⟩

/-- The decoded outcome: a restart writes the faulted thread's frame; an abandon
deschedules it where it is placed and marks it inactive, the reply having made
it ready (`hRdy`). -/
theorem faultReplyApplyOnCore_runQueueEntryStage (st : SystemState) (faulted : SeLe4n.ThreadId)
    (outcome : Architecture.FaultReplyOutcome)
    (hRdy : ∀ x, st.getTcb? faulted = some x → x.ipcState = .ready)
    (hNI : isIdleThreadId faulted = false) :
    SystemState.RunQueueEntryStage st (faultReplyApplyOnCore st faulted outcome) := by
  unfold faultReplyApplyOnCore
  split
  · exact (RunQueueStage.updateTcb (f := fun tcb => ((tcb.withRestartFrame _).setPendingFault none))
      _ _ (fun _ _ => rfl)).entry
  · unfold faultAbandonOnCore faultAbandonCore
    exact placedThenOffWrite_runQueueEntryStage st faulted _ (fun _ => hRdy) hNI
      (fun _ _ => rfl) (fun _ h => h)

/-- The fault reply: the reply chain wakes the faulted thread, blocked on the
reply and so no idle thread, then the decoded outcome. -/
theorem faultReplyOnCore_runQueueEntryStage_of (replier faulted : SeLe4n.ThreadId)
    (mi : MessageInfo) (regs : Array SeLe4n.RegValue) (c : Concurrency.CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (hBlk : blockedCurrentNowhere st) (hIdle : idleThreadsReady st)
    (keep : Bool := false) :
    SystemState.RunQueueEntryStage st (faultReplyOnCore replier faulted mi regs c st keep).1 := by
  have hE := endpointReplyCrossCoreDispatch_runQueueStage replier faulted IpcMessage.empty c st
    hBlk keep
  unfold faultReplyOnCore
  split
  · exact (RunQueueStage.refl _).entry
  split
  · exact (RunQueueStage.refl _).entry
  dsimp only
  split
  · exact (RunQueueStage.refl _).entry
  · rename_i stR sgi hR
    rw [hR] at hE
    obtain ⟨s, hOk⟩ := endpointReplyCrossCoreDispatch_ok_reply (by rw [hR])
    obtain ⟨-, tcb', ep, ex, hL, hS, -⟩ := endpointReplyOnCore_ok_decompose _ _ _ _ _ hOk
    exact hE.entry.trans (faultReplyApplyOnCore_runQueueEntryStage stR faulted _
      (fun x hx => endpointReplyCrossCoreDispatch_ok_target_ready replier faulted _ c st hInv
        (by rw [hR]) (by rw [hR]; exact hx))
      (notIdle_of_blocked_of_idleThreadsReady hIdle (getTcb?_of_lookupTcb _ _ _ hL)
        (by rw [hS]; exact fun h => by cases h)))

theorem faultReplyOnCore_runQueueEntryStage (replier faulted : SeLe4n.ThreadId) (mi : MessageInfo)
    (regs : Array SeLe4n.RegValue) (c : Concurrency.CoreId) (st : SystemState)
    (hInv : st.objects.invExt) (hD : st.currentDequeuedUnique) (keep : Bool := false) :
    SystemState.RunQueueEntryStage st (faultReplyOnCore replier faulted mi regs c st keep).1 :=
  faultReplyOnCore_runQueueEntryStage_of replier faulted mi regs c st hInv
    (blockedCurrentNowhere_of_currentDequeuedUnique hD) (idleThreadsReady_of_currentDequeuedUnique hD)
    keep

theorem replyTransferOnCore_runQueueEntryStage {replier callerTid : SeLe4n.ThreadId}
    {mi : MessageInfo} {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool}
    {c : Concurrency.CoreId} {st st' : SystemState}
    (hInv : st.objects.invExt) (hD : st.currentDequeuedUnique) {keep : Bool}
    (h : replyTransferOnCore replier callerTid mi regs msg grant c st keep = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' := by
  have hF := faultReplyOnCore_runQueueEntryStage replier callerTid mi regs c st hInv hD keep
  have hE := endpointReplyCrossCoreDispatch_runQueueStage replier callerTid msg c st
    (blockedCurrentNowhere_of_currentDequeuedUnique hD) keep
  unfold replyTransferOnCore at h
  split at h
  · revert h hF
    generalize faultReplyOnCore replier callerTid mi regs c st keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro _ h; cases h
    | ok _ => intro hF h; cases h; exact hF
  · revert h hE
    generalize endpointReplyCrossCoreDispatch replier callerTid msg c st keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro _ h; cases h
    | ok _ =>
      intro hE h
      simp only [] at h
      cases hX : replyTransferCaps st replier callerTid grant s with
      | error _ => rw [hX] at h; cases h
      | ok p =>
        obtain ⟨summary, sX⟩ := p
        rw [hX] at h
        cases h
        exact ((hE.trans (receiveTransferCaps_runQueueStage hX)).trans
          (stageDeliveredMessage_runQueueStage _ _ _)).entry

/-- The reply leg's run-queue stage, read off the two facts of
`currentDequeuedUnique` it needs: a blocked thread is current nowhere, and every
idle thread is ready. -/
theorem replyDeliverOnCoreChecked_runQueueEntryStage_of {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId}
    {st st' : SystemState}
    (hInv : st.objects.invExt) (hBlk : blockedCurrentNowhere st) (hIdle : idleThreadsReady st)
    {keep : Bool}
    (h : replyDeliverOnCoreChecked ctx replier callerTid mi regs msg grant c st keep = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' := by
  have hF := faultReplyOnCore_runQueueEntryStage_of replier callerTid mi regs c st hInv hBlk hIdle
    keep
  have hE := endpointReplyCrossCoreDispatchChecked_runQueueStage ctx replier callerTid msg c st
    hBlk keep
  unfold replyDeliverOnCoreChecked at h
  split at h
  · revert h hF
    generalize faultReplyOnCore replier callerTid mi regs c st keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro _ h; cases h
    | ok _ => intro hF h; cases h; exact hF
  · revert h hE
    generalize endpointReplyCrossCoreDispatchChecked ctx replier callerTid msg c st keep = r
    obtain ⟨s, res⟩ := r
    cases res with
    | error _ => intro _ h; cases h
    | ok _ =>
      intro hE h
      simp only [] at h
      cases hX : replyTransferCaps st replier callerTid grant s with
      | error _ => rw [hX] at h; cases h
      | ok p =>
        obtain ⟨summary, sX⟩ := p
        rw [hX] at h
        cases h
        exact ((hE.trans (receiveTransferCaps_runQueueStage hX)).trans
          (stageDeliveredMessage_runQueueStage _ _ _)).entry

theorem replyDeliverOnCoreChecked_runQueueEntryStage {ctx : LabelingContext}
    {replier callerTid : SeLe4n.ThreadId} {mi : MessageInfo}
    {regs : Array SeLe4n.RegValue} {msg : IpcMessage} {grant : Bool} {c : Concurrency.CoreId}
    {st st' : SystemState}
    (hInv : st.objects.invExt) (hD : st.currentDequeuedUnique) {keep : Bool}
    (h : replyDeliverOnCoreChecked ctx replier callerTid mi regs msg grant c st keep = .ok ((), st')) :
    SystemState.RunQueueEntryStage st st' :=
  replyDeliverOnCoreChecked_runQueueEntryStage_of hInv
    (blockedCurrentNowhere_of_currentDequeuedUnique hD) (idleThreadsReady_of_currentDequeuedUnique hD) h

/-- WS-ZA ZA6.33: **the rendezvous donor is not suspended** — its guard reads it
blocked on the reply (`rendezvousDequeuedCall`), and a coherent blocked thread is
active.  seL4 donates only from a caller blocked on the endpoint. -/
theorem rendezvousDequeuedCall_activeAt {st : SystemState} {t : SeLe4n.ThreadId}
    (hC : st.coherentAt t) (h : rendezvousDequeuedCall st t = true) : st.activeAt t := by
  unfold rendezvousDequeuedCall at h
  cases hL : lookupTcb st t with
  | none => rw [hL] at h; cases h
  | some tcb =>
    rw [hL] at h
    dsimp only at h
    have hG : st.getTcb? t = some tcb := by
      unfold lookupTcb at hL; split at hL
      · cases hL
      · exact hL
    refine ⟨tcb, hG, (hC tcb hG).resolve_left fun hr => ?_⟩
    rw [hr] at h; cases h

theorem applyRendezvousCallDonation_runQueueStage {st st' : SystemState}
    {receiver donor : SeLe4n.ThreadId} (hD : st.activeAt donor)
    (h : applyRendezvousCallDonation st receiver donor = .ok st') : RunQueueStage st st' := by
  unfold applyRendezvousCallDonation at h
  split at h
  · rename_i donorV _ hV _
    exact applyCallDonationOnCore_runQueueStage
      (by rw [SeLe4n.ThreadId.toValid?_some_val_eq donor donorV hV]; exact hD) h
  · cases h

theorem applyReceiveRendezvousDonation_runQueueStage {st st' : SystemState}
    {receiver dequeued : SeLe4n.ThreadId}
    (hC : st.coherentAt dequeued)
    (h : applyReceiveRendezvousDonation st receiver dequeued = .ok st') :
    RunQueueStage st st' := by
  unfold applyReceiveRendezvousDonation at h
  split at h
  · rename_i hCall
    exact applyRendezvousCallDonation_runQueueStage (rendezvousDequeuedCall_activeAt hC hCall) h
  · cases h; exact RunQueueStage.refl _

theorem replyRecvPopDonation_runQueueStage {rid : SeLe4n.ReplyId} {target : SeLe4n.ThreadId}
    {st st' : SystemState} {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)}
    (h : replyRecvPopDonation rid target st = .ok (r, st')) : RunQueueStage st st' := by
  unfold replyRecvPopDonation at h
  split at h
  case h_2 =>
    split at h
    · cases h
    · rename_i hPop; cases h; exact popUnheldReplyHead_runQueueStage hPop
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | (cases h; exact RunQueueStage.refl _)
    | (cases h; done)
    | (cases h
       rename_i hK
       exact keepDonatedSchedContextResolved_runQueueStage hK)
    | (cases h
       rename_i hRet
       exact SchedContextOps.settleReturnedContext_runQueueStage
         (returnDonatedSchedContextResolved_runQueueFrameStage hRet)
         (fun S hs hI hS _ => returnDonatedSchedContextResolved_wellFormed hI hRet hs hS))

theorem replyRecvHolderDeschedule_runQueueStage (tid holder : SeLe4n.ThreadId)
    (st : SystemState) : RunQueueStage st (replyRecvHolderDeschedule tid holder st) := by
  unfold replyRecvHolderDeschedule
  split
  · exact RunQueueStage.refl _
  · exact descheduleAt_runQueueStage _ _ _

/-- The nothing-received outcome is a run-queue stage: a placement deschedule
where the pop handed a context back. -/
theorem replyRecvNothingReceived_runQueueStage (c : Concurrency.CoreId)
    (ret? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)) (s : SystemState) :
    RunQueueStage s (replyRecvNothingReceived c ret? s) := by
  unfold replyRecvNothingReceived
  cases ret? with
  | none => exact .refl _
  | some p =>
    obtain ⟨_, holder⟩ := p
    exact (descheduleKeepingCurrentOnCore_runQueueStage _ _ _)

theorem replyRecvPostReceiveDonation_runQueueStage {tid nextThread : SeLe4n.ThreadId}
    {returned? : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)}
    {st st' : SystemState}
    (hInv : st.objects.invExt) (hRf : st.runQueueRefined) (hC : st.coherentAt nextThread)
    (h : replyRecvPostReceiveDonation tid nextThread returned? st = .ok ((), st')) :
    RunQueueStage st st' := by
  unfold replyRecvPostReceiveDonation at h
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .refl _)
    | (cases h
       exact (applyRendezvousCallDonation_runQueueStage
         (rendezvousDequeuedCall_activeAt hC (by assumption)) (by assumption)))
    | (cases h
       refine ((replyRecvHolderDeschedule_runQueueStage tid _ st).trans
         (applyRendezvousCallDonation_runQueueStage ?_ (by assumption)))
       exact activeKeptStage.of_stage (replyRecvHolderDeschedule_runQueueStage _ _ _) hInv hRf _
         (rendezvousDequeuedCall_activeAt hC (by assumption)))
    | (cases h
       exact (descheduleAt_runQueueStage _ _ _))

/-- The reply keeps every current slot. -/
theorem endpointReplyOnCore_currentOnCore (replier target : SeLe4n.ThreadId) (msg : IpcMessage)
    (c : Concurrency.CoreId) (st : SystemState) (c' : Concurrency.CoreId) :
    (endpointReplyOnCore replier target msg c st).1.scheduler.currentOnCore c' =
      st.scheduler.currentOnCore c' := by
  rcases endpointReplyOnCore_state_eq replier target msg c st with
    hEq | ⟨tcb, st1, pre, -, hStore, hPost, hTail⟩
  · rw [hEq]
  · rw [hPost]
    have hS1 := storeTcbIpcStateAndMessage_fromTcb_scheduler_eq hStore
    rcases hTail with ⟨-, hEq⟩ | ⟨rid, -, hR⟩
    · rw [hEq, wakeThread_state_eq_enqueue, enqueueRunnableOnCore_currentOnCore, hS1]
    · rw [removeCallerReplyFrame_scheduler_eq _ _ _ _ hR, wakeThread_state_eq_enqueue,
        enqueueRunnableOnCore_currentOnCore, hS1]

/-- Generic backward transfer for `queueHeadBlockedConsistent`: it holds after a
step when every endpoint after it is one before it and every thread after it was
a thread before it with the same IPC state. -/
theorem queueHeadBlockedConsistent_of_endpoint_tcb_backward
    (st st' : SystemState)
    (hEpBack : ∀ (eid : SeLe4n.ObjId) (ep : Endpoint),
      st'.objects[eid]? = some (.endpoint ep) → st.objects[eid]? = some (.endpoint ep))
    (hTcbBack : ∀ (y : SeLe4n.ThreadId) (tcb' : TCB),
      st'.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState)
    (hInv : queueHeadBlockedConsistent st) :
    queueHeadBlockedConsistent st' := by
  intro epId ep hd tcbHd hEp hTcb
  obtain ⟨tcbHdPre, hTcbPre, hIpc⟩ := hTcbBack hd tcbHd hTcb
  rw [← hIpc]
  exact hInv epId ep hd tcbHdPre (hEpBack epId ep hEp) hTcbPre

open SeLe4n.Model.SystemState in
/-- A reply that succeeds keeps every endpoint head blocked: the one thread it
makes ready was blocked on the reply, so it heads no endpoint's ring. -/
theorem endpointReplyOnCore_preserves_queueHeadBlockedConsistent (replier target : SeLe4n.ThreadId)
    (msg : IpcMessage) (c : Concurrency.CoreId) (st : SystemState) (hInv : st.objects.invExt)
    (hQ : queueHeadBlockedConsistent st) {sgi? : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (hOk : (endpointReplyOnCore replier target msg c st).2 = .ok sgi?) :
    queueHeadBlockedConsistent (endpointReplyOnCore replier target msg c st).1 := by
  obtain ⟨-, tcb0, e, ex, hL0, hS0, -⟩ := endpointReplyOnCore_ok_decompose _ _ _ _ _ hOk
  rcases endpointReplyOnCore_state_eq replier target msg c st with
    hEq | ⟨tcb, st1, pre, hL, hStore, hPost, hTail⟩
  · rw [hEq]; exact hQ
  · rw [hPost]
    obtain rfl : tcb0 = tcb := Option.some.inj (hL0.symm.trans hL)
    have hStore' : storeTcbIpcStateAndMessage st target .ready (some msg) = .ok st1 := by
      rw [← storeTcbIpcStateAndMessage_fromTcb_eq hL]; exact hStore
    have hTo := lookupTcb_some_objects st target tcb0 hL
    have hInv1 := storeTcbIpcStateAndMessage_preserves_objects_invExt st st1 target .ready
      (some msg) hInv hStore'
    obtain ⟨tr, hTrGet, hTrReady⟩ :=
      storeTcbIpcStateAndMessage_getTcb?_ipcState st st1 target .ready (some msg) hInv hStore'
    have hQ1 : queueHeadBlockedConsistent st1 := by
      intro epId ep hd tcb hEp hTcb
      have hNeEp : epId ≠ target.toObjId := fun h => by
        subst h; rw [(getTcb?_eq_some_iff _ _ _).mp hTrGet] at hEp; cases hEp
      rw [storeTcbIpcStateAndMessage_preserves_objects_ne st st1 target _ _ epId hNeEp hInv
        hStore'] at hEp
      by_cases hHd : hd.toObjId = target.toObjId
      · obtain rfl := SeLe4n.ThreadId.toObjId_injective _ _ hHd
        have hQ0 := hQ epId ep hd tcb0 hEp hTo
        rw [hS0] at hQ0
        exact ⟨fun h => absurd (hQ0.1 h) (by simp), fun h => by rcases hQ0.2 h with h' | h' <;> cases h'⟩
      · rw [storeTcbIpcStateAndMessage_preserves_objects_ne st st1 target _ _ _ hHd hInv
          hStore'] at hTcb
        exact hQ epId ep hd tcb hEp hTcb
    have hQ2 := queueHeadBlockedConsistent_readsOnly_readView (.of_objectsAgreeOffRunLinks
      (wakeThread_objectsAgreeOffRunLinks_of_ready st1 target c tr hTrGet hTrReady hInv1)) hQ1
    rcases hTail with ⟨-, hEq⟩ | ⟨rid, -, hR⟩
    · rw [hEq]; exact hQ2
    · have hInvW := wakeThread_preserves_objects_invExt st1 target c hInv1
      exact queueHeadBlockedConsistent_of_endpoint_tcb_backward _ _
        (fun o ep h => (removeCallerReplyFrame_nonTcbNonReply_agree _ _ target rid hInvW hR o
          (.endpoint ep) (fun _ => by simp) (fun _ => by simp)).mp h)
        (fun y t' h => by
          obtain ⟨ty, hty, hI, -⟩ :=
            removeCallerReplyFrame_tcb_fields_backward _ _ target rid hInvW hR y.toObjId t' h
          exact ⟨ty, hty, hI.symm⟩)
        hQ2

/-- The pop at an unheld head writes a context, a reply and the recipient's
binding, then the settle, or (the sever) a context and a reply alone: it adds no
endpoint, keeps every current slot and every IPC state. -/
theorem popUnheldReplyHead_frame {rid : SeLe4n.ReplyId} {target : SeLe4n.ThreadId}
    {home : Concurrency.CoreId} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : popUnheldReplyHead st rid target home = .ok st') :
    (∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st'.objects[oid]? = some (.endpoint ep) →
      st.objects[oid]? = some (.endpoint ep)) ∧
    (∀ c, st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) ∧
    (∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st'.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState) := by
  rcases popUnheldReplyHead_objects_frame h with ⟨-, rfl⟩ | ⟨scId, _, st1, -, -, hP, rfl⟩ |
      ⟨_, _, -, -, hS⟩
  · exact ⟨fun _ _ h => h, fun _ => rfl, fun _ t h => ⟨t, h, rfl⟩⟩
  rotate_left
  · obtain ⟨-, -, -, -, -, -, tBwd, -, -, -⟩ := severUnheldSchedContext_objects hInv hS
    exact ⟨severUnheldSchedContext_endpoint_backward hInv hS,
      fun c' => by rw [severUnheldSchedContext_scheduler_eq hS],
      fun t tcb' hT => ⟨tcb', tBwd _ _ hT, rfl⟩⟩
  refine ⟨fun oid ep hE => ?_, fun c' => ?_, fun t tcb' hT => ?_⟩
  · replace hE := (SchedContextOps.settleReturnedContext_agree _ _ _).symm.get_of_not_sc
      (fun _ e => KernelObject.noConfusion e) hE
    exact returnUnheldSchedContext_endpoint_backward hInv hP oid ep hE
  · rw [SchedContextOps.settleReturnedContext_currentOnCore, returnUnheldSchedContext_scheduler_eq hP]; rfl
  · replace hT := (SchedContextOps.settleReturnedContext_agree _ _ _).symm.get_of_not_sc
      (fun _ e => KernelObject.noConfusion e) hT
    obtain ⟨tcb, hPre, c, o, hRw⟩ := (returnUnheldSchedContext_tcb_rewrite hInv hP).2 t.toObjId tcb' hT
    subst hRw
    exact ⟨tcb, hPre, rfl⟩

/-- The held pop adds no endpoint, keeps every current slot and every IPC state. -/
theorem keepDonatedSchedContextResolved_frame {holder : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {st st' : SystemState}
    (hInv : st.objects.invExt) (h : keepDonatedSchedContextResolved st holder scId = .ok st') :
    (∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st'.objects[oid]? = some (.endpoint ep) →
      st.objects[oid]? = some (.endpoint ep)) ∧
    (∀ c, st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) ∧
    (∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st'.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState) := by
  obtain ⟨_, -, hK'⟩ := keepDonatedSchedContextResolved_ok_decompose h
  exact ⟨keepDonatedSchedContext_endpoint_backward hInv hK',
    fun c' => by rw [keepDonatedSchedContext_scheduler_eq hK'],
    fun t tcb' hT => keepDonatedSchedContext_tcb_ipcState_backward hInv hK' _ tcb' hT⟩

/-- The donation pop writes only scheduling-context bindings and replenishment
queues (the settle): it adds no endpoint, keeps every current slot and every IPC state. -/
theorem replyRecvPopDonation_frame {rid : SeLe4n.ReplyId} {target : SeLe4n.ThreadId}
    {st st' : SystemState} {r : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId)}
    (hInv : st.objects.invExt) (h : replyRecvPopDonation rid target st = .ok (r, st')) :
    (∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st'.objects[oid]? = some (.endpoint ep) →
      st.objects[oid]? = some (.endpoint ep)) ∧
    (∀ c, st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) ∧
    (∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st'.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState) := by
  unfold replyRecvPopDonation at h
  split at h
  case h_2 =>
    split at h
    · cases h
    · rename_i hPop; cases h; exact popUnheldReplyHead_frame hInv hPop
  repeat' (first | split at h | dsimp only at h)
  all_goals first
    | (cases h; exact ⟨fun _ _ h => h, fun _ => rfl, fun _ t h => ⟨t, h, rfl⟩⟩)
    | (cases h; done)
    | (cases h
       rename_i hK
       exact keepDonatedSchedContextResolved_frame hInv hK)
    | skip
  all_goals
    rename_i st1 hRet
    cases h
    refine ⟨fun oid ep hE => ?_, fun c' => ?_, fun t tcb' hT => ?_⟩
    · replace hE := (SchedContextOps.settleReturnedContext_agree _ _ _).symm.get_of_not_sc
        (fun _ e => KernelObject.noConfusion e) hE
      exact returnDonatedSchedContextResolved_lift (P := fun s =>
        s.objects[oid]? = some (.endpoint ep) → st.objects[oid]? = some (.endpoint ep)) hRet
        (fun n s hS => returnDonatedSchedContext_endpoint_backward st s _ _ _ hInv n hS oid ep) hE
    · rw [SchedContextOps.settleReturnedContext_currentOnCore]
      exact returnDonatedSchedContextResolved_lift (P := fun s =>
        s.scheduler.currentOnCore c' = st.scheduler.currentOnCore c') hRet
        (fun n s hS => by
          show s.scheduler.currentOnCore c' = _
          rw [returnDonatedSchedContext_scheduler_eq st s _ _ _ n hS]; rfl)
    · replace hT := (SchedContextOps.settleReturnedContext_agree _ _ _).symm.get_of_not_sc
        (fun _ e => KernelObject.noConfusion e) hT
      exact returnDonatedSchedContextResolved_lift (P := fun s =>
        s.objects[t.toObjId]? = some (.tcb tcb') →
          ∃ tcb, st.objects[t.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState)
        hRet (fun n s hS hT => by
          obtain ⟨tcb, h0, hS', -⟩ := returnDonatedSchedContext_tcb_ipcState_replyObject_backward
            st s _ _ _ hInv n hS t.toObjId tcb' hT
          exact ⟨tcb, h0, hS'⟩) hT

/-- A capability transfer keeps every endpoint, every core's current thread and
every thread's IPC state: it writes a receive slot's CNode, the derivation tree
and the badge ledger alone. -/
theorem receiveTransferCaps_ipcFrame
    {req : Option (Capability × Array SeLe4n.CPtr)} {endpointId : Option SeLe4n.ObjId}
    {target? : Option (TCB × Option CSpaceAddr)} {st st' : SystemState}
    {summary : CapTransferSummary} (hInv : st.objects.invExt)
    (h : receiveTransferCaps req endpointId target? st = .ok (summary, st')) :
    (∀ (oid : SeLe4n.ObjId) (ep : Endpoint), st'.objects[oid]? = some (.endpoint ep) →
      st.objects[oid]? = some (.endpoint ep)) ∧
    (∀ c, st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c) ∧
    (∀ (y : SeLe4n.ThreadId) (tcb' : TCB), st'.objects[y.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[y.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState) := by
  obtain ⟨stR, caps, hO, hS, _, hOr⟩ := receiveTransferCaps_frame h
  have hIR : stR.objects.invExt := by rw [hO]; exact hInv
  rcases hOr with rfl | ⟨rtcb, slot?, hU⟩
  · refine ⟨fun oid ep hE => by rw [← hO]; exact hE, fun c => by rw [hS],
      fun y tcb' hT => ⟨tcb', by rw [← hO]; exact hT, rfl⟩⟩
  · refine ⟨fun oid ep hE => by
        rw [← hO]; exact ipcUnwrapCaps_endpoint_backward _ _ _ _ _ _ _ oid ep hIR hU hE,
      fun c => by rw [ipcUnwrapCaps_preserves_scheduler _ _ _ _ _ _ _ hU, hS],
      fun y tcb' hT => ?_⟩
    obtain ⟨t0, h0, hW⟩ := ipcUnwrapCaps_tcb_backward _ _ _ _ _ _ _ _ tcb' hIR hU hT
    exact ⟨t0, by rw [← hO]; exact h0, (congrArg TCB.ipcState hW).symm⟩

/-- The reply leg's answer to its caller: the ordinary message staging, or the
fault reply's decoded outcome on a caller the reply left ready (`hRdy`). -/
theorem replyRecvAnswerCaller_runQueueEntryStage (answer : Option Architecture.FaultReplyOutcome)
    (st : SystemState) (prevCaller : SeLe4n.ThreadId) (capInfo : Nat) (hRdy : st.readyOrAbsent prevCaller)
    (hNI : isIdleThreadId prevCaller = false) :
    SystemState.RunQueueEntryStage st (replyRecvAnswerCaller answer st prevCaller capInfo) := by
  cases answer with
  | none => exact (stageDeliveredMessage_runQueueStage _ _ _).entry
  | some o => exact faultReplyApplyOnCore_runQueueEntryStage st prevCaller o hRdy hNI

/-! ### The receive's entry facts across the caller's answer

The caller is answered in the reply step, before the receive (WS-SX SX32,
seL4's `doReplyTransfer` before `handleRecv`), so what the receive asks of its
state must hold on the answered one: every endpoint head wakeable, the replier
current and active.  The answer writes only the caller's TCB (its frame, its
fault record, its thread state) and, on an abandon, its run-queue neighbours'
links, and an abandon takes no thread but the caller off a core. -/

/-- The deschedule puts no thread on a core. -/
theorem removeRunnableOnCore_currentOnCore_back (st : SystemState) (t : SeLe4n.ThreadId)
    (c c' : Concurrency.CoreId) {x : SeLe4n.ThreadId}
    (h : (removeRunnableOnCore st t c).scheduler.currentOnCore c' = some x) :
    st.scheduler.currentOnCore c' = some x := by
  by_cases hc : c = c'
  · subst hc
    rw [removeRunnableOnCore_currentOnCore_self] at h
    split at h
    · cases h
    · exact h
  · rwa [removeRunnableOnCore_currentOnCore_ne _ _ _ _ hc] at h

/-- …and takes no thread but its own off one. -/
theorem removeRunnableOnCore_currentOnCore_fwd (st : SystemState) (t : SeLe4n.ThreadId)
    (c c' : Concurrency.CoreId) {x : SeLe4n.ThreadId} (hx : x ≠ t)
    (h : st.scheduler.currentOnCore c' = some x) :
    (removeRunnableOnCore st t c).scheduler.currentOnCore c' = some x := by
  by_cases hc : c = c'
  · subst hc
    rw [removeRunnableOnCore_currentOnCore_self]
    split
    · rename_i h'; rw [h] at h'; exact absurd (Option.some.inj h') hx
    · exact h
  · rwa [removeRunnableOnCore_currentOnCore_ne _ _ _ _ hc]

/-- A thread read after the deschedule, off its run-queue links, as it was. -/
theorem removeRunnableOnCore_getTcb?_back (st : SystemState) (t : SeLe4n.ThreadId)
    (c : Concurrency.CoreId) {w : SeLe4n.ThreadId} {t' : TCB}
    (h : (removeRunnableOnCore st t c).getTcb? w = some t') :
    ∃ t0, st.getTcb? w = some t0 ∧ t0.withoutRunLinks = t'.withoutRunLinks := by
  have hA := removeRunnableOnCore_objectsAgreeOffRunLinks st t c w.toObjId
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h] at hA
  cases e : st.objects[w.toObjId]? with
  | none => rw [e] at hA; cases hA
  | some o =>
    rw [e] at hA
    obtain ⟨t0, rfl, ht⟩ := KernelObject.withoutRunLinks_eq_tcb (Option.some.inj hA).symm
    exact ⟨t0, (SystemState.getTcb?_eq_some_iff _ _ _).mpr e, ht⟩

theorem removeRunnableOnCore_getTcb?_fwd (st : SystemState) (t : SeLe4n.ThreadId)
    (c : Concurrency.CoreId) {w : SeLe4n.ThreadId} {t0 : TCB}
    (h : st.getTcb? w = some t0) :
    ∃ t', (removeRunnableOnCore st t c).getTcb? w = some t' ∧ t0.withoutRunLinks = t'.withoutRunLinks := by
  have hA := removeRunnableOnCore_objectsAgreeOffRunLinks st t c w.toObjId
  rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp h] at hA
  cases e : (removeRunnableOnCore st t c).objects[w.toObjId]? with
  | none => rw [e] at hA; cases hA
  | some o =>
    rw [e] at hA
    obtain ⟨t', rfl, ht⟩ := KernelObject.withoutRunLinks_eq_tcb (Option.some.inj hA)
    exact ⟨t', (SystemState.getTcb?_eq_some_iff _ _ _).mpr e, ht.symm⟩

/-- The deschedule writes no object but a TCB. -/
theorem removeRunnableOnCore_objects_back_nonTcb (st : SystemState) (t : SeLe4n.ThreadId)
    (c : Concurrency.CoreId) {k : SeLe4n.ObjId} {o : KernelObject} (ho : ∀ x, o ≠ .tcb x)
    (h : (removeRunnableOnCore st t c).objects[k]? = some o) : st.objects[k]? = some o := by
  have hA := removeRunnableOnCore_objectsAgreeOffRunLinks st t c k
  rw [h] at hA
  cases e : st.objects[k]? with
  | none => rw [e] at hA; cases hA
  | some o' =>
    rw [e] at hA
    have h1 := (Option.some.inj hA).symm
    cases o' with
    | tcb x =>
      cases o with
      | tcb y => exact absurd rfl (ho y)
      | _ => cases h1
    | _ =>
      rw [KernelObject.withoutRunLinks_eq_self_of_not_tcb ho] at h1
      exact congrArg some h1

/-- The deschedule keeps every endpoint head wakeable. -/
theorem endpointHeadsWakeable.removeRunnableOnCore {st : SystemState}
    (h : endpointHeadsWakeable st) (t : SeLe4n.ThreadId) (c : Concurrency.CoreId) :
    endpointHeadsWakeable (removeRunnableOnCore st t c) := by
  intro epId ep hE r hr
  have hA := removeRunnableOnCore_objectsAgreeOffRunLinks st t c epId
  have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
  rw [hEo] at hA
  have hE0 : st.getEndpoint? epId = some ep := by
    apply (SystemState.getEndpoint?_eq_some_iff _ _ _).mpr
    cases e : st.objects[epId]? with
    | none => rw [e] at hA; cases hA
    | some o =>
      rw [e] at hA
      have h1 := (Option.some.inj hA).symm
      cases o with
      | tcb _ => cases h1
      | _ => exact congrArg some h1
  obtain ⟨hN, hB⟩ := h epId ep hE0 r hr
  refine ⟨fun c' hc => hN c' (removeRunnableOnCore_currentOnCore_back st t c c' hc), fun t' hT => ?_⟩
  obtain ⟨t0, h0, e⟩ := removeRunnableOnCore_getTcb?_back st t c hT
  have hs : t0.ipcState = t'.ipcState := by have := congrArg TCB.ipcState e; exact this
  rw [← hs]; exact hB t0 h0

/-- **The caller's answer keeps what the receive asks of its state**: every
endpoint head wakeable, the replier (not the caller) current on its core and
active.  The staged frame and the restart write the caller's TCB, keeping its
IPC state; the abandon takes the caller off its core first, which moves no
other thread off a core. -/
theorem replyRecvAnswerCaller_receiveEntryFacts (answer : Option Architecture.FaultReplyOutcome)
    {S : SystemState} {p tid : SeLe4n.ThreadId} (capInfo : Nat) {e : Concurrency.CoreId}
    (hInv : S.objects.invExt) (hH : endpointHeadsWakeable S)
    (hCur : S.scheduler.currentOnCore e = some tid) (hAct : S.activeAt tid) (hNe : p ≠ tid) :
    endpointHeadsWakeable (replyRecvAnswerCaller answer S p capInfo) ∧
      (replyRecvAnswerCaller answer S p capInfo).scheduler.currentOnCore e = some tid ∧
      (replyRecvAnswerCaller answer S p capInfo).activeAt tid := by
  have upd : ∀ (X : SystemState) (f : TCB → TCB), X.objects.invExt →
      (∀ x, (f x).ipcState = x.ipcState) → endpointHeadsWakeable X →
      X.scheduler.currentOnCore e = some tid → X.activeAt tid →
      endpointHeadsWakeable (X.updateTcb p f) ∧
        (X.updateTcb p f).scheduler.currentOnCore e = some tid ∧ (X.updateTcb p f).activeAt tid := by
    intro X f hI hf hHX hC hA
    refine ⟨hHX.updateTcb hI hf, by rw [SystemState.updateTcb_scheduler]; exact hC, ?_⟩
    obtain ⟨x, hx, hxA⟩ := hA
    refine ⟨x, ?_, hxA⟩
    rw [SystemState.updateTcb_getTcb?_ne _ _ _ hI tid
      (fun h => hNe (SeLe4n.ThreadId.toObjId_injective _ _ h))]
    exact hx
  cases answer with
  | none =>
    show endpointHeadsWakeable (Architecture.stageDeliveredMessage S p capInfo) ∧
      (Architecture.stageDeliveredMessage S p capInfo).scheduler.currentOnCore e = some tid ∧
      (Architecture.stageDeliveredMessage S p capInfo).activeAt tid
    unfold Architecture.stageDeliveredMessage
    split
    · split
      · split
        · exact upd S _ hInv (fun _ => rfl) hH hCur hAct
        · exact ⟨hH, hCur, hAct⟩
      · exact ⟨hH, hCur, hAct⟩
    · exact ⟨hH, hCur, hAct⟩
  | some o =>
    cases o with
    | restart frame => exact upd S _ hInv (fun _ => rfl) hH hCur hAct
    | abandon =>
      show endpointHeadsWakeable (faultAbandonOnCore S p (faultAbandonCore S p)) ∧
        (faultAbandonOnCore S p (faultAbandonCore S p)).scheduler.currentOnCore e = some tid ∧
        (faultAbandonOnCore S p (faultAbandonCore S p)).activeAt tid
      unfold faultAbandonOnCore
      refine upd _ _ (removeRunnableOnCore_objects_invExt S p _ hInv) (fun _ => rfl)
        (hH.removeRunnableOnCore p _)
        (removeRunnableOnCore_currentOnCore_fwd S p _ e (Ne.symm hNe) hCur) ?_
      obtain ⟨x, hx, hxA⟩ := hAct
      obtain ⟨x', hx', ex⟩ := removeRunnableOnCore_getTcb?_fwd S p (faultAbandonCore S p) hx
      have hts : x.threadState = x'.threadState := by
        have := congrArg TCB.threadState ex; exact this
      exact ⟨x', hx', by unfold TCB.Active at hxA ⊢; rw [← hts]; exact hxA⟩

end SeLe4n.Kernel
