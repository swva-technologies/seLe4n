-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Scheduler.Operations
import SeLe4n.Kernel.IPC.DualQueue
import SeLe4n.Kernel.IPC.WaitRing.Held

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (bootCoreId)

-- ============================================================================
-- Generic store/lookup transport lemmas
-- ============================================================================

theorem runnable_membership_of_endpoint_store
    (st st' : SystemState) (endpointId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (ep' : Endpoint)
    (hStore : storeObject endpointId (.endpoint ep') st = .ok ((), st'))
    (hRun : tid ∈ st'.scheduler.runnable) :
    tid ∈ st.scheduler.runnable := by
  simpa [storeObject_scheduler_eq st st' endpointId (.endpoint ep') hStore] using hRun

theorem not_runnable_membership_of_endpoint_store
    (st st' : SystemState) (endpointId : SeLe4n.ObjId) (tid : SeLe4n.ThreadId) (ep' : Endpoint)
    (hStore : storeObject endpointId (.endpoint ep') st = .ok ((), st'))
    (hNotRun : tid ∉ st.scheduler.runnable) :
    tid ∉ st'.scheduler.runnable := by
  simpa [storeObject_scheduler_eq st st' endpointId (.endpoint ep') hStore] using hNotRun

-- ============================================================================
-- Endpoint / notification well-formedness definitions
-- ============================================================================

def notificationQueueWellFormed (ntfn : Notification) : Prop :=
  match ntfn.state with
  | .idle => ntfn.waitHead = none ∧ ntfn.pendingBadge = none
  | .waiting => ntfn.waitHead ≠ none ∧ ntfn.pendingBadge = none
  | .active => ntfn.waitHead = none ∧ ntfn.pendingBadge.isSome

def notificationInvariant (ntfn : Notification) : Prop :=
  notificationQueueWellFormed ntfn

/-- WS-H12c: IPC invariant — all notifications satisfy notification queue
well-formedness. The former `endpointInvariant` conjunct (vacuous `True`
since WS-H12a) has been removed; the endpoint and notification queues' shape
lives in `waitRingsConsistent` (WS-WQ). -/
def ipcInvariant (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (ntfn : Notification), st.objects[oid]? = some (KernelObject.notification ntfn) → notificationInvariant ntfn

/-- WS-H12d/A-09: All pending IPC messages stored in TCBs satisfy payload bounds.
This is a system-level invariant maintained by the bounds checks at every IPC
send boundary (`endpointSendDual`, `endpointCall`, `endpointReply`,
`endpointReplyRecv`).

**AN3-E.4 (IPC-M08) scope note.** This predicate quantifies over _every_
TCB in `st.objects`, so it bounds the payload of every pending message
regardless of whether the carrier thread is still live or whether the
corresponding endpoint remains mapped.  Liveness of the addressed
endpoint is _not_ a direct conjunct here: a TCB that is still blocked
on a since-revoked endpoint retains its pending message, and the bounds
check is about payload size, not about rendezvous reachability.
Endpoint liveness is a _transitive_ property that flows from
`ipcStateQueueMembershipConsistent` (which witnesses that a TCB whose
`ipcState` names an endpoint is enqueued on that endpoint) composed
with the V3-K/J queue membership invariants.  Strengthening this
predicate to cross-check endpoint existence would duplicate those
invariants and make the payload-bounds proof coupled to queue state,
which is not the contract the send-boundary bounds check establishes.
See `ipcStateQueueMembershipConsistent` below for the liveness side. -/
def allPendingMessagesBounded (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (msg : IpcMessage),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.pendingMessage = some msg →
    msg.bounded

/-- **WS-RR RR8.16 (`v0.35.190`): what the bundle reads of a pending message.**

`donationReadAgreement` demanded pending-message *equality* from the day it was
written, because every transition it covered wrote none.  Only two conjuncts of
`ipcInvariantFull` read the field at all — `blockedThreadsPendingMessageConsistent`
asks whether one is present, and `allPendingMessagesBounded` asks whether it is
within the payload bounds — so equality was strictly more than the agreement
transports.

Stated in the direction the transports use it: `mx` is the post-state reading and
`my` the pre-state one, so a *shrinking* rewrite qualifies and a growing one does
not.  Equality gives it outright (`pendingMessageReadAgrees_of_eq`), so every
existing producer is unchanged.

**WS-ZA ZA4.7**: `s` is the thread's IPC state, which every agreement holds
fixed.  A `.ready` thread may drop its message outright: the delivery that woke it
has written the message into its saved registers, and no conjunct asks a ready
thread whether it holds one (`blockedThreadsPendingMessageConsistent` constrains
only the four blocked states), as seL4 keeps no message in a ready TCB. -/
def pendingMessageReadAgrees (s : ThreadIpcState) (mx my : Option IpcMessage) : Prop :=
  (mx.isSome = my.isSome ∨ (s = .ready ∧ mx = none)) ∧
  ∀ m m', mx = some m → my = some m' → m'.bounded → m.bounded

/-- Equality is agreement — the shape every pre-`v0.35.190` producer supplies. -/
theorem pendingMessageReadAgrees_of_eq {s : ThreadIpcState} {mx my : Option IpcMessage}
    (h : mx = my) : pendingMessageReadAgrees s mx my := by
  subst h
  refine ⟨.inl rfl, fun m m' hm hm' hb => ?_⟩
  rw [hm] at hm'
  exact (Option.some.inj hm').symm ▸ hb

/-- Reflexivity. -/
@[simp] theorem pendingMessageReadAgrees_refl {s : ThreadIpcState} (m : Option IpcMessage) :
    pendingMessageReadAgrees s m m := pendingMessageReadAgrees_of_eq rfl

/-- **WS-ZA ZA4.7**: a ready thread's delivered message may be dropped. -/
theorem pendingMessageReadAgrees_ready_none (my : Option IpcMessage) :
    pendingMessageReadAgrees .ready none my :=
  ⟨.inr ⟨rfl, rfl⟩, fun _ _ h => by cases h⟩

/-- Off `.ready` the agreement keeps whether a message is present. -/
theorem pendingMessageReadAgrees.isSome_eq {s : ThreadIpcState} {mx my : Option IpcMessage}
    (h : pendingMessageReadAgrees s mx my) (hs : s ≠ .ready) : mx.isSome = my.isSome :=
  h.1.elim id (fun h' => absurd h'.1 hs)

/-- Transitivity — what `donationReadAgreement.trans` composes, across the one IPC
state both steps hold. -/
theorem pendingMessageReadAgrees_trans {s s' : ThreadIpcState} {ma mb mc : Option IpcMessage}
    (h1 : pendingMessageReadAgrees s ma mb) (h2 : pendingMessageReadAgrees s' mb mc)
    (hs : s = s') : pendingMessageReadAgrees s' ma mc := by
  subst hs
  refine ⟨?_, fun m m'' hm hm'' hb => ?_⟩
  · rcases h1.1 with h1e | ⟨hr, hn⟩
    · rcases h2.1 with h2e | ⟨hr2, hn2⟩
      · exact .inl (h1e.trans h2e)
      · cases ma with
        | none => exact .inr ⟨hr2, rfl⟩
        | some _ => rw [hn2] at h1e; cases h1e
    · exact .inr ⟨hr, hn⟩
  · cases hb' : mb with
    | none =>
        rcases h1.1 with h1e | ⟨_, hn⟩
        · rw [hm, hb'] at h1e; cases h1e
        · rw [hm] at hn; cases hn
    | some m' =>
        exact h1.2 m m' hm hb' (h2.2 m' m'' hb' hm'' hb)

/-- WS-RR RR3.11: **every in-flight message satisfies `P`** — the shape shared by
every property of messages parked in a TCB's `pendingMessage`.

`allPendingMessagesBounded` is the `P := IpcMessage.bounded` instance; the
transitions preserve the family once, parametrically, rather than once per
property.  The transport is genuinely generic: no step of an IPC transition reads
the *content* of a parked message, it only moves the message from one TCB to
another or leaves it alone, so the same fold discharges any `P`. -/
def pendingMessagesSatisfy (P : IpcMessage → Prop) (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (msg : IpcMessage),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.pendingMessage = some msg →
    P msg

/-- WS-RR RR3.11: `allPendingMessagesBounded` is the boundedness instance of the
generic in-flight family.  Definitional, so either form may be supplied where the
other is expected; stated so the relationship is a checked fact rather than a
convention. -/
theorem allPendingMessagesBounded_iff_pendingMessagesSatisfy (st : SystemState) :
    allPendingMessagesBounded st ↔ pendingMessagesSatisfy IpcMessage.bounded st := Iff.rfl

/-- WS-RR RR3.11: the in-flight family depends only on the object store. -/
theorem pendingMessagesSatisfy_of_getElem_eq {P : IpcMessage → Prop} {s1 s2 : SystemState}
    (hEq : ∀ oid : SeLe4n.ObjId, s2.objects[oid]? = s1.objects[oid]?)
    (h : pendingMessagesSatisfy P s1) : pendingMessagesSatisfy P s2 := by
  intro tid tcb msg hTcb hMsg
  rw [hEq] at hTcb
  exact h tid tcb msg hTcb hMsg

-- ============================================================================
-- WS-F5/D1d: Badge well-formedness invariant
-- ============================================================================

/-- WS-F5/D1d: All badges in notification objects are word-bounded.
Asserts that every notification's `pendingBadge` (when present) satisfies
`Badge.valid` (value < 2^machineWordBits). This ensures the model cannot
represent badge values that would be silently truncated on real hardware. -/
def notificationBadgesWellFormed (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (ntfn : Notification) (badge : SeLe4n.Badge),
    st.objects[oid]? = some (.notification ntfn) →
    ntfn.pendingBadge = some badge →
    badge.valid

/-- WS-F5/D1d: All badges in capabilities are word-bounded.
Asserts that every capability's badge (when present) in every capability slot
— a CNode's slot or a thread's space slot (`KernelObject.slotCap`) — satisfies
`Badge.valid`. -/
def capabilityBadgesWellFormed (st : SystemState) : Prop :=
  ∀ (oid : SeLe4n.ObjId) (o : KernelObject) (slot : SeLe4n.Slot) (cap : Capability)
    (badge : SeLe4n.Badge),
    st.objects[oid]? = some o →
    o.slotCap slot = some cap →
    cap.badge = some badge →
    badge.valid

/-- The CNode reading of the badge clause. -/
theorem capabilityBadgesWellFormed.cnode {st : SystemState} (h : capabilityBadgesWellFormed st)
    {oid : SeLe4n.ObjId} {cn : CNode} {slot : SeLe4n.Slot} {cap : Capability} {badge : SeLe4n.Badge}
    (hO : st.objects[oid]? = some (.cnode cn)) (hL : cn.lookup slot = some cap)
    (hB : cap.badge = some badge) : badge.valid :=
  h oid _ slot cap badge hO hL hB

/-- **A step whose every object was there before with the same slots keeps
the badge clause**: the clause reads slot contents alone. -/
theorem capabilityBadgesWellFormed_of_slotCap_back {st st' : SystemState}
    (h : capabilityBadgesWellFormed st)
    (hBack : ∀ (oid : SeLe4n.ObjId) (o' : KernelObject), st'.objects[oid]? = some o' →
      ∃ o, st.objects[oid]? = some o ∧ o'.slotCap = o.slotCap) :
    capabilityBadgesWellFormed st' := fun oid o' slot cap badge hO hL hB => by
  obtain ⟨o, ho, he⟩ := hBack oid o' hO
  exact h oid o slot cap badge ho (he ▸ hL) hB

/-- **Every state satisfies the badge clause**: a badge is a machine word
(`Badge.valid_of_word`), so a step that writes any capability into any slot
keeps the clause. -/
theorem capabilityBadgesWellFormed_holds (st : SystemState) : capabilityBadgesWellFormed st :=
  fun _ _ _ _ badge _ _ _ => badge.valid_of_word

/-- A capability read out of a CNode slot carries a valid badge, by the badge
clause of the pre-state. -/
theorem lookupSlotCap_badge_valid (st : SystemState) (addr : CSpaceAddr)
    (cap : Capability) (hCapWf : capabilityBadgesWellFormed st)
    (hLk : SystemState.lookupSlotCap st addr = some cap) :
    ∀ b, cap.badge = some b → b.valid := by
  intro b hB
  unfold SystemState.lookupSlotCap at hLk
  cases hCn : SystemState.lookupCNode st addr.cnode with
  | none => rw [hCn] at hLk; cases hLk
  | some cn =>
      rw [hCn] at hLk
      have hObj : st.objects[addr.cnode]? = some (.cnode cn) := by
        unfold SystemState.lookupCNode at hCn
        cases hO : st.objects[addr.cnode]? with
        | none => rw [hO] at hCn; cases hCn
        | some obj =>
          cases obj <;> rw [hO] at hCn <;> cases hCn
          rfl
      exact hCapWf addr.cnode (.cnode cn) addr.slot cap b hObj hLk hB

/-- Every resolved capability's badge is valid: each one is read out of a CNode
slot of the state it is resolved in. -/
theorem resolveExtraCaps_badges_valid
    (cspaceRoot : Capability) (capAddrs : Array SeLe4n.CPtr)
    (granted : Bool) (st : SystemState)
    (hCapWf : capabilityBadgesWellFormed st) :
    ∀ (i : Nat) (c : TransferCap),
      (resolveExtraCaps cspaceRoot capAddrs granted st)[i]? = some c →
      ∀ b, c.cap.badge = some b → b.valid := by
  intro i c hc b hBadge
  exact lookupSlotCap_badge_valid st c.srcSlot c.cap hCapWf
    (resolveExtraCaps_slot cspaceRoot capAddrs granted st c (Array.mem_of_getElem? hc))
    b hBadge

/-- WS-ZA ZA4.7: **what a receive's capability transfer writes** -- nothing
for the resolution (a pure read, so `stR` is the pre-state) and then, when anything
resolved, one `ipcUnwrapCaps` of the resolved capabilities, whose badges are
valid whenever the pre-state's are.  Every WithCaps receive preservation proof
goes through this one shape. -/
theorem receiveTransferCaps_frame
    {req : Option (Capability × Array SeLe4n.CPtr)} {endpointId : Option SeLe4n.ObjId}
    {target? : Option (TCB × Option CSpaceAddr)} {st st'' : SystemState}
    {summary : CapTransferSummary}
    (h : receiveTransferCaps req endpointId target? st = .ok (summary, st'')) :
    ∃ (stR : SystemState) (caps : Array TransferCap),
      stR.objects = st.objects ∧ stR.scheduler = st.scheduler ∧
      (capabilityBadgesWellFormed st →
        ∀ (i : Nat) (c : TransferCap), caps[i]? = some c →
          ∀ b, c.cap.badge = some b → b.valid) ∧
      (st'' = stR ∨ ∃ (rtcb : TCB) (slot? : Option CSpaceAddr),
        ipcUnwrapCaps caps endpointId rtcb slot? stR = .ok (summary, st'')) := by
  unfold receiveTransferCaps at h
  cases req with
  | none =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨st, #[], rfl, rfl, (fun _ _ _ hc => by simp at hc), Or.inl h.2.symm⟩
  | some r =>
      obtain ⟨cr, addrs⟩ := r
      simp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨st, #[], rfl, rfl, (fun _ _ _ hc => by simp at hc), Or.inl h.2.symm⟩
      · cases target? with
        | none =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨st, #[], rfl, rfl, (fun _ _ _ hc => by simp at hc), Or.inl h.2.symm⟩
        | some t =>
          obtain ⟨rtcb, slot?⟩ := t
          exact ⟨st, resolveExtraCaps cr addrs true st, rfl, rfl,
            fun hW => resolveExtraCaps_badges_valid cr addrs true st hW, Or.inr ⟨rtcb, slot?, h⟩⟩

/-- WS-ZA ZA4.7: the rendezvous capability transfer writes no machine state. -/
theorem receiveTransferCaps_preserves_machine
    {req : Option (Capability × Array SeLe4n.CPtr)} {endpointId : Option SeLe4n.ObjId}
    {target? : Option (TCB × Option CSpaceAddr)} {st st'' : SystemState}
    {summary : CapTransferSummary}
    (h : receiveTransferCaps req endpointId target? st = .ok (summary, st'')) :
    st''.machine = st.machine := by
  unfold receiveTransferCaps at h
  cases req with
  | none =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | some r =>
      obtain ⟨cr, addrs⟩ := r
      simp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]
      · cases target? with
        | none =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
        | some t =>
          obtain ⟨rtcb, slot?⟩ := t
          exact ipcUnwrapCaps_preserves_machine _ _ _ _ _ _ _ h

/-- WS-F5/D1d: System-wide badge well-formedness — all badges in notifications
and capabilities are word-bounded to `machineWordBits` (64 bits). -/
def badgeWellFormed (st : SystemState) : Prop :=
  notificationBadgesWellFormed st ∧ capabilityBadgesWellFormed st

/-- V3-G1 (M-PRF-5) / WS-ZA ZA4.7: **a blocked thread holds no delivered
    message.**

    - `blockedOnReceive` (waiting for a send) — `pendingMessage = none`
    - `blockedOnNotification` (waiting for a signal) — `pendingMessage = none`
    - `blockedOnSend` (queued to deliver) — `pendingMessage = none`
    - `blockedOnCall` (queued to deliver, awaiting a reply) — `pendingMessage = none`

    A thread parked to collect has had nothing delivered yet, so a wake path
    may overwrite `pendingMessage` without losing data.  A thread parked to
    deliver keeps its message where seL4 keeps it -- the words in its saved
    registers and IPC buffer, its capability's badge and grant right in its TCB
    (`ipcBadge`, `ipcCanGrant`), a fault in `pendingFault` -- and the receive
    that takes it reads it there (`blockedSenderMessage`).  So `pendingMessage`
    is only ever the slot a delivery lands in, and a parked sender's message
    can never be stale against the registers it was decoded from.

    `blockedOnReply` threads are deliberately not constrained: nothing reads a
    reply-blocked thread's message, so pinning it would add a preservation
    obligation with no consumer. -/
def blockedThreadsPendingMessageConsistent (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    match tcb.ipcState with
    | .blockedOnReceive _ => tcb.pendingMessage = none
    | .blockedOnNotification _ => tcb.pendingMessage = none
    | .blockedOnSend _ => tcb.pendingMessage = none
    | .blockedOnCall _ => tcb.pendingMessage = none
    | _ => True

/-- Full IPC invariant: message payload bounds, badge well-formedness and the
blocked-thread, reply and donation coherence below.  The wait queues' shape is
not a conjunct: every endpoint and notification queue is a priority ring
(WS-WQ), stated by `waitRingsConsistent` and carried beside the bundle in
`ipcReachable`.
WS-H12d: `allPendingMessagesBounded` ensures every pending message stored in
a TCB satisfies `maxMessageRegisters`/`maxExtraCaps` bounds.
WS-F5/D1d: `badgeWellFormed` ensures all badges in notifications and
capabilities are word-bounded.
V3-G6: `blockedThreadsPendingMessageConsistent` ties `pendingMessage` to the
blocking state in both directions -- a thread parked to collect holds nothing, a
thread parked to deliver holds what it is delivering.

Note: The actual definition of `ipcInvariantFull` is placed after the
predicate definitions it composes. -/
-- Forward reference: see `ipcInvariantFull` below

-- ============================================================================
-- Scheduler-IPC coherence contract predicates (M3.5)
-- ============================================================================

def runnableThreadIpcReady (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) tcb,
    st.objects[tid.toObjId]? = some (.tcb tcb) → tid ∈ st.scheduler.runnable → tcb.ipcState = .ready

def blockedOnSendNotRunnable (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) tcb endpointId,
    st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState = .blockedOnSend endpointId →
    tid ∉ st.scheduler.runnable

def blockedOnReceiveNotRunnable (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) tcb endpointId,
    st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState = .blockedOnReceive endpointId →
    tid ∉ st.scheduler.runnable

/-- WS-H1/C-01: A Call sender blocked on the send queue is not runnable. -/
def blockedOnCallNotRunnable (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) tcb endpointId,
    st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState = .blockedOnCall endpointId →
    tid ∉ st.scheduler.runnable

/-- WS-H1/C-01: A thread blocked awaiting a reply is not runnable. -/
def blockedOnReplyNotRunnable (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) tcb endpointId,
    st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState = .blockedOnReply endpointId →
    tid ∉ st.scheduler.runnable

/-- WS-F6/D2: A thread blocked on notification wait is not runnable.
Closes the HIGH-03 gap: threads in ipcState = `.blockedOnNotification oid` must
not appear in the runnable queue. Without this, a notification-blocked thread could
be scheduled despite being logically blocked, violating temporal isolation. -/
def blockedOnNotificationNotRunnable (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) tcb notificationId,
    st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState = .blockedOnNotification notificationId →
    tid ∉ st.scheduler.runnable

/-- WS-F6/D2: Extended from 5-tuple to 6-tuple with `blockedOnNotificationNotRunnable`.
All IPC blocking states now have non-runnability contracts. -/
def ipcSchedulerContractPredicates (st : SystemState) : Prop :=
  runnableThreadIpcReady st ∧ blockedOnSendNotRunnable st ∧ blockedOnReceiveNotRunnable st ∧
  blockedOnCallNotRunnable st ∧ blockedOnReplyNotRunnable st ∧
  blockedOnNotificationNotRunnable st

/-- Under dequeue-on-dispatch QCC, the current thread (if any) has ipcState = .ready.
This is needed because ensureRunnable adds the woken target to the run queue, and
QCC requires the current thread to NOT be in the run queue. We must therefore show
current ≠ target, which follows from their differing ipcState. -/
def currentThreadIpcReady (st : SystemState) : Prop :=
  match (st.scheduler.currentOnCore bootCoreId) with
  | none => True
  | some tid => ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState = .ready

/-- Under dequeue-on-dispatch QCC, the current thread must not appear as the
head of any endpoint queue (send or receive). This ensures that when
endpointQueuePopHead pops a thread, it differs from the current thread. -/
def currentNotEndpointQueueHead (st : SystemState) : Prop :=
  match (st.scheduler.currentOnCore bootCoreId) with
  | none => True
  | some tid =>
    ∀ (oid : SeLe4n.ObjId) (ep : Endpoint),
      st.objects[oid]? = some (.endpoint ep) →
      ep.recvHead ≠ some tid ∧ ep.sendHead ≠ some tid

/-- Under dequeue-on-dispatch QCC, the current thread must not be either end of
any notification wait queue (WS-ZA ZA4.4: the ends are what a notification
names; the waiters between them are blocked, so never current under
`waitRingsConsistent`). This ensures ensureRunnable on a signaled
waiter does not conflict with the current thread. -/
def currentNotOnNotificationWaitList (st : SystemState) : Prop :=
  match (st.scheduler.currentOnCore bootCoreId) with
  | none => True
  | some tid =>
    ∀ (oid : SeLe4n.ObjId) (ntfn : Notification),
      st.objects[oid]? = some (.notification ntfn) →
      tid ∉ ntfn.queueEnds

/-- Combined dequeue-on-dispatch coherence predicate: the current thread
has ready ipcState, is not an endpoint queue head, and is not on any
notification wait list. -/
def currentThreadDequeueCoherent (st : SystemState) : Prop :=
  currentThreadIpcReady st ∧ currentNotEndpointQueueHead st ∧ currentNotOnNotificationWaitList st

/-- Helper: endpointQueuePopHead returns the first waiter of the side it pops. -/
theorem endpointQueuePopHead_returns_head
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st : SystemState)
    (ep : Endpoint) (tid : SeLe4n.ThreadId) (st' : SystemState)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, _headTcb, st')) :
    ep.headOf isReceiveQ = some tid := by
  cases hH : ep.headOf isReceiveQ with
  | none =>
    unfold endpointQueuePopHead SystemState.getObject? at hPop
    rw [hObj] at hPop; simp only [hH] at hPop; cases hPop
  | some h => rw [(endpointQueuePopHead_popped hObj hH hPop).1]

/-- Helper: endpointQueuePopHead returns the pre-state TCB for the dequeued thread.
The returned TCB matches the one at tid.toObjId in the pre-state st. -/
theorem endpointQueuePopHead_returns_pre_tcb
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (st : SystemState)
    (ep : Endpoint) (tid : SeLe4n.ThreadId) (headTcb : TCB) (st' : SystemState)
    (hObj : st.objects[endpointId]? = some (.endpoint ep))
    (hPop : endpointQueuePopHead endpointId isReceiveQ st = .ok (tid, headTcb, st')) :
    st.objects[tid.toObjId]? = some (.tcb headTcb) := by
  have hH := endpointQueuePopHead_returns_head endpointId isReceiveQ st ep tid st' hObj hPop
  exact lookupTcb_some_objects st tid headTcb (endpointQueuePopHead_popped hObj hH hPop).2

-- ============================================================================
-- Scheduler invariant bundle preservation
-- WS-E3/H-09: Multi-step tracking through storeObject → storeTcbIpcState → removeRunnable/ensureRunnable.
-- ============================================================================

/-- Helper: after storeObject + storeTcbIpcState, the scheduler is unchanged from pre-state. -/
theorem scheduler_unchanged_through_store_tcb
    (st st1 st2 : SystemState) (oid : SeLe4n.ObjId) (obj : KernelObject)
    (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState)
    (hStore : storeObject oid obj st = .ok ((), st1))
    (hTcb : storeTcbIpcState st1 tid ipc = .ok st2) :
    st2.scheduler = st.scheduler := by
  rw [storeTcbIpcState_scheduler_eq st1 st2 tid ipc hTcb,
      storeObject_scheduler_eq st st1 oid obj hStore]

/-- WS-F1: After storeObject + storeTcbIpcStateAndMessage, the scheduler is
unchanged.  Mirrors `scheduler_unchanged_through_store_tcb` for the store that
also writes `pendingMessage`. -/
theorem scheduler_unchanged_through_store_tcb_msg
    (st st1 st2 : SystemState) (oid : SeLe4n.ObjId) (obj : KernelObject)
    (tid : SeLe4n.ThreadId) (ipc : ThreadIpcState) (msg : Option IpcMessage)
    (hStore : storeObject oid obj st = .ok ((), st1))
    (hTcb : storeTcbIpcStateAndMessage st1 tid ipc msg = .ok st2) :
    st2.scheduler = st.scheduler := by
  rw [storeTcbIpcStateAndMessage_scheduler_eq st1 st2 tid ipc msg hTcb,
      storeObject_scheduler_eq st st1 oid obj hStore]

/-- Helper: TCB at tid.toObjId is preserved through storeObject (endpoint) if tid's TCB exists. -/
theorem tcb_preserved_through_endpoint_store
    (st st1 : SystemState) (endpointId : SeLe4n.ObjId) (obj : KernelObject) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcbExists : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hEndpoint : ∃ ep, st.objects[endpointId]? = some (.endpoint ep))
    (hObjInv : st.objects.invExt)
    (hStore : storeObject endpointId obj st = .ok ((), st1)) :
    st1.objects[tid.toObjId]? = some (.tcb tcb) := by
  have hNe : tid.toObjId ≠ endpointId := by
    rcases hEndpoint with ⟨ep, hObj⟩; intro h; rw [h] at hTcbExists; simp_all
  rwa [storeObject_objects_ne st st1 endpointId tid.toObjId obj hNe hObjInv hStore]

-- ============================================================================
-- WS-G7/F-P11, WS-WQ: the wait rings' consistency invariant
-- ============================================================================

/-- **A run write keeps what a wait ring holds of a thread**: the pair and the
run core kept, or the thread queued or ready before and its pair cleared once
off every run queue — neither of which a ring holds. -/
theorem _root_.SeLe4n.Model.TCB.RunPairStep.ringHeld_codes {tx ty : TCB} (h : tx.RunPairStep ty)
    (hI : tx.ipcState = ty.ipcState) :
    tx.ringHeld.waitPrevCode = ty.ringHeld.waitPrevCode ∧
      tx.ringHeld.waitNextCode = ty.ringHeld.waitNextCode := by
  rcases h with ⟨hp, hn, hc⟩ | ⟨hq | hr, hpost⟩
  · unfold TCB.ringHeld TCB.waitPrevCode TCB.waitNextCode
    simp only [hI, hc, hp, hn]; exact ⟨trivial, trivial⟩
  · rw [TCB.ringHeld_of_queued hq]
    by_cases hu : SeLe4n.Kernel.Concurrency.numCores ≤ tx.runCoreCode
    · exact TCB.ringHeld_codes_of_zero (hpost hu).1 (hpost hu).2
    · rw [TCB.ringHeld_of_queued (Nat.not_le.mp hu)]; exact ⟨rfl, rfl⟩
  · have hn : ty.ipcState.ringWait? = none := by rw [hr]; rfl
    rw [TCB.ringHeld_of_not_waiting hn, TCB.ringHeld_of_not_waiting (by rw [hI]; exact hn)]
    exact ⟨rfl, rfl⟩

/-- WS-WQ WQ3.3: a thread is on a ring exactly when it waits on one. -/
theorem _root_.SeLe4n.Model.ThreadIpcState.onRing_iff (s : ThreadIpcState) :
    WaitRing.OnRing s ↔ ∃ oid, s.ringWait? = some oid := by
  cases s <;> simp [WaitRing.OnRing, ThreadIpcState.ringWait?]


/-- WS-WQ: **the object a waiter names holds its ring, on the waiter's side**:
a notification for a thread waiting on a notification, and for a thread
sending or calling (receiving) an endpoint whose word marks its waiters as
senders (receivers).  One endpoint word holds one ring, so its waiters all wait
on one side, as seL4's endpoint state (`EPState_Send` / `EPState_Recv`) says. -/
def _root_.SeLe4n.Model.ThreadIpcState.ringHolderFits : ThreadIpcState → KernelObject → Prop
  | .blockedOnNotification _, .notification _ => True
  | .blockedOnSend _, .endpoint e => e.receiversWait = false
  | .blockedOnCall _, .endpoint e => e.receiversWait = false
  | .blockedOnReceive _, .endpoint e => e.receiversWait = true
  | _, _ => False

/-- WS-WQ: the first-waiter word of a ring holder (`0` for any other object). -/
noncomputable def _root_.SeLe4n.Model.KernelObject.ringHeadCode : KernelObject → UInt64
  | .notification n => n.waitHeadCode
  | .endpoint e => e.waitHeadCode
  | _ => 0

/-- WS-WQ: an object that holds a wait ring: a notification or an endpoint. -/
def _root_.SeLe4n.Model.KernelObject.isRingHolder : KernelObject → Prop
  | .notification _ => True
  | .endpoint _ => True
  | _ => False

/-- A ring holder is no TCB. -/
theorem _root_.SeLe4n.Model.KernelObject.isRingHolder.ne_tcb {o : KernelObject}
    (h : o.isRingHolder) (t : TCB) : o ≠ .tcb t := fun e => by subst e; exact h

/-- A ring holder is no reply. -/
theorem _root_.SeLe4n.Model.KernelObject.isRingHolder.ne_reply {o : KernelObject}
    (h : o.isRingHolder) (r : SeLe4n.Kernel.Reply) : o ≠ .reply r := fun e => by subst e; exact h

/-- Only a ring holder fits a waiter. -/
theorem _root_.SeLe4n.Model.ThreadIpcState.isRingHolder_of_fits {s : ThreadIpcState}
    {obj : KernelObject} (h : s.ringHolderFits obj) : obj.isRingHolder := by
  cases s <;> cases obj <;> simp_all [ThreadIpcState.ringHolderFits, KernelObject.isRingHolder]

/-- WS-WQ: **the ring whose first waiter is the word `h` holds `q`, exactly the
threads waiting on `oid`.**  The object table read from `h` as the ring's state
(`WaitRing.view`) carries `q` (`WaitRing.Inv`: distinct nonzero threads linked
in a ring through `waitPrev` / `waitNext`, in base-priority order and first
come first served among equals, the first of each priority run linked in the
ring of run leaders), and a thread is in `q` exactly when it is a TCB waiting
on `oid` (`ThreadIpcState.ringWait?`).  Every member's word fits a 32-bit
link code (WS-WQ WQ3.2), so a neighbour's link reads back the member it names. -/
structure waitRing (st : SystemState) (oid : SeLe4n.ObjId) (h : UInt64)
    (q : List WaitRing.Word) : Prop where
  /-- The table read from `h` carries `q`. -/
  inv : WaitRing.Inv (WaitRing.view st.objects h) q
  /-- A thread is a member exactly when it waits on `oid`. -/
  mem : ∀ x, x ∈ q ↔ ∃ tcb, st.objects[WaitRing.keyOf x]? = some (.tcb tcb) ∧
    tcb.ipcState.ringWait? = some oid
  /-- Every member fits a link code. -/
  fits : ∀ x ∈ q, WaitRing.Fits x

/-- A word naming no waiter, on which no thread waits, is the empty ring. -/
theorem waitRing_nil {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64} (h0 : h = 0)
    (hNo : ∀ (k : SeLe4n.ObjId) (tcb : TCB), st.objects[k]? = some (.tcb tcb) →
      tcb.ipcState.ringWait? ≠ some oid) :
    waitRing st oid h [] := by
  refine ⟨⟨List.nodup_nil, by simp, by simp [WaitRing.view, h0], ⟨trivial, fun h => absurd rfl h⟩,
    List.Pairwise.nil, ⟨trivial, fun h => absurd rfl h⟩, by simp⟩, fun x => ?_, by simp⟩
  simp only [List.not_mem_nil, false_iff, not_exists, not_and]
  exact fun tcb hT => hNo _ tcb hT
/-- WS-WQ WQ3.3: the thread a join onto a ring reads its neighbours off waits
on that ring. -/
theorem waitRing.joinOnRing {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hR : waitRing st oid h q) (w : WaitRing.Word) :
    WaitRing.JoinOnRing st.objects h w :=
  WaitRing.JoinOnRing.of_mem hR.inv (fun x hx t ht => by
    obtain ⟨tcb, hT, hB⟩ := (hR.mem x).mp hx
    rw [ht] at hT; cases hT
    exact (ThreadIpcState.onRing_iff _).mpr ⟨oid, hB⟩) w


/-- WS-G7, WS-ZA ZA4.4, WS-WQ: **the wait queues are rings through the TCBs,
holding exactly the threads waiting on them.**  Each notification and each
endpoint names its first waiter, and its ring holds every thread waiting on it
and no other (`waitRing`); the object a waiter names is in the store and holds
its ring on the waiter's side (`ThreadIpcState.ringHolderFits`); a thread
waiting on nothing and queued to run nowhere holds no link.

WS-WQ WQ3.3: **the run queue shares the wait pair** (`TCB.runPrevCode`), as
seL4-MCS's `tcbSchedPrev`/`tcbSchedNext` are its `tcbEPPrev`/`tcbEPNext`, so a
waiter is on no run queue (the last clause): a ring write never moves a run
link, and a run write never moves a ring link.  Only a ready thread is queued
to run and only a blocked one waits, which is what keeps the two apart.

So a signal wakes the highest-priority waiter, the longest waiting among
equals, and a rendezvous takes the highest-priority partner; a wait, send,
call or receive that blocks inserts behind every waiter of its priority or
higher; a cancellation removes a waiter from wherever it waits.  The O(1)
duplicate-wait check rests on membership being the thread's own `ipcState`.
A removal clears the leaving thread's own four links, as seL4's
`tcbEPDequeue` clears its own, so a thread's links are quiescent exactly when
it waits nowhere — which is what lets a block refuse a thread still holding a
link (`endpointQueueEnqueue`) without ever refusing a ready one. -/
def waitRingsConsistent (st : SystemState) : Prop :=
  (∀ (oid : SeLe4n.ObjId) (ntfn : Notification),
    st.objects[oid]? = some (.notification ntfn) → ∃ q, waitRing st oid ntfn.waitHeadCode q) ∧
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.ipcState.ringWait? = some oid →
    ∃ obj, st.objects[oid]? = some obj ∧ tcb.ipcState.ringHolderFits obj) ∧
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.ipcState.ringWait? = none →
    SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode →
    tcb.waitPrevCode = 0 ∧ tcb.waitNextCode = 0) ∧
  (∀ (oid : SeLe4n.ObjId) (ep : Endpoint),
    st.objects[oid]? = some (.endpoint ep) → ∃ q, waitRing st oid ep.waitHeadCode q) ∧
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.ipcState.ringWait? = some oid →
    SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode)

/-- **Every stored thread's code fits a ring link** (`WaitRing.Fits`): what a
ring insertion needs of the thread it links in, whose code it stores in a
neighbour's 32-bit link.  The bookkeeping bounds every stored id
(`SystemState.bookkeepingAgreesBut.word_lt_two_pow_32`). -/
def tcbCodesFit (st : SystemState) : Prop :=
  ∀ (k : SeLe4n.ObjId) (t : TCB), st.objects[k]? = some (.tcb t) → WaitRing.Fits k.word

/-- The ring a ring holder holds. -/
theorem waitRingsConsistent.holderRing {st : SystemState} (h : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {obj : KernelObject} (hO : st.objects[oid]? = some obj)
    (hH : obj.isRingHolder) : ∃ q, waitRing st oid obj.ringHeadCode q := by
  cases obj with
  | notification n => exact h.1 oid n hO
  | endpoint e => exact h.2.2.2.1 oid e hO
  | _ => exact absurd hH (by simp [KernelObject.isRingHolder])

/-- The invariant from its three facts, the rings read off every ring holder
alike. -/
theorem waitRingsConsistent.intro {st : SystemState}
    (hR : ∀ (oid : SeLe4n.ObjId) (obj : KernelObject), st.objects[oid]? = some obj →
      obj.isRingHolder → ∃ q, waitRing st oid obj.ringHeadCode q)
    (hW : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
      st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState.ringWait? = some oid →
      ∃ obj, st.objects[oid]? = some obj ∧ tcb.ipcState.ringHolderFits obj)
    (hO : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB), st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState.ringWait? = none → SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode →
      tcb.waitPrevCode = 0 ∧ tcb.waitNextCode = 0)
    (hU : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (oid : SeLe4n.ObjId),
      st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.ipcState.ringWait? = some oid →
      SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode) :
    waitRingsConsistent st :=
  ⟨fun oid _ hN => hR oid _ hN trivial, hW, hO, fun oid _ hE => hR oid _ hE trivial, hU⟩

/-- The ring a notification holds. -/
theorem waitRingsConsistent.ntfnRing {st : SystemState} (h : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {ntfn : Notification} (hN : st.objects[oid]? = some (.notification ntfn)) :
    ∃ q, waitRing st oid ntfn.waitHeadCode q :=
  h.1 oid ntfn hN

/-- The ring an endpoint holds. -/
theorem waitRingsConsistent.epRing {st : SystemState} (h : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {ep : Endpoint} (hE : st.objects[oid]? = some (.endpoint ep)) :
    ∃ q, waitRing st oid ep.waitHeadCode q :=
  h.2.2.2.1 oid ep hE

/-- The object a waiter names holds its ring on its side. -/
theorem waitRingsConsistent.holder {st : SystemState} (h : waitRingsConsistent st)
    {tid : SeLe4n.ThreadId} {tcb : TCB} {oid : SeLe4n.ObjId}
    (hT : st.objects[tid.toObjId]? = some (.tcb tcb)) (hW : tcb.ipcState.ringWait? = some oid) :
    ∃ obj, st.objects[oid]? = some obj ∧ tcb.ipcState.ringHolderFits obj :=
  h.2.1 tid tcb oid hT hW

/-- A thread waiting on a notification's id waits on it as a notification
waiter, whatever the notification holds. -/
theorem waitRingsConsistent.fits_notification {st : SystemState} (h : waitRingsConsistent st)
    {nid : SeLe4n.ObjId} {n : Notification} (hN : st.objects[nid]? = some (.notification n))
    {k : SeLe4n.ObjId} {ty : TCB} (hk : st.objects[k]? = some (.tcb ty))
    (hw : ty.ipcState.ringWait? = some nid) (n' : Notification) :
    ty.ipcState.ringHolderFits (.notification n') := by
  obtain ⟨o, hO, hF⟩ := h.holder (tid := ⟨k.word⟩) hk hw
  rw [hN] at hO; cases hO
  revert hF; cases ty.ipcState <;> simp [ThreadIpcState.ringHolderFits]

/-- A thread waiting on nothing and queued nowhere holds no link. -/
theorem waitRingsConsistent.offRing {st : SystemState} (h : waitRingsConsistent st)
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hNW : tcb.ipcState.ringWait? = none)
    (hNQ : SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode) :
    tcb.waitPrevCode = 0 ∧ tcb.waitNextCode = 0 :=
  h.2.2.1 tid tcb hT hNW hNQ

/-- WS-WQ WQ3.3: **a waiter is on no run queue**, so the pair it holds is its
ring's. -/
theorem waitRingsConsistent.unqueued {st : SystemState} (h : waitRingsConsistent st)
    {tid : SeLe4n.ThreadId} {tcb : TCB} {oid : SeLe4n.ObjId}
    (hT : st.objects[tid.toObjId]? = some (.tcb tcb)) (hW : tcb.ipcState.ringWait? = some oid) :
    SeLe4n.Kernel.Concurrency.numCores ≤ tcb.runCoreCode :=
  h.2.2.2.2 tid tcb oid hT hW

/-- A ring waiter's record is the record its ring holds: it is on no run queue
(`waitRingsConsistent.unqueued`), so its shared pair is the ring's. -/
theorem waitRingsConsistent.ringHeld_eq {st : SystemState} (h : waitRingsConsistent st)
    {tid : SeLe4n.ThreadId} {tcb : TCB} {oid : SeLe4n.ObjId}
    (hT : st.objects[tid.toObjId]? = some (.tcb tcb)) (hW : tcb.ipcState.ringWait? = some oid) :
    tcb.ringHeld = tcb :=
  TCB.ringHeld_of_held hW (h.unqueued hT hW)

/-- A thread waiting on a notification waits on it through its ring. -/
@[simp] theorem _root_.SeLe4n.Model.ThreadIpcState.ringWait?_blockedOnNotification (o : SeLe4n.ObjId) :
    (ThreadIpcState.blockedOnNotification o).ringWait? = some o := rfl

/-- **A waiter on a notification's key waits on the notification**: the object
it names fits it, and only a notification wait fits a notification. -/
theorem waitRingsConsistent.ntfnWaiter {st : SystemState} (h : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {ntfn : Notification} (hN : st.objects[oid]? = some (.notification ntfn))
    {k : SeLe4n.ObjId} {tcb : TCB} (hT : st.objects[k]? = some (.tcb tcb))
    (hW : tcb.ipcState.ringWait? = some oid) : tcb.ipcState = .blockedOnNotification oid := by
  obtain ⟨obj, hO, hF⟩ := h.holder (tid := SeLe4n.ThreadId.ofObjId k) hT hW
  rw [hN] at hO; cases hO
  revert hW hF
  cases tcb.ipcState <;> simp [ThreadIpcState.ringWait?, ThreadIpcState.ringHolderFits]

/-- **A waiter on an endpoint's key sends, calls or receives on it, on the
side the endpoint's word names.** -/
theorem waitRingsConsistent.epWaiter {st : SystemState} (h : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {ep : Endpoint} (hE : st.objects[oid]? = some (.endpoint ep))
    {k : SeLe4n.ObjId} {tcb : TCB} (hT : st.objects[k]? = some (.tcb tcb))
    (hW : tcb.ipcState.ringWait? = some oid) :
    (tcb.ipcState = .blockedOnReceive oid ∧ ep.receiversWait = true) ∨
      ((tcb.ipcState = .blockedOnSend oid ∨ tcb.ipcState = .blockedOnCall oid) ∧
        ep.receiversWait = false) := by
  obtain ⟨obj, hO, hF⟩ := h.holder (tid := SeLe4n.ThreadId.ofObjId k) hT hW
  rw [hE] at hO; cases hO
  revert hW hF
  cases tcb.ipcState <;> simp_all [ThreadIpcState.ringWait?, ThreadIpcState.ringHolderFits]

/-- A member of a ring is a live key: a nonzero word naming a TCB. -/
theorem waitRing.live {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) {x : WaitRing.Word}
    (hx : x ∈ q) : WaitRing.Live st.objects x := by
  refine ⟨fun e => hq.1.nonzero (e ▸ hx), ?_⟩
  obtain ⟨tcb, hT, _⟩ := (hq.2 x).mp hx
  exact ⟨tcb, hT⟩

/-- A thread waiting on `oid` is in its ring. -/
theorem waitRing.mem_of_waits {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q)
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hB : tcb.ipcState.ringWait? = some oid) : tid.word ∈ q :=
  (hq.2 tid.word).mpr ⟨tcb, hT, hB⟩

/-- WS-WQ WQ3.3: **a ring holds its members' pairs**: each waits on the ring's
object, so it is on no run queue. -/
theorem waitRing.heldAt {st : SystemState} (hC : waitRingsConsistent st) {oid : SeLe4n.ObjId}
    {h : UInt64} {q : List WaitRing.Word} (hq : waitRing st oid h q) {x : WaitRing.Word}
    (hx : x ∈ q) : WaitRing.HeldAt st.objects x := by
  intro tcb hT
  obtain ⟨tcb', hT', hW⟩ := (hq.2 x).mp hx
  rw [hT] at hT'; cases hT'
  exact ⟨by rw [hW]; rfl, hC.2.2.2.2 (SeLe4n.ThreadId.ofObjId (WaitRing.keyOf x)) tcb oid hT hW⟩

/-- WS-WQ WQ3.3: a thread waiting on a ring has its pair held by it. -/
theorem waitRingsConsistent.heldAt_of_waits {st : SystemState} (hC : waitRingsConsistent st)
    {tid : SeLe4n.ThreadId} {tcb : TCB} {oid : SeLe4n.ObjId}
    (hT : st.objects[tid.toObjId]? = some (.tcb tcb)) (hW : tcb.ipcState.ringWait? = some oid) :
    WaitRing.HeldAt st.objects tid.word := fun x hx => by
  have hx' : st.objects[tid.toObjId]? = some (.tcb x) := hx
  rw [hT] at hx'; cases hx'
  exact ⟨by rw [hW]; rfl, hC.unqueued hT hW⟩

/-- WS-WQ WQ3.3: a write of no thread keeps whether a ring holds a thread's pair. -/
theorem WaitRing.HeldAt.of_tcbAt {o o' : SeLe4n.Model.ObjectStore} {w : WaitRing.Word}
    (h : WaitRing.HeldAt o w)
    (hA : ∀ x, o'[WaitRing.keyOf w]? = some (.tcb x) → o[WaitRing.keyOf w]? = some (.tcb x)) :
    WaitRing.HeldAt o' w := fun x hx => h x (hA x hx)

theorem WaitRing.HeldAt.storeObject_nonTcb {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hNew : ∀ t, obj ≠ .tcb t) (hInv : st.objects.invExt)
    (hS : storeObject id obj st = .ok ((), st')) {w : WaitRing.Word}
    (h : WaitRing.HeldAt st.objects w) : WaitRing.HeldAt st'.objects w :=
  h.of_tcbAt fun x hx => by
    by_cases hk : WaitRing.keyOf w = id
    · rw [hk, storeObject_objects_eq st st' id obj hInv hS] at hx
      cases hx; exact absurd rfl (hNew x)
    · rwa [storeObject_objects_ne st st' id _ obj hk hInv hS] at hx

/-- A thread blocked on a notification is in its ring. -/
theorem waitRing.mem_of_blocked {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q)
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hB : tcb.ipcState = .blockedOnNotification oid) : tid.word ∈ q :=
  hq.mem_of_waits hT (by rw [hB]; rfl)

/-- **A removal from a ring writes only the ring's members**: a key holding no
thread waiting on `oid` reads as it did (`WaitRing.removeLinks_get_of_not_mem`;
the key of `0` names no waiter, `WaitRing.removeLinks_get_zero`). -/
theorem removeLinks_get_of_not_waiter {st : SystemState} {oid : SeLe4n.ObjId}
    {h : UInt64} {q : List WaitRing.Word} (hq : waitRing st oid h q)
    {t : WaitRing.Word} (ht : t ∈ q) (k : SeLe4n.ObjId)
    (hk : ∀ tcb, st.objects[k]? = some (.tcb tcb) → tcb.ipcState.ringWait? ≠ some oid) :
    (WaitRing.removeLinks st.objects h t)[k]? = st.objects[k]? := by
  by_cases h0 : k.word = 0
  · have hk0 : k = WaitRing.keyOf 0 := by cases k; cases h0; rfl
    subst hk0; exact WaitRing.removeLinks_get_zero _ _ _
  · have hy : k.word ∉ q := fun hm => by
      obtain ⟨tcb, hT, hb⟩ := (hq.2 _).mp hm
      exact hk tcb hT hb
    exact WaitRing.removeLinks_get_of_not_mem hq.1 (fun x hx => hq.live hx) ht hy h0
/-- WS-WQ WQ3.3: **a removal from a ring leaves every queued thread as it
was**: a thread on a run queue waits on no ring (`waitRingsConsistent`'s last
clause), so the removal writes nothing of it, and the run links it holds in the
shared pair stay. -/
theorem waitRingsConsistent.removeLinks_get_queued {st : SystemState}
    (hInv : waitRingsConsistent st) {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) {t : WaitRing.Word} (ht : t ∈ q)
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    (WaitRing.removeLinks st.objects h t)[k]? = st.objects[k]? :=
  removeLinks_get_of_not_waiter hq ht k fun tcb hT hB => by
    rw [hPre] at hT; cases hT
    have := hInv.unqueued (tid := SeLe4n.ThreadId.ofObjId k) hPre hB
    omega

/-- WS-WQ WQ3.3: the same, for a removal applied to a table `o` whose ring
members hold the links and priority they hold in `st` (`hM`: an endpoint or
notification stored in between, a waiter's state written): the removal walks
the ring `st` holds, so it writes no thread `st` holds queued. -/
theorem waitRingsConsistent.removeLinks_get_queued_of_members {st : SystemState}
    (hInv : waitRingsConsistent st) {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) {t : WaitRing.Word} (ht : t ∈ q)
    {o : SeLe4n.Model.ObjectStore}
    (hM : ∀ x ∈ q, ∀ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
      ∃ tx, o[WaitRing.keyOf x]? = some (.tcb tx) ∧ WaitRing.SameRingFields tx ty)
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) :
    (WaitRing.removeLinks o h t)[k]? = o[k]? := by
  by_cases h0 : k.word = 0
  · have hk0 : k = WaitRing.keyOf 0 := by cases k; cases h0; rfl
    subst hk0; exact WaitRing.removeLinks_get_zero _ _ _
  · have hy : k.word ∉ q := fun hm => by
      obtain ⟨tcb, hT, hb⟩ := (hq.2 _).mp hm
      have hT' : st.objects[k]? = some (.tcb tcb) := hT
      rw [hPre] at hT'; cases hT'
      have := hInv.unqueued (tid := SeLe4n.ThreadId.ofObjId k) hPre hb
      omega
    have hl : ∀ x ∈ q, WaitRing.Live o x := fun x hx =>
      let ⟨hx0, y, hy⟩ := hq.live hx
      let ⟨tx, htx, _⟩ := hM x hx y hy
      ⟨hx0, tx, htx⟩
    have hi : WaitRing.Inv (WaitRing.view o h) q :=
      hq.1.view_ringFields (fun x hx => hq.live hx) hM
    exact WaitRing.removeLinks_get_of_not_mem hi hl ht hy h0

/-- WS-WQ WQ3.3: **the thread a join reads its neighbours off leads its
priority run**: the insertion point is the first waiter of lower priority, and
the first waiter where there is none, so both are run leaders. -/
theorem _root_.SeLe4n.Kernel.WaitRing.insertJoin_mem_leaders {o : SeLe4n.Model.ObjectStore}
    {h : WaitRing.Word} {q : List WaitRing.Word}
    (hi : WaitRing.Inv (WaitRing.view o h) q) (h0 : h ≠ 0) (t : WaitRing.Word) :
    (if WaitRing.insertPoint o h t ≠ 0 then WaitRing.insertPoint o h t else h) ∈
      WaitRing.leaders (WaitRing.prioAt o) q := by
  cases q with
  | nil => exact absurd (by simpa [WaitRing.view] using hi.head) h0
  | cons a r =>
    have hw := WaitRing.walk_eq_find hi (List.cons_ne_nil a r) (WaitRing.prioAt o t)
    have hp : WaitRing.insertPoint o h t =
        ((a :: r).find? (fun x => decide (WaitRing.prioAt o x < WaitRing.prioAt o t))).getD 0 := by
      unfold WaitRing.insertPoint
      rw [WaitRing.walkO_eq o h]
      have hh : (WaitRing.view o h).head = h := rfl
      rw [← hh]; exact congrArg (·.getD 0) hw
    rw [← WaitRing.find_leaders] at hp
    by_cases hb : WaitRing.insertPoint o h t ≠ 0
    · rw [ite_eq_left hb]
      revert hb; rw [hp]
      cases hf : (WaitRing.leaders (WaitRing.prioAt o) (a :: r)).find?
          (fun x => decide (WaitRing.prioAt o x < WaitRing.prioAt o t)) with
      | none => intro hb; exact absurd rfl hb
      | some x => intro _; exact List.mem_of_find?_eq_some hf
    · rw [ite_eq_right hb]
      have ha : h = a := by simpa [WaitRing.view] using hi.head
      rw [ha]; exact List.mem_cons_self

/-- WS-WQ WQ3.3: **a join leaves every queued thread as it was**: it writes
the joining thread, the thread it joins before, that thread's predecessor and
its run's previous leader, all members of the ring but the first, and a member
of a ring waits on it, so is on no run queue.  Stated, like the removal, over
a table `o` whose ring members hold what they hold in `st`. -/
theorem waitRingsConsistent.insertLinks_get_queued_of_members {st : SystemState}
    (hInv : waitRingsConsistent st) {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) (t : WaitRing.Word)
    {o : SeLe4n.Model.ObjectStore}
    (hM : ∀ x ∈ q, ∀ ty, st.objects[WaitRing.keyOf x]? = some (.tcb ty) →
      ∃ tx, o[WaitRing.keyOf x]? = some (.tcb tx) ∧ WaitRing.SameRingFields tx ty)
    {k : SeLe4n.ObjId} {t0 : TCB} (hPre : st.objects[k]? = some (.tcb t0))
    (hQ : t0.runCoreCode < SeLe4n.Kernel.Concurrency.numCores) (hkt : k.word ≠ t) :
    (WaitRing.insertLinks o h t (WaitRing.insertPoint o h t))[k]? = o[k]? := by
  have hk : k = WaitRing.keyOf k.word := by cases k; rfl
  by_cases h0 : k.word = 0
  · rw [hk, h0]; exact WaitRing.insertLinks_get_zero _ _ _ _
  have hy : k.word ∉ q := fun hm => by
    obtain ⟨tcb, hT, hb⟩ := (hq.2 _).mp hm
    have hT' : st.objects[k]? = some (.tcb tcb) := hT
    rw [hPre] at hT'; cases hT'
    have := hInv.unqueued (tid := SeLe4n.ThreadId.ofObjId k) hPre hb
    omega
  have hi : WaitRing.Inv (WaitRing.view o h) q :=
    hq.1.view_ringFields (fun x hx => hq.live hx) hM
  have hLq : ∀ x ∈ WaitRing.leaders (WaitRing.prioAt o) q, x ∈ q := fun x hx =>
    (WaitRing.leaders_sublist q).subset hx
  rw [hk]
  refine WaitRing.insertLinks_get_off hkt (fun hh e => ?_) (fun hh e => ?_) (fun hh _ e => ?_)
  · exact hy (e ▸ hLq _ (WaitRing.insertJoin_mem_leaders hi hh t))
  · have hc := hLq _ (WaitRing.insertJoin_mem_leaders hi hh t)
    exact hy (e ▸ (SeLe4n.Kernel.LinkedQueue.ring_links_mem hi.ring hc).2)
  · have hc := WaitRing.insertJoin_mem_leaders hi hh t
    exact hy (e ▸ hLq _ (SeLe4n.Kernel.LinkedQueue.ring_links_mem hi.lring hc).2)

/-- The ring's word is its first waiter, `0` for an empty ring. -/
theorem waitRing.head {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) :
    h = q.headD 0 :=
  hq.1.head

/-- A ring whose word is a nonzero `w` holds `w`. -/
theorem waitRing.word_mem {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) (h0 : h ≠ 0) : h ∈ q := by
  have hh := hq.head
  cases q with
  | nil => exact absurd hh h0
  | cons a r => simp only [List.headD_cons] at hh; rw [hh]; exact List.mem_cons_self

/-- A ring whose word is `0` holds nobody. -/
theorem waitRing.eq_nil_of_zero {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q) (h0 : h = 0) : q = [] := by
  cases q with
  | nil => rfl
  | cons a r =>
    have := hq.head; simp only [List.headD_cons] at this
    exact absurd (by rw [← this, h0]; exact List.mem_cons_self) hq.1.nonzero

/-- A notification's first waiter is in its ring. -/
theorem waitRing.waitHead_mem {st : SystemState} {oid : SeLe4n.ObjId}
    {ntfn : Notification} {q : List WaitRing.Word} (h : waitRing st oid ntfn.waitHeadCode q)
    {hd : SeLe4n.ThreadId} (hH : ntfn.waitHead = some hd) : hd.word ∈ q := by
  have hc : ntfn.waitHeadCode = hd.word := by
    have := congrArg SeLe4n.ThreadId.linkCode hH
    rw [Notification.linkCode_waitHead] at this
    simpa [SeLe4n.ThreadId.linkCode] using this
  have hd0 : hd.word ≠ 0 := by
    intro e
    have := Notification.waitHead_ne_reserved ntfn
    rw [hH] at this
    exact this (by cases hd; simp_all)
  rw [← hc]; exact h.word_mem (hc ▸ hd0)

/-- WS-WQ WQ3.3: a ring's first waiter and the waiter an insertion joins before
have their pairs held by the ring. -/
theorem waitRingsConsistent.heldAt_head {st : SystemState} (hC : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {h : UInt64} {q : List WaitRing.Word} (hq : waitRing st oid h q)
    (h0 : h ≠ 0) : WaitRing.HeldAt st.objects h :=
  hq.heldAt hC (hq.word_mem h0)

theorem waitRingsConsistent.heldAt_insertPoint {st : SystemState} (hC : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {h : UInt64} {q : List WaitRing.Word} (hq : waitRing st oid h q)
    (h0 : h ≠ 0) (t : WaitRing.Word) (hb : WaitRing.insertPoint st.objects h t ≠ 0) :
    WaitRing.HeldAt st.objects (WaitRing.insertPoint st.objects h t) :=
  (WaitRing.insertPoint_eq_zero_or_mem hq.1 h0 t).elim (fun e => absurd e hb) (hq.heldAt hC)

/-- WS-WQ WQ3.3: **the threads a join beside `h` reads the pair of have their
pairs held by the ring**: the first waiter and the waiter the insertion joins
before, whose predecessor link the join reads (`ringJoinNeighbours`). -/
def WaitRing.JoinHeld (o : SeLe4n.Model.ObjectStore) (h t : WaitRing.Word) : Prop :=
  h ≠ 0 → WaitRing.HeldAt o h ∧
    (WaitRing.insertPoint o h t ≠ 0 → WaitRing.HeldAt o (WaitRing.insertPoint o h t))

/-- A consistent ring's join reads only pairs the ring holds. -/
theorem waitRingsConsistent.joinHeld {st : SystemState} (hC : waitRingsConsistent st)
    {oid : SeLe4n.ObjId} {h : UInt64} {q : List WaitRing.Word} (hq : waitRing st oid h q)
    (t : WaitRing.Word) : WaitRing.JoinHeld st.objects h t := fun h0 =>
  ⟨hC.heldAt_head hq h0, hC.heldAt_insertPoint hq h0 t⟩

/-- A waiter's two wait-queue neighbours are in its ring. -/
theorem waitRing.links_mem {st : SystemState} {oid : SeLe4n.ObjId} {h : UInt64}
    {q : List WaitRing.Word} (hq : waitRing st oid h q)
    {k : SeLe4n.ObjId} {u : TCB} (hU : st.objects[k]? = some (.tcb u))
    (hB : u.ipcState.ringWait? = some oid) :
    u.waitNextCode ∈ q ∧ u.waitPrevCode ∈ q := by
  have hU' : st.objects[WaitRing.keyOf k.word]? = some (.tcb u) := hU
  have hm : k.word ∈ q := (hq.2 k.word).mpr ⟨u, hU', hB⟩
  have hl := WaitRing.ring_mem_links hq.1.ring hm
  simp only [WaitRing.view, WaitRing.tcbWordAt, hU'] at hl
  exact hl

/-- **A waiter's neighbours wait on the same object**: each of its two
wait-queue links names a TCB waiting on it. -/
theorem waitRingsConsistent.link_waits {st : SystemState}
    (h : waitRingsConsistent st) {k : SeLe4n.ObjId} {u : TCB} {oid : SeLe4n.ObjId}
    (hU : st.objects[k]? = some (.tcb u)) (hB : u.ipcState.ringWait? = some oid)
    {v : WaitRing.Word} (hv : u.waitNextCode = v ∨ u.waitPrevCode = v) :
    ∃ tv, st.objects[WaitRing.keyOf v]? = some (.tcb tv) ∧
      tv.ipcState.ringWait? = some oid := by
  obtain ⟨obj, hO, hF⟩ := h.holder (tid := SeLe4n.ThreadId.ofObjId k) hU hB
  obtain ⟨q, hq⟩ : ∃ q, waitRing st oid (KernelObject.ringHeadCode obj) q := by
    cases obj with
    | notification n => exact h.ntfnRing hO
    | endpoint e => exact h.epRing hO
    | _ => revert hF; cases u.ipcState <;> simp [ThreadIpcState.ringHolderFits]
  have hm := hq.links_mem hU hB
  refine (hq.2 v).mp ?_
  rcases hv with e | e
  · exact e ▸ hm.1
  · exact e ▸ hm.2

/-- WS-G7: Bridge lemma: under `waitRingsConsistent`, a thread whose ipcState
is NOT `.blockedOnNotification oid` is not that notification's first waiter. -/
theorem not_mem_queueEnds_of_ipcState_ne
    (st : SystemState) (oid : SeLe4n.ObjId) (ntfn : Notification)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hConsist : waitRingsConsistent st)
    (hNtfn : st.objects[oid]? = some (.notification ntfn))
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hNe : tcb.ipcState ≠ .blockedOnNotification oid) :
    tid ∉ ntfn.queueEnds := by
  intro hMem
  obtain ⟨q, hq⟩ := hConsist.ntfnRing hNtfn
  obtain ⟨tcb', hTcb', hIpc'⟩ :=
    (hq.2 tid.word).mp (hq.waitHead_mem ((Notification.mem_queueEnds ntfn tid).mp hMem))
  have hT : st.objects[tid.toObjId]? = some (.tcb tcb') := hTcb'
  rw [hTcb] at hT; cases hT
  exact hNe (hConsist.ntfnWaiter hNtfn hTcb hIpc')

/-- WS-ZA ZA4.4: the head of a notification's wait queue is a TCB blocked on it. -/
theorem waitHead_blocked_of_waitRingsConsistent
    {st : SystemState} {oid : SeLe4n.ObjId} {ntfn : Notification} {h : SeLe4n.ThreadId}
    (hConsist : waitRingsConsistent st)
    (hNtfn : st.objects[oid]? = some (.notification ntfn))
    (hHead : ntfn.waitHead = some h) :
    ∃ tcb, st.objects[h.toObjId]? = some (.tcb tcb) ∧
      tcb.ipcState = .blockedOnNotification oid := by
  obtain ⟨q, hq⟩ := hConsist.ntfnRing hNtfn
  obtain ⟨tcb, hT, hW⟩ := (hq.2 h.word).mp (hq.waitHead_mem hHead)
  exact ⟨tcb, hT, hConsist.ntfnWaiter hNtfn hT hW⟩

/-- A notification with no first waiter has no thread blocked on it. -/
theorem waitRingsConsistent.not_blocked_of_waitHead_none {st : SystemState}
    (hConsist : waitRingsConsistent st) {oid : SeLe4n.ObjId} {ntfn : Notification}
    (hNtfn : st.objects[oid]? = some (.notification ntfn)) (hH : ntfn.waitHead = none)
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb)) :
    tcb.ipcState ≠ .blockedOnNotification oid := by
  intro hB
  obtain ⟨q, hq⟩ := hConsist.ntfnRing hNtfn
  have hm := hq.mem_of_blocked hT hB
  have hc : ntfn.waitHeadCode = 0 := by
    have := congrArg SeLe4n.ThreadId.linkCode hH
    rw [Notification.linkCode_waitHead] at this
    simpa [SeLe4n.ThreadId.linkCode] using this
  rw [hq.eq_nil_of_zero hc] at hm
  exact List.not_mem_nil hm

/-- **An endpoint whose word names no waiter has no thread waiting on it** —
the own-word read a final delete makes of an endpoint. -/
theorem waitRingsConsistent.not_waiting_of_waitHeadCode_zero {st : SystemState}
    (hConsist : waitRingsConsistent st) {oid : SeLe4n.ObjId} {ep : Endpoint}
    (hE : st.objects[oid]? = some (.endpoint ep)) (h0 : ep.waitHeadCode = 0)
    {tid : SeLe4n.ThreadId} {tcb : TCB} (hT : st.objects[tid.toObjId]? = some (.tcb tcb)) :
    tcb.ipcState.ringWait? ≠ some oid := by
  intro hW
  obtain ⟨q, hq⟩ := hConsist.epRing hE
  have hm := hq.mem_of_waits hT hW
  rw [hq.eq_nil_of_zero h0] at hm
  exact List.not_mem_nil hm

/-- Whether a thread's IPC state blocks it on the endpoint `epId`'s ring. -/
def ipcStateQueuedOn (epId : SeLe4n.ObjId) : ThreadIpcState → Prop
  | .blockedOnSend e | .blockedOnReceive e | .blockedOnCall e => e = epId
  | _ => False

/-- A thread queued on an endpoint waits on it through the shared links. -/
theorem ringWait?_of_ipcStateQueuedOn {epId : SeLe4n.ObjId} {s : ThreadIpcState}
    (h : ipcStateQueuedOn epId s) : s.ringWait? = some epId := by
  cases s <;> simp_all [ipcStateQueuedOn, ThreadIpcState.ringWait?]

/-- **An endpoint whose word names no waiter has no thread blocked on it** —
the own-word read a final delete makes of an endpoint.  The ring holds every
thread waiting on the endpoint, and an empty ring holds none. -/
theorem endpointQueues_empty_noneBlocked {st : SystemState} (hRings : waitRingsConsistent st)
    {epId : SeLe4n.ObjId} {ep : Endpoint} (hEp : st.objects[epId]? = some (.endpoint ep))
    (h0 : ep.waitHeadCode = 0)
    {t : SeLe4n.ThreadId} {tcbT : TCB} (hT : st.objects[t.toObjId]? = some (.tcb tcbT)) :
    ¬ ipcStateQueuedOn epId tcbT.ipcState := fun hB =>
  hRings.not_waiting_of_waitHeadCode_zero hEp h0 hT (ringWait?_of_ipcStateQueuedOn hB)

/-- WS-RC R4.C (DEEP-IPC-01 closure), WS-ZA ZA4.4: under
    `waitRingsConsistent`, a waiter whose TCB `ipcState` is **not**
    `.blockedOnNotification notifId` is not that notification's first waiter,
    so a wait cannot alias it.  A re-export of
    `not_mem_queueEnds_of_ipcState_ne` under the discharge-index name. -/
theorem notificationWait_runtime_check_implies_not_queued
    (st : SystemState) (notifId : SeLe4n.ObjId) (ntfn : Notification)
    (waiter : SeLe4n.ThreadId) (tcb : TCB)
    (hConsist : waitRingsConsistent st)
    (hNtfn : st.objects[notifId]? = some (KernelObject.notification ntfn))
    (hTcb : st.getTcb? waiter = some tcb)
    (hNotBlocked : tcb.ipcState ≠ .blockedOnNotification notifId) :
    waiter ∉ ntfn.queueEnds :=
  not_mem_queueEnds_of_ipcState_ne st notifId ntfn waiter tcb
    hConsist hNtfn ((SystemState.getTcb?_eq_some_iff st waiter tcb).mp hTcb) hNotBlocked

/-- **An endpoint's first waiter on a side waits there.** -/
theorem waitRingsConsistent.epHead_waits {st : SystemState}
    (hConsist : waitRingsConsistent st) {oid : SeLe4n.ObjId} {ep : Endpoint}
    (hE : st.objects[oid]? = some (.endpoint ep)) {isReceiveQ : Bool} {hd : SeLe4n.ThreadId}
    (hH : ep.headOf isReceiveQ = some hd) :
    ∃ tcb, st.objects[hd.toObjId]? = some (.tcb tcb) ∧
      (isReceiveQ = true → tcb.ipcState = .blockedOnReceive oid) ∧
      (isReceiveQ = false →
        tcb.ipcState = .blockedOnSend oid ∨ tcb.ipcState = .blockedOnCall oid) := by
  obtain ⟨hc, hd0, hside⟩ := Endpoint.headOf_some hH
  obtain ⟨q, hq⟩ := hConsist.epRing hE
  have h0 : ep.waitHeadCode ≠ 0 := by rw [hc]; exact hd0
  obtain ⟨tcb, hT, hW⟩ := (hq.2 hd.word).mp (hc ▸ hq.word_mem h0)
  refine ⟨tcb, hT, fun hr => ?_, fun hr => ?_⟩ <;>
    rcases hConsist.epWaiter hE hT hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1
  · subst hr; rw [hside] at h2; cases h2
  · subst hr; rw [hside] at h2; cases h2
  · exact h1

/-- V3-J-head, WS-WQ: **an endpoint's first waiter waits there, on its side**: the
first receiver is blocked receiving on the endpoint, the first sender is
blocked sending or calling on it.  No longer an invariant of its own: the wait
rings imply it (`waitRingsConsistent.queueHeadBlockedConsistent`). -/
def queueHeadBlockedConsistent (st : SystemState) : Prop :=
  ∀ (epId : SeLe4n.ObjId) (ep : Endpoint) (hd : SeLe4n.ThreadId) (tcb : TCB),
    st.objects[epId]? = some (.endpoint ep) →
    st.objects[hd.toObjId]? = some (.tcb tcb) →
    (ep.recvHead = some hd → tcb.ipcState = .blockedOnReceive epId) ∧
    (ep.sendHead = some hd →
      tcb.ipcState = .blockedOnSend epId ∨ tcb.ipcState = .blockedOnCall epId)

/-- The wait rings place every endpoint's first waiter on its side. -/
theorem waitRingsConsistent.queueHeadBlockedConsistent {st : SystemState}
    (hConsist : waitRingsConsistent st) : SeLe4n.Kernel.queueHeadBlockedConsistent st := by
  intro epId ep hd tcb hE hT
  refine ⟨fun hH => ?_, fun hH => ?_⟩
  · obtain ⟨t, ht, hr, -⟩ := hConsist.epHead_waits hE (isReceiveQ := true) hH
    rw [hT] at ht; cases ht; exact hr rfl
  · obtain ⟨t, ht, -, hs⟩ := hConsist.epHead_waits hE (isReceiveQ := false) hH
    rw [hT] at ht; cases ht; exact hs rfl

-- ============================================================================
-- Notification uniqueness (F-12 / WS-D4 / WS-G7)
-- ============================================================================

-- WS-RC R4.C close-out (Phase C2.c4): the historical state-level
-- `uniqueWaiters` predicate and its discharge helpers were deleted.  Since
-- WS-ZA ZA4.4 a notification's waiters are an intrusive queue through the
-- TCBs, and a thread's membership is its own `ipcState`
-- (`waitRingsConsistent`), so it cannot be queued twice.

/-- WS-SM SM6.D (PR #822 review): **bidirectional** consistency between a TCB's
`replyObject` forward link and the Reply object's `caller` back-link.  The public
`.reply` path resolves authority through `reply.caller`, and `consumeCallerReply`
clears `tcb.replyObject`, so the two must stay reciprocal — without this conjunct
`ipcInvariantFull` would admit a state where a TCB points at an absent/different
Reply, or a `reply.caller` is not reciprocated, letting a stale reply cap act on
or erase the wrong outstanding reply link.  Two directions:

* **forward** (`tcb.replyObject = some rid` ⇒ the Reply exists and names this TCB);
* **backward** (`reply.caller = some tid` ⇒ that TCB exists, points back, **and is
  `blockedOnReply`** — the only state from which the public `.reply` path can
  consume it; without this the invariant would admit a Reply linked to a `.ready`
  caller that `.reply` then rejects, leaving the Reply in-use and unconsumable).

Established by `linkCallerReply` (sets both fields reciprocally on a `blockedOnReply`
caller, fail-closed on an in-use reply) and preserved by `consumeCallerReply`
(clears both reciprocally); all other IPC transitions frame it (they touch neither
field nor a linked caller's IPC state). -/
def replyCallerLinkageReciprocal (st : SystemState) : Prop :=
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.replyObject = some rid →
      ∃ r, st.objects[rid.toObjId]? = some (.reply r) ∧ r.caller = some tid) ∧
  (∀ (rid : SeLe4n.ReplyId) (r : Reply) (tid : SeLe4n.ThreadId),
      st.objects[rid.toObjId]? = some (.reply r) →
      r.caller = some tid →
      ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.replyObject = some rid ∧
        ∃ (ep : SeLe4n.ObjId),
          tcb.ipcState = .blockedOnReply ep)

/-- WS-SM SM6.D (#7.4 / IPC de-threading D2): the **third clause** of
`replyCallerLinkage`, as a first-class predicate — every `.blockedOnReply` caller
already carries a `replyObject`.  Named separately so the bundle's per-transition
preservation can *concretely establish* it (rather than threading it), via a reusable
frame family (`blockedOnReplyHasReplyObject_*`), and so consumers get a named
projection.  The #7 D6 fold links the caller's reply atomically with the blocking
store, so this holds at the transition boundary. -/
def blockedOnReplyHasReplyObject (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
      (ep : SeLe4n.ObjId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.ipcState = .blockedOnReply ep →
      ∃ rid, tcb.replyObject = some rid

/-- WS-SM SM6.D (#7.4): `replyCallerLinkage` = the bidirectional reciprocity
(`replyCallerLinkageReciprocal`) **plus** the forward guarantee that every
`.blockedOnReply` caller already carries a `replyObject` (`blockedOnReplyHasReplyObject`).
The #7 D6 fold links the caller's reply object **atomically** with the blocking store
(inside `endpointCall` / `endpointCallOnCore` / `endpointReceiveDual{,OnCore}`), so
`blockedOnReply ⇒ replyObject` now holds at the **transition boundary**, not merely at
syscall boundaries — closing the false-assurance gap where `ipcInvariantFull` (whose
14th conjunct this is) admitted a `.blockedOnReply` caller with no Reply object to answer
it (a thread blocked forever, since the public `.reply` path resolves authority through
`reply.caller`).  The reciprocal clauses are factored out because they are the strongest
invariant that survives the fold's intermediate state (post-blocking-store, pre-link):
there the caller is `.blockedOnReply` yet not-yet-linked, so the third clause is
momentarily false while reciprocity holds. -/
def replyCallerLinkage (st : SystemState) : Prop :=
  replyCallerLinkageReciprocal st ∧ blockedOnReplyHasReplyObject st

/-- WS-SM SM6.D (#7.4 / IPC de-threading D2, **consumer**): the safety property the
strengthened `replyCallerLinkage` *delivers* — **every `.blockedOnReply` caller is
answerable**.  Combining the third clause (`blockedOnReply ⇒ replyObject`) with the
forward reciprocal clause (`replyObject ⇒ the Reply exists and names this TCB back`)
shows that a blocked caller always has a concrete backing Reply object that names it,
so the public `.reply` path (which resolves authority through `reply.caller`) can always
answer it.  This is the formal statement of "no thread blocks forever on an unanswerable
reply" — the false-assurance gap #7.4 closed, now cashed in as a usable lemma rather than
a write-only invariant. -/
theorem blockedOnReply_caller_is_answerable (st : SystemState)
    (h : replyCallerLinkage st)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (ep : SeLe4n.ObjId) 
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hBlk : tcb.ipcState = .blockedOnReply ep) :
    ∃ (rid : SeLe4n.ReplyId) (r : Reply),
      tcb.replyObject = some rid ∧
      st.objects[rid.toObjId]? = some (.reply r) ∧ r.caller = some tid := by
  obtain ⟨rid, hRep⟩ := h.2 tid tcb ep hTcb hBlk
  obtain ⟨r, hr, hrc⟩ := h.1.1 tid tcb rid hTcb hRep
  exact ⟨rid, r, hRep, hr, hrc⟩

/-- WS-RR RR7.22 (residual), the **contrapositive** consumer of the same
reciprocity: a thread that is *not* `.blockedOnReply` holds no Reply object.

Clause 1 of the reciprocal turns a held `replyObject` into a Reply naming this
thread back, and clause 2 turns that Reply into the thread being
`.blockedOnReply` — so holding one and not being blocked on it is contradictory.
This is what lets a transition that moves a thread out of a blocking state
(cancellation, timeout) discharge the "holds no reply" side conditions of the
reply-linkage and donation-owner frames from the bundle it already has, rather
than carrying them as extra hypotheses. -/
theorem replyObject_none_of_not_blockedOnReply (st : SystemState)
    (h : replyCallerLinkage st) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hNot : ∀ ep, tcb.ipcState ≠ .blockedOnReply ep) :
    tcb.replyObject = none := by
  cases hRO : tcb.replyObject with
  | none => rfl
  | some rid =>
    exfalso
    obtain ⟨r, hr, hrc⟩ := h.1.1 tid tcb rid hTcb hRO
    obtain ⟨tcb', hTcb', _, ep, hBlk⟩ := h.1.2 rid r tid hr hrc
    rw [hTcb] at hTcb'
    have hx : tcb' = tcb := (KernelObject.tcb.inj (Option.some.inj hTcb')).symm
    rw [hx] at hBlk
    exact hNot ep hBlk

/-- WS-SM SM6.D (PR #822 review 6J9Kjg/6J9Kp6): a server-first receive **stash**
(`TCB.pendingReceiveReply`) is well-formed — it occurs only on a TCB that is still
`.blockedOnReceive` (the only state in which the server is awaiting its next `Call`
to link the Reply), and it names an **existing free** Reply object (`reply.caller =
none`).  Without this conjunct `ipcInvariantFull` admits a blocked receiver stashing
an absent or already-linked Reply, which a later server-first `Call` (the folded
`linkServerStashedReply`) then rejects with `.replyCapInvalid` while the receive stays pending.  Operationally
already maintained: `resolveRecvReplyId` only stashes a free, present `rid`, and
exit from `.blockedOnReceive` clears the stash (v0.31.111 / `replyIsStashed`); this
conjunct *states* it.  The second clause states the stash is **injective** (no two
blocked receivers stash the same Reply id) — see its inline note. -/
def pendingReceiveReplyWellFormed (st : SystemState) : Prop :=
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
    st.getTcb? tid = some tcb →
    tcb.pendingReceiveReply = some rid →
    (∃ ep, tcb.ipcState = .blockedOnReceive ep) ∧
    (∃ r, st.getReply? rid = some r ∧ r.caller = none)) ∧
  -- WS-SM SM6.D (PR #822 review): the stash is **injective** — at most one blocked
  -- receiver stashes any given Reply id.  Without this a model state could have two
  -- blocked servers stashing the same `rid`; a server-first `Call` linking one
  -- (the folded `linkServerStashedReply` → `linkCallerReply`, which consumes `reply.caller`) would
  -- silently invalidate the other's stash, so its later `Call` fails closed
  -- `.replyCapInvalid` while its receive completes.  Operationally maintained by
  -- `resolveRecvReplyId` (it stashes only an un-stashed `rid`, `!replyIsStashed`).
  (∀ (tid₁ tid₂ : SeLe4n.ThreadId) (tcb₁ tcb₂ : TCB) (rid : SeLe4n.ReplyId),
    st.getTcb? tid₁ = some tcb₁ → st.getTcb? tid₂ = some tcb₂ →
    tcb₁.pendingReceiveReply = some rid → tcb₂.pendingReceiveReply = some rid →
    tid₁ = tid₂) ∧
  -- **Every stash is recorded on its Reply** (`Reply.stasherCode`, seL4-MCS's
  -- `reply->replyTCB`): the receiver a stash names is the stasher its Reply
  -- records.  Only this direction is stated, so the record is cleared lazily —
  -- a receiver's stash cleared on its own side (a wake, a cancel, a link) leaves
  -- the Reply naming it, and every reader re-checks the named thread
  -- (`SystemState.replyStashedAt`), which this clause makes exact
  -- (`replyStashedAt_eq_replyIsStashed`).  A carved Reply records no one, and no
  -- stash names a key before a Reply is carved there; a record naming a thread
  -- id whose TCB is retired and later recarved stays exact, because a recarved
  -- TCB stashes nothing until its first stash, which rewrites the record.
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
    st.getTcb? tid = some tcb → tcb.pendingReceiveReply = some rid →
    ∃ r, st.getReply? rid = some r ∧ SeLe4n.ThreadId.linkIs r.stasherCode tid = true)

/-- WS-ZA ZA4.5: the stash reads TCBs' IPC state and stash field and Reply
objects, none of which a run-queue write touches. -/
theorem pendingReceiveReplyWellFormed_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (hA : st'.objectsAgreeOffRunLinks st) (h : pendingReceiveReplyWellFormed st) :
    pendingReceiveReplyWellFormed st' := by
  have back : ∀ {t : SeLe4n.ThreadId} {tcb' : TCB}, st'.getTcb? t = some tcb' →
      ∃ tcb, st.getTcb? t = some tcb ∧ tcb'.ipcState = tcb.ipcState ∧
        tcb'.pendingReceiveReply = tcb.pendingReceiveReply := by
    intro t tcb' hT
    have hT' := (SystemState.getTcb?_eq_some_iff _ t tcb').mp hT
    run_links_back hA at tcb' hT'
    exact ⟨tcb', (SystemState.getTcb?_eq_some_iff _ t tcb').mpr hT', rfl, rfl⟩
  refine ⟨fun tid tcb' rid hT hP => ?_, fun t1 t2 c1 c2 rid h1 h2 p1 p2 => ?_,
    fun tid tcb' rid hT hP => ?_⟩
  · obtain ⟨tcb, hT0, hI, hP0⟩ := back hT
    obtain ⟨⟨ep, hEp⟩, ⟨r, hr, hc⟩⟩ := h.1 tid tcb rid hT0 (hP0 ▸ hP)
    exact ⟨⟨ep, hI.trans hEp⟩, ⟨r, (hA.getReply? rid).trans hr, hc⟩⟩
  · obtain ⟨d1, h1', _, q1⟩ := back h1
    obtain ⟨d2, h2', _, q2⟩ := back h2
    exact h.2.1 t1 t2 d1 d2 rid h1' h2' (q1 ▸ p1) (q2 ▸ p2)
  · obtain ⟨tcb, hT0, _, hP0⟩ := back hT
    obtain ⟨r, hr, hs⟩ := h.2.2 tid tcb rid hT0 (hP0 ▸ hP)
    exact ⟨r, (hA.getReply? rid).trans hr, hs⟩

/-- WS-ZA ZA4.4: a rewrite of notification-queue links keeps every TCB's IPC
state and stashed reply, and every Reply. -/
theorem pendingReceiveReplyWellFormed_of_ntfnLinksRewritten {st st' : SystemState}
    (hA : ntfnLinksRewritten st st') (h : pendingReceiveReplyWellFormed st) :
    pendingReceiveReplyWellFormed st' := by
  have back : ∀ {t : SeLe4n.ThreadId} {tcb' : TCB}, st'.getTcb? t = some tcb' →
      ∃ tcb, st.getTcb? t = some tcb ∧ tcb'.ipcState = tcb.ipcState ∧
        tcb'.pendingReceiveReply = tcb.pendingReceiveReply := by
    intro t tcb' hT
    have hT' := (SystemState.getTcb?_eq_some_iff _ t tcb').mp hT
    ntfn_links_back hA at tcb' hT'
    exact ⟨tcb', (SystemState.getTcb?_eq_some_iff _ t tcb').mpr hT', rfl, rfl⟩
  refine ⟨fun tid tcb' rid hT hP => ?_, fun t1 t2 c1 c2 rid h1 h2 p1 p2 => ?_,
    fun tid tcb' rid hT hP => ?_⟩
  · obtain ⟨tcb, hT0, hI, hP0⟩ := back hT
    obtain ⟨⟨ep, hEp⟩, ⟨r, hr, hc⟩⟩ := h.1 tid tcb rid hT0 (hP0 ▸ hP)
    exact ⟨⟨ep, hI.trans hEp⟩, ⟨r, (hA.getReply? rid).trans hr, hc⟩⟩
  · obtain ⟨d1, h1', _, q1⟩ := back h1
    obtain ⟨d2, h2', _, q2⟩ := back h2
    exact h.2.1 t1 t2 d1 d2 rid h1' h2' (q1 ▸ p1) (q2 ▸ p2)
  · obtain ⟨tcb, hT0, _, hP0⟩ := back hT
    obtain ⟨r, hr, hs⟩ := h.2.2 tid tcb rid hT0 (hP0 ▸ hP)
    exact ⟨r, (hA.getReply? rid).trans hr, hs⟩

/-- **The recorded stasher answers the whole-table scan.**  On a state whose
stashes are all recorded (`pendingReceiveReplyWellFormed`'s third clause), the
`O(1)` read of the Reply's recorded stasher, re-checked against that thread
(`SystemState.replyStashedAt`), is exactly `replyIsStashed`'s scan of every
object: a thread blocked receiving with this reply stashed is the one the Reply
records, and the one it records stashes it when the re-check passes.  So every
stash admission and every stashed-reply check reads the field and keeps the
scan's meaning on every state the bundle holds of. -/
theorem replyStashedAt_eq_replyIsStashed {st : SystemState}
    (hObjInv : st.objects.invExt) (h : pendingReceiveReplyWellFormed st)
    {rid : SeLe4n.ReplyId} {r : Reply} (hR : st.getReply? rid = some r) :
    st.replyStashedAt rid r = st.replyIsStashed rid := by
  have hTest : ∀ t : TCB, (t.ipcStateCode == 1 && SeLe4n.ReplyId.linkIs t.pendingReceiveReplyCode rid) =
      (match t.ipcState with
        | .blockedOnReceive _ => t.pendingReceiveReply == some rid
        | _ => false) := by
    intro t
    have hp : (SeLe4n.ReplyId.linkIs t.pendingReceiveReplyCode rid) = (t.pendingReceiveReply == some rid) :=
      SeLe4n.ReplyId.linkIs_eq_beq _ _
    rw [hp]
    by_cases h1 : t.ipcStateCode = 1
    · obtain ⟨e, he⟩ := (TCB.ipcStateCode_eq_one_iff t).1 h1
      rw [he]; simp [h1]
    · have hn : ∀ e, t.ipcState ≠ .blockedOnReceive e :=
        fun e he => h1 ((TCB.ipcStateCode_eq_one_iff t).2 ⟨e, he⟩)
      have h1' : (t.ipcStateCode == 1) = false := by simpa using h1
      rw [h1', Bool.false_and]
      cases hs : t.ipcState with
      | blockedOnReceive e => exact absurd hs (hn e)
      | _ => rfl
  apply Bool.eq_iff_iff.mpr
  unfold SystemState.replyIsStashed
  change _ ↔ st.objects.fold false (fun acc k v => acc || (fun (_ : SeLe4n.ObjId) (obj : KernelObject) =>
      match obj with
        | .tcb t =>
            match t.ipcState with
            | .blockedOnReceive _ => t.pendingReceiveReply == some rid
            | _ => false
        | _ => false) k v) = true
  rw [ObjectStore.fold_or_false_iff _ _ hObjInv]
  constructor
  · unfold SystemState.replyStashedAt
    intro hA
    split at hA
    · cases hA
    · split at hA
      · next t hT =>
        refine ⟨_, .tcb t, (SystemState.getTcb?_eq_some_iff _ _ _).mp hT, ?_⟩
        · simp only; rw [← hTest]; exact hA
      · cases hA
  · rintro ⟨k, v, hG, hP⟩
    cases v with
    | tcb t =>
      simp only at hP
      rw [← hTest] at hP
      simp only [Bool.and_eq_true, beq_iff_eq] at hP
      obtain ⟨hI, hPc⟩ := hP
      have hTcb : st.getTcb? (ThreadId.ofObjId k) = some t := by
        rw [SystemState.getTcb?_eq_some_iff, ThreadId.toObjId_ofObjId]; exact hG
      have hStash : t.pendingReceiveReply = some rid := (SeLe4n.ReplyId.linkIs_iff _ _).mp hPc
      obtain ⟨r', hR', hS⟩ := h.2.2 _ t rid hTcb hStash
      rw [hR] at hR'; cases hR'
      rw [SystemState.replyStashedAt_of_linkIs st rid _ hS, hTcb]
      simp [hI, hPc]
    | _ => simp at hP

/-- **A stash is live on its reply's own record**: a receiver stashing `rid`
is the stasher the reply records (`pendingReceiveReplyWellFormed`'s record
clause), blocked receiving with it, so the reply's one-field test answers that it
is stashed (`SystemState.replyStashedAt`).  What lets the final-delete retire
read a reply's stash off the reply. -/
theorem pendingReceiveReplyWellFormed.stashedAt {st : SystemState}
    (h : pendingReceiveReplyWellFormed st) {tid : SeLe4n.ThreadId} {tcb : TCB}
    {rid : SeLe4n.ReplyId} (hT : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hP : tcb.pendingReceiveReply = some rid) :
    ∃ r, st.objects[rid.toObjId]? = some (.reply r) ∧ st.replyStashedAt rid r = true := by
  have hG : st.getTcb? tid = some tcb := (SystemState.getTcb?_eq_some_iff st tid tcb).mpr hT
  obtain ⟨⟨ep, hB⟩, -⟩ := h.1 tid tcb rid hG hP
  obtain ⟨r, hR, hS⟩ := h.2.2 tid tcb rid hG hP
  refine ⟨r, (SystemState.getReply?_eq_some_iff st rid r).mp hR, ?_⟩
  have hs : tcb.ipcStateCode = 1 := (TCB.ipcStateCode_eq_one_iff tcb).2 ⟨_, hB⟩
  have hp : SeLe4n.ReplyId.linkIs tcb.pendingReceiveReplyCode rid = true :=
    (SeLe4n.ReplyId.linkIs_iff _ _).mpr hP
  rw [SystemState.replyStashedAt_of_linkIs st rid r hS, hG]
  simp [hs, hp]

/-- WS-SM SM6.E: `ipcInvariant` reads only the object store, so any
transition that leaves the object store unchanged frames it (the cross-core
deschedule, the replenishment migration, per-core scheduler-queue edits). -/
theorem ipcInvariant_of_objects_eq {st st' : SystemState}
    (hObjs : st'.objects = st.objects) (h : ipcInvariant st) :
    ipcInvariant st' := by
  intro oid ntfn hL
  exact h oid ntfn (hObjs ▸ hL)

/-- WS-ZA ZA4.5: a step that writes only run-queue links keeps every
notification. -/
theorem ipcInvariant_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (hA : st'.objectsAgreeOffRunLinks st) (h : ipcInvariant st) : ipcInvariant st' :=
  fun oid ntfn hL => h oid ntfn (hA.get_notification_iff.mp hL)

open SeLe4n.Model.SystemState in
/-- WS-ZA ZA4.7: the IPC/scheduler contract reads each thread's `ipcState` and
the run queue, so a step that writes only fields outside the IPC read view and
leaves the scheduler alone keeps it. -/
theorem ipcSchedulerContractPredicates_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (hA : st'.objectsAgreeOffRunLinks st) (hS : st'.scheduler = st.scheduler)
    (h : ipcSchedulerContractPredicates st) : ipcSchedulerContractPredicates st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tid tcb hT; run_links_back hA at tcb hT; rw [hS]; exact h1 tid tcb hT
  · intro tid tcb e hT; run_links_back hA at tcb hT; rw [hS]; exact h2 tid tcb e hT
  · intro tid tcb e hT; run_links_back hA at tcb hT; rw [hS]; exact h3 tid tcb e hT
  · intro tid tcb e hT; run_links_back hA at tcb hT; rw [hS]; exact h4 tid tcb e hT
  · intro tid tcb e hT; run_links_back hA at tcb hT; rw [hS]; exact h5 tid tcb e hT
  · intro tid tcb e hT; run_links_back hA at tcb hT; rw [hS]; exact h6 tid tcb e hT

open SeLe4n.Model.SystemState in
/-- WS-ZA ZA4.7: a property of every delivered message survives a step that
writes only fields outside the IPC read view. -/
theorem pendingMessagesSatisfy_of_objectsAgreeOffRunLinks {P : IpcMessage → Prop}
    {st st' : SystemState} (hA : st'.objectsAgreeOffRunLinks st)
    (h : pendingMessagesSatisfy P st) : pendingMessagesSatisfy P st' := by
  intro tid tcb m hT hm
  run_links_back hA at tcb hT
  exact h tid tcb m hT hm

open SeLe4n.Model.SystemState in
/-- WS-ZA ZA4.7: blocked threads' empty message slots survive a step that
writes only fields outside the IPC read view (`ipcState` and `pendingMessage`
are inside it). -/
theorem blockedThreadsPendingMessageConsistent_of_objectsAgreeOffRunLinks
    {st st' : SystemState} (hA : st'.objectsAgreeOffRunLinks st)
    (h : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent st' := by
  intro tid tcb hT
  run_links_back hA at tcb hT
  exact h tid tcb hT

theorem allPendingMessagesBounded_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (hA : st'.objectsAgreeOffRunLinks st) (h : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' :=
  pendingMessagesSatisfy_of_objectsAgreeOffRunLinks hA h

/-- WS-ZA ZA4.5: badge well-formedness across stores that agree off the
run-queue links (notifications and every object's slots are untouched). -/
theorem badgeWellFormed_of_objectsAgreeOffRunLinks {s1 s2 : SystemState}
    (hA : s2.objectsAgreeOffRunLinks s1) (h : badgeWellFormed s1) : badgeWellFormed s2 :=
  ⟨fun oid n b hO hb => h.1 oid n b (hA.get_notification_iff.mp hO) hb,
   capabilityBadgesWellFormed_of_slotCap_back h.2 fun _ _ hO =>
     let ⟨o, ho, hs, _⟩ := hA.slots_back hO; ⟨o, ho, hs⟩⟩

/-- WS-ZA ZA4.7: the scheduler bundle reads the scheduler and whether the
current thread's TCB exists. -/
theorem schedulerInvariantBundle_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (hA : st'.objectsAgreeOffRunLinks st) (hS : st'.scheduler = st.scheduler)
    (h : schedulerInvariantBundle st) : schedulerInvariantBundle st' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hS ▸ h1, hS ▸ h2, ?_⟩
  unfold currentThreadValid at h3 ⊢
  rw [hS]
  cases hC : st.scheduler.currentOnCore bootCoreId with
  | none => trivial
  | some x => rw [hC] at h3; exact hA.exists_tcb_iff.mpr h3

-- ============================================================================
-- WS-SM SM6.D (#7.1 fold): upstream reply-link / server-first-stash frames.
--
-- The #7 receive fold folds reply-linking into `endpointReceiveDual`: the Call
-- branch threads `SystemState.linkCallerReply` (a `.reply` write then a `.tcb`
-- `replyObject` write) and the no-sender branch writes the server-first stash
-- (a `.tcb` `pendingReceiveReply` write).  None of those fields is read by any
-- *structural* conjunct, so each new store frames every structural conjunct.
-- These bare frames live here (upstream of every per-conjunct preservation file)
-- so each consumer re-points its `endpointReceiveDual` proof to a named frame
-- rather than re-deriving the store semantics inline.
-- ============================================================================

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.1 fold): storing any object that is **not** a `.notification`
preserves `ipcInvariant` (notification well-formedness reads only `.notification`
objects, and the stored slot post-store holds a non-notification).  The fold's
`linkCallerReply` (`.reply` then `.tcb`) and server-first stash (`.tcb`) are all
non-notification stores. -/
theorem storeObject_preserves_ipcInvariant_of_ne_notification
    (st st' : SystemState) (id : SeLe4n.ObjId) (obj : KernelObject)
    (hNotNtfn : ∀ n, obj ≠ .notification n)
    (hInv : ipcInvariant st) (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st')) :
    ipcInvariant st' := by
  intro oid ntfn hObj
  by_cases hNe : oid = id
  · rw [hNe, storeObject_objects_eq st st' id obj hObjInv hStore] at hObj
    exact absurd (Option.some.inj hObj) (hNotNtfn ntfn)
  · exact hInv oid ntfn (by rwa [storeObject_objects_ne st st' id oid obj hNe hObjInv hStore] at hObj)

/-- **A property every one-Reply store keeps survives the record of a reply's
stasher** — the record is the identity or exactly that store
(`SystemState.recordReplyStasher_eq_or`), so each bundle reads it through the
Reply-store lemma it already has. -/
theorem recordReplyStasher_of_store {P : SystemState → Prop} {st : SystemState} {code : UInt64}
    {recv : SeLe4n.ThreadId} (hP : P st)
    (hStore : ∀ (rid : SeLe4n.ReplyId) (r : Reply) (st' : SystemState),
      st.objects[rid.toObjId]? = some (.reply r) →
      storeObject rid.toObjId (.reply { r with stasherCode := recv.word }) st = .ok ((), st') →
      P st') :
    P (st.recordReplyStasher code recv) := by
  rcases SystemState.recordReplyStasher_eq_or st code recv with h | ⟨rid, r, _, hR, hS⟩
  · rw [h]; exact hP
  · exact hStore rid r _ hR hS

/-- A property read off thread objects alone survives the record. -/
theorem recordReplyStasher_of_tcbs {P : SystemState → Prop} {st : SystemState} {code : UInt64}
    {recv : SeLe4n.ThreadId} (hObjInv : st.objects.invExt)
    (hTcbs : ∀ st' : SystemState, (∀ (x : SeLe4n.ObjId) (t : TCB),
        st'.objects[x]? = some (.tcb t) ↔ st.objects[x]? = some (.tcb t)) → P st') :
    P (st.recordReplyStasher code recv) :=
  hTcbs _ (fun _ _ => SystemState.recordReplyStasher_getElem?_tcb_iff st code recv hObjInv)

/-- The record of a reply's stasher writes no notification. -/
theorem ipcInvariant_of_recordReplyStasher {st : SystemState} {code : UInt64}
    {recv : SeLe4n.ThreadId} (hObjInv : st.objects.invExt) (hInv : ipcInvariant st) :
    ipcInvariant (st.recordReplyStasher code recv) := by
  rcases SystemState.recordReplyStasher_eq_or st code recv with h | ⟨_, _, _, _, hS⟩
  · rw [h]; exact hInv
  · exact storeObject_preserves_ipcInvariant_of_ne_notification _ _ _ _
      (fun _ => by exact KernelObject.noConfusion) hInv hObjInv hS

-- **WS-RR RR8.16 (`v0.35.200`)**: `linkCallerReply_preserves_objects_invExt`
-- moved to `Model/State.lean`, beside the primitive it frames.  It is built from
-- `linkReply_preserves_objects_invExt` and `storeObject_preserves_objects_invExt`
-- and mentions nothing of this layer, and `linkCallerReply_kindPreservingWrite`
-- -- which lives at the model, where the relation does -- needs it: *when a
-- question has one owner and an asker that cannot see it, the owner is in the
-- wrong layer.*  Consumers here read it unchanged; the name did not move.

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` preserves the notification
well-formedness conjunct `ipcInvariant` — both its `.reply` and `.tcb` stores are
non-notification (cf. `storeObject_preserves_ipcInvariant_of_ne_notification`). -/
theorem linkCallerReply_preserves_ipcInvariant
    (st st' : SystemState) (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hInv : ipcInvariant st) (hObjInv : st.objects.invExt)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    ipcInvariant st' := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hObjInv1 := linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    have hInv1 : ipcInvariant st1 := by
      unfold linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hLink; simp at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · exact storeObject_preserves_ipcInvariant_of_ne_notification st st1 rid.toObjId
            (.reply { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) (fun _ => by exact KernelObject.noConfusion)
            hInv hObjInv hLink
        · simp at hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact storeObject_preserves_ipcInvariant_of_ne_notification st1 st' caller.toObjId
          (.tcb { tcb with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) }) (fun _ => by exact KernelObject.noConfusion)
          hInv1 hObjInv1 hStep
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` leaves the scheduler unchanged (both
its stores are `storeObject`, which does not touch the scheduler). -/
theorem linkCallerReply_scheduler_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    st'.scheduler = st.scheduler := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hSched1 : st1.scheduler = st.scheduler := by
      unfold linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hLink; simp at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · exact storeObject_scheduler_eq st st1 rid.toObjId _ hLink
        · simp at hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact (storeObject_scheduler_eq st1 st' caller.toObjId _ hStep).trans hSched1
      · simp at hStep

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.1 fold): `linkCallerReply` leaves the machine unchanged (both
its stores are `storeObject`, which does not touch the machine registers). -/
theorem linkCallerReply_machine_eq (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hStep : linkCallerReply caller rid st = .ok ((), st')) :
    st'.machine = st.machine := by
  unfold linkCallerReply at hStep
  cases hLink : linkReply rid caller st with
  | error e => simp [hLink] at hStep
  | ok p1 =>
    obtain ⟨_, st1⟩ := p1
    simp only [hLink] at hStep
    have hMach1 : st1.machine = st.machine := by
      unfold linkReply at hLink
      cases hGetR : st.getReply? rid with
      | none => rw [hGetR] at hLink; simp at hLink
      | some r =>
        simp only [hGetR] at hLink
        split at hLink
        · exact storeObject_machine_eq st st1 rid.toObjId _ hLink
        · simp at hLink
    cases hT : st1.getTcb? caller with
    | none => simp [hT] at hStep
    | some tcb =>
      simp only [hT] at hStep
      split at hStep
      · exact (storeObject_machine_eq st1 st' caller.toObjId _ hStep).trans hMach1
      · simp at hStep

open SeLe4n.Model.SystemState in
-- **WS-RR RR8.16 (`v0.35.200`)**: `linkServerStashedReply_preserves_objects_invExt`
-- moved to `Model/State.lean` with its `linkCallerReply` sibling, and for the
-- same reason.  Consumers here read it unchanged.

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` preserves `ipcInvariant` — both
its sub-stores are non-notification (the `linkCallerReply` reply/TCB stores and the
`pendingReceiveReply` TCB store). -/
theorem linkServerStashedReply_preserves_ipcInvariant
    (st st' : SystemState) (caller server : SeLe4n.ThreadId)
    (hInv : ipcInvariant st) (hObjInv : st.objects.invExt)
    (hStep : linkServerStashedReply caller server st = .ok ((), st')) :
    ipcInvariant st' := by
  replace hStep := linkServerStashedReply_core hStep
  unfold linkServerStashedReplyCore at hStep
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    cases hLink : linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hInv1 := linkCallerReply_preserves_ipcInvariant st st1 caller rid hInv hObjInv hLink
      have hObjInv1 := linkCallerReply_preserves_objects_invExt st st1 caller rid hObjInv hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hInv1
      | some sTcb =>
        simp only [hT] at hStep
        exact storeObject_preserves_ipcInvariant_of_ne_notification st1 st' server.toObjId
          (.tcb { sTcb with pendingReceiveReplyCode := 0 }) (fun _ => by exact KernelObject.noConfusion)
          hInv1 hObjInv1 hStep

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` leaves the scheduler unchanged
(every sub-store is `storeObject`, which does not touch the scheduler). -/
theorem linkServerStashedReply_scheduler_eq (st st' : SystemState)
    (caller server : SeLe4n.ThreadId)
    (hStep : linkServerStashedReply caller server st = .ok ((), st')) :
    st'.scheduler = st.scheduler := by
  replace hStep := linkServerStashedReply_core hStep
  unfold linkServerStashedReplyCore at hStep
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    cases hLink : linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hSched1 := linkCallerReply_scheduler_eq st st1 caller rid hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hSched1
      | some sTcb =>
        simp only [hT] at hStep
        exact (storeObject_scheduler_eq st1 st' server.toObjId _ hStep).trans hSched1

open SeLe4n.Model.SystemState in
/-- WS-SM SM6.D (#7.3 fold): `linkServerStashedReply` leaves the machine unchanged
(every sub-store is `storeObject`, which does not touch the machine registers). -/
theorem linkServerStashedReply_machine_eq (st st' : SystemState)
    (caller server : SeLe4n.ThreadId)
    (hStep : linkServerStashedReply caller server st = .ok ((), st')) :
    st'.machine = st.machine := by
  replace hStep := linkServerStashedReply_core hStep
  unfold linkServerStashedReplyCore at hStep
  cases hStash : (st.getTcb? server).bind (·.pendingReceiveReply) with
  | none => simp [hStash] at hStep
  | some rid =>
    simp only [hStash] at hStep
    cases hLink : linkCallerReply caller rid st with
    | error e => simp [hLink] at hStep
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      simp only [hLink] at hStep
      have hMach1 := linkCallerReply_machine_eq st st1 caller rid hLink
      cases hT : st1.getTcb? server with
      | none =>
        simp only [hT, Except.ok.injEq, Prod.mk.injEq] at hStep
        obtain ⟨_, hEq⟩ := hStep; subst hEq; exact hMach1
      | some sTcb =>
        simp only [hT] at hStep
        exact (storeObject_machine_eq st1 st' server.toObjId _ hStep).trans hMach1

-- WS-RC R4.C close-out: `notificationWait_preserves_uniqueWaiters` was
-- deleted along with the `uniqueWaiters` predicate it preserved.

-- ============================================================================
-- WS-G7: waitRingsConsistent — base case + documentation
-- ============================================================================

/-- WS-G7: The default (empty) state trivially satisfies `waitRingsConsistent`
because the object store is empty, so no notification objects exist. -/
theorem default_waitRingsConsistent :
    waitRingsConsistent (default : SystemState) := by
  have h : ∀ oid : SeLe4n.ObjId, (default : SystemState).objects[oid]? = none := by
    intro oid
    exact SystemState.default_objects_getElem? oid
  refine ⟨fun oid ntfn hObj => ?_, fun tid tcb _ hObj _ => ?_, fun tid tcb hObj _ _ => ?_,
    fun oid ep hObj => ?_, fun tid tcb _ hObj _ => ?_⟩
  all_goals (rw [h] at hObj; exact absurd hObj (by simp))

/-! ### WS-G7: Preservation path for `waitRingsConsistent`

`waitRingsConsistent` is the bridging invariant behind the O(1)
duplicate-wait check in `notificationWait` and the head wake in
`notificationSignal` (WS-ZA ZA4.4: the queue is linked through the TCBs).  Its
preservation across the kernel transitions:

1. **`notificationWait`** (block path): the park records the ring's first
   waiter once the waiter has joined and sets its `ipcState` to
   `.blockedOnNotification oid`; the link-in splices it into the ring behind
   every waiter of its priority or higher.  The caller is `.ready`, so it was
   in no ring.
2. **`notificationWait`** (badge path): the ring was empty (a pending badge
   and a waiter never coexist) and stays empty.
3. **`notificationSignal`** (wake path): the first waiter's successor leads
   the ring; the woken thread is `.ready` and the rings close over it.
4. **`notificationSignal`** (merge path): no ring changes.
5. **Cancellation and teardown** (`removeFromNotificationWaitQueue`): the
   rings close over the victim, wherever it waits.
6. **Other kernel operations** write no notification ring and change the
   `ipcState` only of threads not blocked on a notification.

The formal theorems: `notificationWait_preserves_waitRingsConsistent`,
`notificationSignal_preserves_waitRingsConsistent`,
`storeTcbIpcStateAndMessage_preserves_waitRingsConsistent`,
`endpointReply_preserves_waitRingsConsistent`,
`consumeCallerReply_preserves_waitRingsConsistent` and
`removeCallerReplyFrame_preserves_waitRingsConsistent`.  The base case
is `default_waitRingsConsistent`; the runtime check is
`waitRingsConsistentChecks` (`SeLe4n/Testing/InvariantChecks.lean`).
-/

-- ============================================================================
-- Notification operation ipcInvariant preservation (WS-E4 preparation)
-- ============================================================================

/-- notificationSignal result notification is well-formed.
    - Wake path (WS-ZA ZA4.4): the woken head's successor heads the queue;
      none left means idle, badge cleared.
    - Merge path: no waiters, active state with merged badge. -/
theorem notificationSignal_result_wellFormed_wake
    (ntfn : Notification) (next : Option SeLe4n.ThreadId) :
    notificationQueueWellFormed (ntfn.withHeadPopped next) := by
  unfold notificationQueueWellFormed Notification.withHeadPopped
  generalize SeLe4n.ThreadId.linkCode next = c
  by_cases hc : c = 0
  · subst hc; simp [SeLe4n.ThreadId.ofLinkCode]
  · simp [hc, SeLe4n.ThreadId.ofLinkCode]

/-- WS-WQ: a notification rewritten with a first waiter (`withWaitHead`) is
well formed: waiting with a nonempty ring, idle with an empty one, no badge. -/
theorem notificationQueueWellFormed_withWaitHead (ntfn : Notification) (c : UInt64) :
    notificationQueueWellFormed (ntfn.withWaitHead c) := by
  unfold notificationQueueWellFormed
  by_cases hc : c = 0
  · subst hc; simp [SeLe4n.ThreadId.ofLinkCode]
  · simp [hc, SeLe4n.ThreadId.ofLinkCode]

theorem notificationSignal_result_wellFormed_merge
    (mergedBadge : SeLe4n.Badge) (b : UInt64) (n : Notification) :
    notificationQueueWellFormed
      { state := .active,
        hasPendingBadge := true, pendingWord := mergedBadge, boundTCBCode := b,         taintTag0 := n.taintTag0, taintTag1 := n.taintTag1, taintTag2 := n.taintTag2, taintTag3 := n.taintTag3, taintTag4 := n.taintTag4, taintTag5 := n.taintTag5, taintTag6 := n.taintTag6, taintTag7 := n.taintTag7, taintCount := n.taintCount, taintSaturated := n.taintSaturated, schedContextCode := n.schedContextCode } := by
  unfold notificationQueueWellFormed; simp

/-- notificationWait result notification is well-formed (badge-consume path):
    idle state, empty queue, no badge. -/
theorem notificationWait_result_wellFormed_badge (b : UInt64) (n : Notification) :
    notificationQueueWellFormed
      { state := NotificationState.idle,
        hasPendingBadge := false, pendingWord := SeLe4n.Badge.zero, boundTCBCode := b,
        taintTag0 := n.taintTag0, taintTag1 := n.taintTag1, taintTag2 := n.taintTag2, taintTag3 := n.taintTag3, taintTag4 := n.taintTag4, taintTag5 := n.taintTag5, taintTag6 := n.taintTag6, taintTag7 := n.taintTag7, taintCount := n.taintCount, taintSaturated := n.taintSaturated, schedContextCode := n.schedContextCode } := by
  unfold notificationQueueWellFormed; simp

-- ============================================================================
-- WS-L3/L3-C: ipcState-queue consistency invariant
-- ============================================================================

/-- WS-L3/L3-C1: ipcState-endpoint consistency. If a thread's ipcState
references an endpoint (blockedOnSend, blockedOnReceive, or blockedOnCall),
that endpoint must exist in the system state. This captures the safety-
critical forward direction of L-G03: no thread can be blocked on a
nonexistent endpoint.

Design note: we use the "endpoint exists" form rather than the stronger
"thread is reachable from queue head" because: (1) it captures the key
safety property, (2) endpointQueuePopHead doesn't update ipcState, creating
a transient state where the thread is dequeued but still "blocked" until
the caller sets it to .ready, and (3) the existence form composes cleanly
with all queue and IPC operations.

**AN3-E.3 (IPC-M07) reachability scope note.** This predicate does not
directly append `∀ tid ∈ queue, st.objectIndex.contains tid.toObjId` —
the object-index reachability property is captured by the orthogonal
`objectIndexSetComplete` invariant (`SeLe4n.Model.State.objectIndexSetComplete`,
`∀ oid, st.objects[oid]? ≠ none → st.objectIndexSet.contains oid = true`),
composed with the wait rings (`waitRingsConsistent`), which place every
blocked thread on its endpoint's ring.  At every call site
where queue-member object-index reachability is needed, callers thread
these independent invariants; this separation is intentional (Option B
of the plan) because the invariants are preserved by disjoint means:
`ipcStateQueueConsistent` is preserved by every IPC operation that
modifies `ipcState`, while `objectIndexSetComplete` is preserved by
every operation that modifies `objects` or `objectIndexSet`.  Merging
them would force both to co-evolve in every preservation proof, which
would multiply the cascade size without tightening any safety
conclusion the combination already admits at call sites. -/
def ipcStateQueueConsistent (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    match tcb.ipcState with
    | .blockedOnSend epId =>
        ∃ ep, st.objects[epId]? = some (.endpoint ep)
    | .blockedOnReceive epId =>
        ∃ ep, st.objects[epId]? = some (.endpoint ep)
    | .blockedOnCall epId =>
        ∃ ep, st.objects[epId]? = some (.endpoint ep)
    | _ => True

/-- WS-ZA ZA4.5: a step writing only run-queue links keeps every blocked
thread's endpoint. -/
theorem ipcStateQueueConsistent_of_objectsAgreeOffRunLinks {st st' : SystemState}
    (hA : st'.objectsAgreeOffRunLinks st) (h : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid tcb hT
  run_links_back hA at tcb hT
  have hPre := h tid tcb hT
  revert hPre
  dsimp only [TCB.ipcState_mk, TCB.ofCodes_ipcCodes]
  split <;> intro hPre
  all_goals first
    | trivial
    | (obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hA.get_endpoint_iff.mpr hEp⟩)

/-- WS-ZA ZA4.4: a rewrite of notification-queue links keeps every TCB's IPC
state and every endpoint. -/
theorem ipcStateQueueConsistent_of_ntfnLinksRewritten {st st' : SystemState}
    (hA : ntfnLinksRewritten st st') (h : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent st' := by
  intro tid tcb hT
  ntfn_links_back hA at tcb hT
  have hPre := h tid tcb hT
  revert hPre
  dsimp only [TCB.ipcState_mk, TCB.ofCodes_ipcCodes]
  split <;> intro hPre
  all_goals first
    | trivial
    | (obtain ⟨ep, hEp⟩ := hPre; exact ⟨ep, hA.endpoint_iff.mpr hEp⟩)

-- ============================================================================
-- Z6-J: Blocked thread timeout consistency
-- ============================================================================

/-- Z6-J: Blocked thread timeout consistency invariant.

For every thread with `timeoutBudget = some scId`:
1. The referenced SchedContext exists in the object store
2. The thread's `ipcState` is one of the blocking states
   (blockedOnSend, blockedOnReceive, blockedOnCall, blockedOnReply)

This prevents dangling timeout references and ensures `timeoutBlockedThreads`
only encounters valid state when scanning for timed-out threads.

Note: In Z6, `timeoutBudget` defaults to `none` (timeout metadata is deferred
to Z7 donation). This invariant is trivially satisfied when all threads have
`timeoutBudget = none`, which is the case for Z6. The invariant definition is
provided here for completeness and future Z7 integration. -/
def blockedThreadTimeoutConsistent (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (scId : SeLe4n.SchedContextId),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.timeoutBudget = some scId →
    -- (1) The SchedContext exists
    (∃ sc, st.objects[scId.toObjId]? = some (.schedContext sc)) ∧
    -- (2) The thread is in a blocking IPC state
    (match tcb.ipcState with
     | .blockedOnSend _ | .blockedOnReceive _ | .blockedOnCall _ | .blockedOnReply _ => True
     | _ => False)

/-- Z6-J: Any state where all timeoutBudget fields are `none` trivially
satisfies `blockedThreadTimeoutConsistent`. This covers all states in Z6
since timeout metadata is not set until Z7 donation. -/
theorem blockedThreadTimeoutConsistent_of_all_none
    (st : SystemState)
    (hNone : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.timeoutBudget = none) :
    blockedThreadTimeoutConsistent st := by
  intro tid tcb scId hTcb hBudget
  have := hNone tid tcb hTcb
  rw [this] at hBudget
  cases hBudget

/-- IPC de-threading D5: the strong, transition-invariant form of the timeout-budget discipline —
**no** thread carries a timeout budget.  The seL4-faithful `blockedThreadTimeoutConsistent`
(budget ⇒ blocking IPC state) is strictly *weaker*; this form is what every IPC transition actually
preserves, because no transition ever writes `timeoutBudget := some` (every TCB store either omits
the `timeoutBudget` field or sets it `none`).  A state with all budgets `none` satisfies
`blockedThreadTimeoutConsistent` vacuously (`blockedThreadTimeoutConsistent_of_all_none`), so a
bundle can establish the conjunct on the post-state from this single, uniformly-dischargeable
pre-state precondition — no per-thread "woken thread carries no budget" side-conditions. -/
def allTimeoutBudgetsNone (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
    st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.timeoutBudget = none

/-- IPC de-threading D5: the reusable timeout-budget preservation frame.  Every post-state thread's
`timeoutBudget` matches a pre-state thread at the same key — true of every IPC transition, whose TCB
stores all preserve the `timeoutBudget` field (none ever writes `timeoutBudget := some`).  A
fresh-TCB retype is handled directly rather than through this frame, since the retyped slot has no
pre-state TCB to transport back from. -/
def timeoutBudgetFrame (st st' : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb' : TCB),
    st'.objects[tid.toObjId]? = some (.tcb tcb') →
    ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.timeoutBudget = tcb'.timeoutBudget

namespace timeoutBudgetFrame

/-- Reflexivity. -/
theorem refl (st : SystemState) : timeoutBudgetFrame st st :=
  fun _ tcb' h => ⟨tcb', h, rfl⟩

/-- Transitivity: chain two frames. -/
theorem trans {st st' st'' : SystemState}
    (h1 : timeoutBudgetFrame st st') (h2 : timeoutBudgetFrame st' st'') :
    timeoutBudgetFrame st st'' := by
  intro tid tcb'' h
  obtain ⟨tcb', h', hB'⟩ := h2 tid tcb'' h
  obtain ⟨tcb, hh, hB⟩ := h1 tid tcb' h'
  exact ⟨tcb, hh, hB.trans hB'⟩

/-- A step that leaves the object map untouched frames trivially. -/
theorem of_objects_eq {st st' : SystemState} (hEq : st'.objects = st.objects) :
    timeoutBudgetFrame st st' :=
  fun _ tcb' h => ⟨tcb', by rw [hEq] at h; exact h, rfl⟩

/-- WS-ZA ZA4.5: a step writing only run-queue links frames every budget. -/
theorem of_objectsAgreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st) :
    timeoutBudgetFrame st st' := by
  intro tid tcb' hObj
  run_links_back h at tcb' hObj
  exact ⟨tcb', hObj, rfl⟩

theorem of_ntfnLinksRewritten {st st' : SystemState} (h : ntfnLinksRewritten st st') :
    timeoutBudgetFrame st st' := by
  intro tid tcb' hObj
  ntfn_links_back h at tcb' hObj
  exact ⟨tcb', hObj, rfl⟩

end timeoutBudgetFrame

/-- IPC de-threading D5: a timeout-budget frame carries `allTimeoutBudgetsNone` forward. -/
theorem allTimeoutBudgetsNone_of_frame {st st' : SystemState}
    (hFrame : timeoutBudgetFrame st st') (hAll : allTimeoutBudgetsNone st) :
    allTimeoutBudgetsNone st' := by
  intro tid tcb' hTcb'
  obtain ⟨tcb, hTcb, hBudgetEq⟩ := hFrame tid tcb' hTcb'
  rw [← hBudgetEq]; exact hAll tid tcb hTcb

/-- IPC de-threading D5: establish `blockedThreadTimeoutConsistent` on the post-state of a
budget-framing transition from the pre-state `allTimeoutBudgetsNone` precondition. -/
theorem blockedThreadTimeoutConsistent_of_frame {st st' : SystemState}
    (hFrame : timeoutBudgetFrame st st') (hAll : allTimeoutBudgetsNone st) :
    blockedThreadTimeoutConsistent st' :=
  blockedThreadTimeoutConsistent_of_all_none st' (allTimeoutBudgetsNone_of_frame hFrame hAll)

-- ============================================================================
-- Z7-F: Donation chain acyclicity
-- ============================================================================

/-- Z7-F: No circular SchedContext donation chains.

If thread A has `.donated(scId, B)` binding (A borrowed B's SchedContext),
then B must NOT have a `.donated(_, A)` binding. This prevents resource leaks
from circular donation where no thread can return the SchedContext.

Formalized as: for every pair of threads with donated bindings, the donation
edges do not form a cycle of length 2. Longer cycles are prevented by the
IPC structure: a thread blocked on reply cannot initiate another Call.

WS-OD OD2: this is about the **binding** graph — the `.donated scId owner` edges
— and it stays true once donation becomes transitive, because the binding's
`owner` is always the *immediate* donor, so a `.donated` thread never acquires an
outgoing edge at all.  The transitive structure is the reply stack, and its
acyclicity is `donationChainWellFormed`'s obligation, not this conjunct's.

AF5-E (AF-39): `donationChainAcyclic` explicitly prevents 2-cycles (mutual
donation pairs). Longer cycles (k > 2) are prevented by IPC protocol:
a thread in `.blockedOnReply` state (waiting for reply from its donation
target) cannot initiate a new `Call` (its ipcState is not `.ready`),
breaking any potential chain of length > 2.

AG8-F: The structural building blocks are `donationChainAcyclic_general`
(re-extracts the blocked-on-reply property from `donationOwnerValid`) and
`blockedOnReply_cannot_call` (proves blocked threads cannot call). -/
def donationChainAcyclic (st : SystemState) : Prop :=
  ∀ (tid1 tid2 : SeLe4n.ThreadId) (tcb1 tcb2 : TCB)
    (scId1 scId2 : SeLe4n.SchedContextId),
    st.objects[tid1.toObjId]? = some (.tcb tcb1) →
    st.objects[tid2.toObjId]? = some (.tcb tcb2) →
    tcb1.schedContextBinding = .donated scId1 tid2 →
    tcb2.schedContextBinding = .donated scId2 tid1 →
    False

-- ============================================================================
-- Z7-G: Donation owner validity
-- ============================================================================

/-- Z7-G: Every donated SchedContext binding references valid objects.

For every TCB with `.donated(scId, originalOwner)`:
1. The SchedContext object exists in the store and points to the server
2. The original owner thread exists as a TCB
3. The original owner is blocked on reply (waiting for the server to reply)
4. (AUD-7 / Finding F-3) The original owner's binding is `.unbound` — the donor
   gave up its SchedContext when it donated (`donateSchedContext` clears it),
   so the SchedContext is referenced by **exactly one** binding (the server's
   `.donated`).  This is what makes `donationBudgetTransfer` satisfiable for
   donated states.  The donor is recoverable through the reply object (clause 3),
   not through a residual `.bound` binding: `returnDonatedSchedContext` rebinds
   it on reply.  `.unbound` is distinct from `.donated`, so this clause keeps the
   **binding graph** free of `.donated` chains of length ≥ 2 (see
   `donationOwnerValid_implies_donationChainAcyclic` and
   `donationChain_no_extension`).

   WS-OD OD2: read that as a statement about *bindings*, which is what it is —
   not as a bound on how far a scheduling context may travel.  Onward donation
   keeps it true at every call depth by keeping the binding's `owner` at the
   **immediate** donor: in a chain `D0 → D1 → D2`, only `D2` is `.donated sc D1`,
   while `D1` and `D0` are `.unbound` ∧ `.blockedOnReply`.  The transitive
   structure lives in the reply stack (`Reply.prev` / `SchedContext.scReply`),
   where `donationChainWellFormed` constrains it, so this clause and a depth-`n`
   chain are not in tension. -/
def donationOwnerValid (st : SystemState) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.schedContextBinding = .donated scId owner →
    (∃ sc, st.objects[scId.toObjId]? = some (.schedContext sc) ∧
      sc.boundThread = some tid) ∧
    (∃ ownerTcb, st.objects[owner.toObjId]? = some (.tcb ownerTcb) ∧
      ownerTcb.schedContextBinding.isDonated = false ∧
      ∃ epId, ownerTcb.ipcState = .blockedOnReply epId)

/-- WS-OD OD4.4: **the one clause of `donationReturnOuterValid` a caller must
supply.**

`outerCallerAcceptable` — the pop's own O(1) guard — decides the other three
(the outer caller is a stored, `.unbound`, reply-blocked TCB, and is neither of
the two threads the pop rewrites).  This one is quantified over the **whole
store**, so no O(1) guard can decide it and it stays where it can be discharged:
at the caller, from the reachability layer.

It is what `donationOwnerUnique` needs.  The pop makes the rebound thread name
`outer`, and the rebound thread is provably not the pre-state holder of a
donation (it is `.unbound` before the step), so a pre-state donation naming
`outer` would leave two distinct threads naming it.  True of every chain this
kernel builds — a thread that donated onward gave up its binding, and the
binding that named it was overwritten by the onward donation — and not a
consequence of the other three clauses. -/
def donationOuterUnowned (st : SystemState)
    (newOwner? : Option SeLe4n.ThreadId) : Prop :=
  ∀ outer, newOwner? = some outer →
    ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (scIdx : SeLe4n.SchedContextId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding ≠ .donated scIdx outer

/-- WS-OD OD4.4: vacuous at the bottom of the reply stack. -/
theorem donationOuterUnowned_none (st : SystemState) :
    donationOuterUnowned st none := fun _ h => by cases h

/-- WS-OD OD3.2: **what a depth-≥ 2 donation return owes `donationOwnerValid`.**

The pop writes `donationReturnBinding scId newOwner?` at the thread it hands the
scheduling context back to.  At the bottom of the reply stack that is
`.bound scId` and `donationOwnerValid` has nothing to say about it; one level up
it is `.donated scId outer`, and the conjunct then demands of `outer` exactly
what `donateSchedContext`'s own donation site demands of a donor — a TCB that
gave up its binding and is waiting on its reply.

Two things this predicate is, deliberately.  It is a **pre-state** obligation
with the two distinctness conditions that carry it across the pop's own writes
(`outer` is neither the thread being rebound nor the server being unbound), so a
caller discharges it from what it knew before the step.  And it is stated *now*,
in the row that widens the binding, rather than in the row that first produces a
`some` — a live transition whose preservation theorem is conditioned on an arm it
can take is exactly the shape this project's plan rule forbids.

Vacuous at `newOwner? = none` (`donationReturnOuterValid_none`), which is every
call site in the tree today; discharged from the reply stack at depth ≥ 2, where
`donationChainWellFormed` and the outer reply together identify `outer` as the
caller the next frame down. -/
structure donationReturnOuterValid (st : SystemState)
    (serverTid originalOwner : SeLe4n.ThreadId)
    (newOwner? : Option SeLe4n.ThreadId) : Prop where
  /-- The outer caller is a thread that has given up its binding and is waiting
  on a reply — the donor shape `donationOwnerValid` requires. -/
  outerIsDonor : ∀ outer, newOwner? = some outer →
    ∃ outerTcb, st.objects[outer.toObjId]? = some (.tcb outerTcb) ∧
      outerTcb.schedContextBinding.isDonated = false ∧
      ∃ epId, outerTcb.ipcState = .blockedOnReply epId
  /-- The outer caller is not the thread being rebound: a donation whose owner is
  itself would be a self-loop, and the pop would then be writing the fact it is
  supposed to be reading. -/
  outerNeTarget : ∀ outer, newOwner? = some outer → outer ≠ originalOwner
  /-- The outer caller is not the server being unbound: the server's own binding
  is overwritten by this step, so a claim about its pre-state shape would not
  survive it. -/
  outerNeServer : ∀ outer, newOwner? = some outer → outer ≠ serverTid
  /-- No thread already names the outer caller as its donation owner.  The pop
  makes the rebound thread name `outer`, and `donationOwnerUnique` says at most
  one thread may — true of a real chain, where every thread above `outer` gave up
  its binding when it donated onward, and false of nothing this kernel builds,
  but not a consequence of the other three clauses. -/
  outerUnowned : donationOuterUnowned st newOwner?

/-- WS-OD OD3.2: the obligation is vacuous when the context goes back to the
bottom of the stack.  That was the shape of *every* donation return in the tree
until OD4.1 (`v0.35.2`) made a stack of depth ≥ 2 reachable; it is now the
depth-1 case, which is still the common one. -/
theorem donationReturnOuterValid_none (st : SystemState)
    (serverTid originalOwner : SeLe4n.ThreadId) :
    donationReturnOuterValid st serverTid originalOwner none :=
  { outerIsDonor := fun _ h => by cases h
    outerNeTarget := fun _ h => by cases h
    outerNeServer := fun _ h => by cases h
    outerUnowned := donationOuterUnowned_none st }

/-- WS-OD OD4.4: **the outer caller a reply stack names is a proper waiting
donor, and nobody else owns it.**

The obligation a call site carries once it threads `replyStackOuterCaller?`.
Two clauses, because the pop needs two different kinds of fact about the thread
the context settles on and only one of them is decidable in O(1):

* `outerCallerAcceptable` is the pop's **own** guard — a stored, `.unbound`,
  reply-blocked TCB that is neither of the two threads the pop rewrites.  Stating
  it here as an obligation rather than reading it off the pop's success is what
  makes a *success* theorem statable at all: `returnDonatedSchedContext` refuses
  an unacceptable outer caller, so a site that must not refuse has to know the
  guard passes before it runs.
* `donationOuterUnowned` is whole-store quantified, so no O(1) guard can decide
  it; `donationOwnerUnique` is what needs it.

Both are vacuous when the resolver answers `none`
(`replyStackOuterCallerValid_of_no_stack`), which is every state the tree reached
before OD4.1's push and every depth-1 state after it.  At depth ≥ 2 they are what
a strengthened chain invariant will discharge — the chain constrains
`Reply.prev` and `Reply.next` and says of `Reply.caller` only that a linked frame
has one, so the thread-side facts are stated rather than derived. -/
def replyStackOuterCallerValid (st : SystemState) (scId : SeLe4n.SchedContextId)
    (serverTid originalOwner : SeLe4n.ThreadId) : Prop :=
  ∀ newOwner?, replyStackOuterCaller? st scId = .ok newOwner? →
    outerCallerAcceptable st serverTid originalOwner newOwner? = true ∧
    donationOuterUnowned st newOwner?

/-- WS-OD OD4.4: on a context that heads no reply stack the obligation is
discharged outright — the resolver answers `none`, and both clauses are vacuous
there. -/
theorem replyStackOuterCallerValid_of_no_stack (st : SystemState)
    (scId : SeLe4n.SchedContextId) (serverTid originalOwner : SeLe4n.ThreadId)
    (sc : SchedContext)
    (hSc : st.getSchedContext? scId = some sc) (hNoHead : sc.scReply = none) :
    replyStackOuterCallerValid st scId serverTid originalOwner := by
  intro newOwner? hRes
  rw [replyStackOuterCaller?_of_no_stack st scId sc hSc hNoHead] at hRes
  obtain rfl : newOwner? = none := (Except.ok.inj hRes).symm
  exact ⟨outerCallerAcceptable_none st serverTid originalOwner, donationOuterUnowned_none st⟩

/-- WS-OD OD4.4: **the obligation discharged whole, on a state whose scheduling
contexts head no reply stacks.**

The shape every inhabitation witness and every pre-push state has: no context
heads a stack, so the resolver answers `none` at every context that resolves and
refuses at every context that does not, and both clauses are vacuous either way. -/
theorem replyStackOuterCallerValid_of_no_stacks (st : SystemState)
    (hNoHeads : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
      st.getSchedContext? scId = some sc → sc.scReply = none)
    (scId : SeLe4n.SchedContextId) (serverTid originalOwner : SeLe4n.ThreadId) :
    replyStackOuterCallerValid st scId serverTid originalOwner := by
  intro newOwner? hRes
  cases hSc : st.getSchedContext? scId with
  | none => unfold replyStackOuterCaller? at hRes; rw [hSc] at hRes; cases hRes
  | some sc =>
    exact replyStackOuterCallerValid_of_no_stack st scId serverTid originalOwner sc hSc
      (hNoHeads scId sc hSc) newOwner? hRes

/-- WS-OD OD4.4: **the outer-caller obligation for a cleanup pop.**

The pre-receive cleanup and thread destruction resolve their scheduling context
from the *receiver's own binding* rather than taking it as an argument, so the
obligation their bundle proofs carry is stated over the receiver: whatever
context the receiver holds, the outer caller its stack names is a proper waiting
donor.  Vacuous on every state where that context heads no reply stack. -/
def cleanupDonationStackValid (st : SystemState) (receiver : SeLe4n.ThreadId) : Prop :=
  ∀ (recvTcb : TCB) (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId),
    lookupTcb st receiver = some recvTcb →
    recvTcb.schedContextBinding = .donated scId owner →
    replyStackOuterCallerValid st scId receiver owner

/-- WS-OD OD4.4: **what the pop's outer-caller guard decides**, unpacked.

Three facts, read off one Boolean: the outer caller is neither of the two threads
the pop rewrites, and it is a stored TCB in the donor shape `donationOwnerValid`
demands of a donation's owner. -/
theorem outerCallerAcceptable_some_char (st : SystemState)
    (serverTid originalOwner outer : SeLe4n.ThreadId)
    (h : outerCallerAcceptable st serverTid originalOwner (some outer) = true) :
    outer ≠ originalOwner ∧ outer ≠ serverTid ∧
    ∃ outerTcb, st.getTcb? outer = some outerTcb ∧
      outerTcb.schedContextBinding.isDonated = false ∧
      ∃ epId, outerTcb.ipcState = .blockedOnReply epId := by
  unfold outerCallerAcceptable at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  revert h3
  cases hT : st.getTcb? outer with
  | none => intro hc; exact absurd hc (by simp)
  | some outerTcb =>
    simp only
    intro h3
    simp only [Bool.and_eq_true] at h3
    obtain ⟨hB, hI⟩ := h3
    have hBnd : outerTcb.schedContextBinding.isDonated = false := by
      simpa using hB
    -- The `cases` above substituted the typed read in the goal, so the
    -- conclusion's equation is definitional here.
    refine ⟨outerTcb, rfl, hBnd, ?_⟩
    revert hI
    cases hIpc : outerTcb.ipcState with
    | blockedOnReply ep => intro _; exact ⟨ep, rfl⟩
    | ready => intro hc; exact absurd hc (by simp)
    | blockedOnSend _ => intro hc; exact absurd hc (by simp)
    | blockedOnReceive _ => intro hc; exact absurd hc (by simp)
    | blockedOnCall _ => intro hc; exact absurd hc (by simp)
    | blockedOnNotification _ => intro hc; exact absurd hc (by simp)

/-- WS-OD OD4.4: **the obligation, from the pop's own guard plus the one clause
the guard cannot decide.**

This is what makes OD4.4's call sites cheap: a site that has threaded a resolved
`newOwner?` and holds `donationOuterUnowned` gets `donationReturnOuterValid` for
free, because the operation it is about to run has already checked the rest. -/
theorem donationReturnOuterValid_of_acceptable (st : SystemState)
    (serverTid originalOwner : SeLe4n.ThreadId) (newOwner? : Option SeLe4n.ThreadId)
    (hAcc : outerCallerAcceptable st serverTid originalOwner newOwner? = true)
    (hUnowned : donationOuterUnowned st newOwner?) :
    donationReturnOuterValid st serverTid originalOwner newOwner? := by
  cases hN : newOwner? with
  | none => subst hN; exact donationReturnOuterValid_none st serverTid originalOwner
  | some outer =>
    subst hN
    obtain ⟨hNeT, hNeS, outerTcb, hObj, hUnbound, hBlk⟩ :=
      outerCallerAcceptable_some_char st serverTid originalOwner outer hAcc
    exact
      { outerIsDonor := fun o hO => by
          obtain rfl := Option.some.inj hO
          exact ⟨outerTcb, (SystemState.getTcb?_eq_some_iff st outer outerTcb).mp hObj,
            hUnbound, hBlk⟩
        outerNeTarget := fun o hO => by obtain rfl := Option.some.inj hO; exact hNeT
        outerNeServer := fun o hO => by obtain rfl := Option.some.inj hO; exact hNeS
        outerUnowned := hUnowned }

/-- WS-OD OD4.4: **and from a successful pop**, which is the form the call sites
actually reach for: the guard is a consequence of the operation returning `.ok`,
so a site that has already run the pop need not re-evaluate it. -/
theorem donationReturnOuterValid_of_ok
    {st st' : SystemState} {serverTid : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {originalOwner : SeLe4n.ThreadId}
    {newOwner? : Option SeLe4n.ThreadId}
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (hUnowned : donationOuterUnowned st newOwner?) :
    donationReturnOuterValid st serverTid originalOwner newOwner? :=
  donationReturnOuterValid_of_acceptable st serverTid originalOwner newOwner?
    (returnDonatedSchedContext_ok_outerAcceptable st st' serverTid scId originalOwner
      newOwner? h) hUnowned

/-- WS-OD OD4.4: **and from the stack obligation at a resolved answer** — the
form the six threaded call sites reach for, since none of them names a
`newOwner?`: they thread the resolver, and their hypothesis is about whatever it
answers. -/
theorem donationReturnOuterValid_of_stackValid {st : SystemState}
    {scId : SeLe4n.SchedContextId} {serverTid originalOwner : SeLe4n.ThreadId}
    {newOwner? : Option SeLe4n.ThreadId}
    (hValid : replyStackOuterCallerValid st scId serverTid originalOwner)
    (hRes : replyStackOuterCaller? st scId = .ok newOwner?) :
    donationReturnOuterValid st serverTid originalOwner newOwner? :=
  donationReturnOuterValid_of_acceptable st serverTid originalOwner newOwner?
    (hValid newOwner? hRes).1 (hValid newOwner? hRes).2

/-- WS-OD OD4.4: and the cleanup-shaped obligation with it. -/
theorem cleanupDonationStackValid_of_no_stacks (st : SystemState)
    (hNoHeads : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
      st.getSchedContext? scId = some sc → sc.scReply = none)
    (receiver : SeLe4n.ThreadId) :
    cleanupDonationStackValid st receiver :=
  fun _ scId owner _ _ =>
    replyStackOuterCallerValid_of_no_stacks st hNoHeads scId receiver owner

-- ============================================================================
-- WS-OD OD5.2 — what a cancelled MIDDLE caller's scheduling context does
-- ============================================================================

/-- **WS-OD OD5.2: the answers plan §3.4 puts to this workstream, named.**

What happens to the scheduling context of a *middle* caller taken out of a chain
— by a cancellation, or by a delegated reply capability answering out of order —
is a decision, and the plan forbids inheriting one by omission.  Every candidate
is named here so that the choice below is a statement rather than an accident of
a field read.

**The premise this list was first written under is gone** (`v0.35.4`).  It read
"`Reply` carries `prev` and no `next`, so a middle frame cannot be spliced out of
a reply stack by a backward scan", which was true of the singly linked stack and
has not been true since the stack became doubly linked: `Reply.next` is exactly
the field a splice needs.  `spliceOutTheCut` is the candidate that field made
available, and it is named rather than the stale sentence being trimmed — a
policy justified by a data structure the tree no longer has is a justification
that has stopped being read. -/
inductive CancelledMiddleCallerPolicy where
  /-- **Sever at the cut.**  The frame above the cut stops linking down
  (the removal writes `prev := none`), so every frame *below* the cut leaves the
  context's stack; the pop that later reaches the frame above reads `none` and
  binds that caller `.bound scId`.  `O(1)` at every depth; the policy this
  kernel implemented up to `v0.35.44`, and again since WS-ZA ZA6.33
  (`v0.36.197`).

  What it cost was **measured** at stack depth three in `tests/SmpIpcSuite.lean`
  §3.22, not described: the reservation settles on a thread strictly inside the
  chain and its owner is left `.unbound` for good.  At depth two the frame below
  the cut is the bottom of the stack, so this and `spliceOutTheCut` write the same
  value into the frame above and the two cannot be told apart there — which is why
  the splice provably does not reach the depth-2 loss.  That residue is
  seL4-MCS's own outcome: the context settles on the answered caller (WS-SX SX12
  retired the origin redirect WS-HP HP10.9 had closed it with).

  **This is what seL4-MCS does**, re-verified at `v0.35.40` against upstream
  source at master, 13.0.0, 12.1.0, 12.0.0 and 11.0.0 — every release that has
  the function.  `reply_remove`'s non-head branch is
  `REPLY_PTR(next_ptr)->replyPrev = call_stack_new(0, false)` under the comment
  *"not the head, remove from middle - break the chain"*: it writes **zero**, not
  the cut frame's own `replyPrev`.  `v0.35.14` asserted the reverse and cited a
  line that is in no release; see `CLAUDE.md`'s WS-RM section for what that cost.
  It is the policy in force (`cancelledMiddleCallerPolicy`). -/
  | severAtCut
  /-- **Splice the cut frame out.**  The ordinary doubly-linked-list removal: the
  frame above takes the cut frame's own `prev`, the frame below takes its `next`.
  The frames below stay on the stack, so the reservation goes on travelling
  outward to the thread that owns it — strictly better accounting, and also
  `O(1)`.

  **This is an improvement on seL4-MCS, not what it does** (`v0.35.40`).  Upstream
  `severAtCut`s — see that constructor for the C and the revisions it was read at
  — so upstream strands the reservation at depth ≥ 3 as well, and `v0.35.14`'s
  claim to the contrary was reconstructed rather than read.  What this policy buys
  is therefore a property neither kernel has today, which is the whole of WS-HP's
  value and does not depend on the attribution.

  The policy this kernel implemented from `v0.35.45` to `v0.36.196` (WS-HP
  HP6); WS-ZA ZA6.33 returned to `severAtCut`, since a removal is seL4's
  `reply_remove`.  Kept as a name for the alternative, as
  `reclaimToCancelledThread` is. -/
  | spliceOutTheCut
  /-- **Reclaim to the cancelled thread.**  The cancellation reaches the
  context's real holder through `SchedContext.scReply` / `boundThread` and hands
  the context back to the thread being cancelled, consistent with the depth-1
  head case.  A deliberate divergence from seL4: it takes the budget away from a
  callee that is still running on it, and unwinding the frames between costs
  `O(depth)`. -/
  | reclaimToCancelledThread

/-- **WS-ZA ZA6.33: this kernel severs at the cut, as seL4-MCS does.**

seL4's `reply_remove` non-head branch clears the frame above's `replyPrev` and
the frame below's `replyNext` (*"not the head, remove from middle - break the
chain"*), and so does every removal here (`cutReplyFrameStores`): the frames
below the cut leave the context's stack, and the pop that later reaches the
frame above reads `none` and binds that caller `.bound scId`
(`cancelledMiddleCaller_severs_at_cut`).  From `v0.35.45` to `v0.36.196` this
kernel cut the frame out instead (WS-HP HP6.8), which kept a middle
caller's reservation travelling outward; that was a divergence from upstream,
and WS-ZA ZA6.33 removes it.  Every pop gives the context to the caller of the
frame it answers, as seL4-MCS's `reply_pop` does (WS-SX SX12). -/
@[inline] def cancelledMiddleCallerPolicy : CancelledMiddleCallerPolicy := .severAtCut

/-- WS-OD OD5.2: the decision is checkable, not merely declared: a cut that
switched the policy has to change this line and the theorems that read it. -/
@[simp] theorem cancelledMiddleCallerPolicy_eq :
    cancelledMiddleCallerPolicy = CancelledMiddleCallerPolicy.severAtCut := rfl

/-- **WS-ZA ZA6.33: the resolver implements `severAtCut` at the cut.**

A middle removal leaves the frame above the cut linking down to nothing
(`removeCallerReplyFrame_breaks_chain`), so when the pop later reaches that
frame the resolver answers `none` and the pop binds the thread immediately above
the cut `.bound scId`.  Stated against the policy constant, so the policy has a
consumer rather than being a name nothing reads. -/
theorem replyStackOuterCaller?_follows_policy (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SchedContext) (rid : SeLe4n.ReplyId) (r : Reply)
    (hSc : st.getSchedContext? scId = some sc)
    (hHead : donationHeadOf? st scId sc = .ok (some ⟨rid, r⟩))
    (hCut : r.prev = none) :
    cancelledMiddleCallerPolicy = CancelledMiddleCallerPolicy.severAtCut ∧
      replyStackOuterCaller? st scId = .ok none :=
  ⟨rfl, replyStackOuterCaller?_of_bottom_head st scId sc rid r hSc hHead hCut⟩

/-- Z7-H': Donation-owner uniqueness.  No two **distinct** threads name the same `owner` in a
`.donated _ owner` binding.  Semantically: a thread becomes a donation `owner` only by donating
its (single) SchedContext on a `Call`, and while it is `.blockedOnReply` it cannot make another
call — so at most one server holds a `.donated _ owner` binding for it at a time.

This is the consistency property the donation **return** needs: when `returnDonatedSchedContext`
hands the SchedContext back (the owner goes `.unbound` → `.bound scId`), `donationOwnerValid`
requires the *owner of every remaining donation* to still be `.unbound`; uniqueness guarantees the
just-rebound owner is not the owner of any *other* live donation, so no remaining obligation
breaks.  It is preserved by every IPC transition: the binding-frame transitions inject post-state
donations into the pre-state (`sameSchedContextBindings`, backward), and the donation **return**
only *removes* a donation. -/
def donationOwnerUnique (st : SystemState) : Prop :=
  ∀ (tid1 tid2 : SeLe4n.ThreadId) (tcb1 tcb2 : TCB)
    (scId1 scId2 : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId),
    st.objects[tid1.toObjId]? = some (.tcb tcb1) →
    st.objects[tid2.toObjId]? = some (.tcb tcb2) →
    tcb1.schedContextBinding = .donated scId1 owner →
    tcb2.schedContextBinding = .donated scId2 owner →
    tid1 = tid2

/-- Z7-H': the empty/donation-free state satisfies `donationOwnerUnique` vacuously. -/
theorem donationOwnerUnique_of_no_donations
    (st : SystemState)
    (hNone : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (scId : SeLe4n.SchedContextId)
      (owner : SeLe4n.ThreadId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding ≠ .donated scId owner) :
    donationOwnerUnique st := by
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 _ hB1 _
  exact absurd hB1 (hNone tid1 tcb1 scId1 owner h1)

-- ============================================================================
-- Z7-H: Passive server idle invariant
-- ============================================================================

-- ============================================================================
-- WS-OD OD2.4 / OD2.5 / `v0.35.4`: the SchedContext donation chain (the MCS reply stack)
-- ============================================================================

/-! ### The reply stack, and the two projections every reader of it goes through

A `Call` that donates a scheduling context pushes the donor's Reply object onto
that context's stack.  Since `v0.35.4` the stack is **doubly linked**, exactly as
seL4's (`replyPrev` / `replyNext`, `src/object/reply.c`): a frame records the
frame below it (`prev`) and the frame above it — or, on the head frame alone, the
context whose stack it heads (`next : Option ReplyStackLink`, `.frame` / `.head`)
— and the context records the top of the stack (`SchedContext.scReply`).  The
context is therefore recorded **at the head only**, which is what makes taking a
frame out of the *middle* of a stack an `O(1)` operation on three objects
(`cutReplyFrameOut`) rather than a walk clearing a per-frame context field
on every frame below the cut — the walk this kernel's first design refused to
pay for, and then paid for by leaving frames dead on the stack forever.

The walk and the frame both read the object store through **`replyStackLinks?`**
and **`schedContextStackHead?`** rather than through a raw lookup — the walk
through `replyStackLinksAt?`, which is the first of them applied to a state and a
reply id, so the two are one projection and not two.  That is not a convenience.
It makes the chain's data dependence *structural*: a step that leaves those
projections alone frames the whole predicate through
`donationChainWellFormed_of_frame` with no case analysis on what else it wrote,
and a field the chain starts reading has to enter a projection before any frame
can be re-proved — where a frame stated over hand-listed fields would simply
stop mentioning it and keep passing.

**The relation is stated both ways.**  Every `prev` link is answered by the frame
it names (`prevLinkReciprocal`: that frame's `next` is `.frame` of the one
above), every upward `.frame` link is answered by a `prev` (`nextLinkReciprocal`),
and every head is answered by its context (`headLinkReciprocal` /
`headLinkResolves`) — seL4's `sym_refs` over `replyPrev` / `replyNext`.  The
upward half is what lets a frame's final delete read its own links alone: a frame
whose `prev` and `next` are clear is named by no frame either way.  It holds
because the splice clears the cut frame's own links in the step that rewrites its
neighbours, so no state it leaves has a frame naming one that no longer names it
back.  Every walk and every pop validator still follows `prev` and validates the
target's `next`, so no reader trusts a link without checking the answer. -/

/-- WS-OD OD2.4 / `v0.35.4`: the reply-stack data an object carries **as a
Reply** — the link down to the frame below it and the link up to the frame above
it (or to the context it heads).

`none` for every object that is not a Reply, and for an absent key, so an
equality of this projection at a key says both *the same kind is there* and *it
carries the same links*.  Everything the chain walk reads of a Reply is here;
`caller`, `replyId` and `lock` are deliberately absent, because a link is
validated by the target's own upward link and never by who is blocked on it. -/
noncomputable def replyStackLinks? :
    Option KernelObject → Option (Option SeLe4n.ReplyId × Option ReplyStackLink)
  | some (.reply r) => some (r.prev, r.next)
  | _ => none

/-- WS-OD OD2.4: the reply-stack data an object carries **as a SchedContext** —
the head of its stack.  `none` for every other object and for an absent key. -/
noncomputable def schedContextStackHead? : Option KernelObject → Option (Option SeLe4n.ReplyId)
  | some (.schedContext sc) => some sc.scReply
  | _ => none

/-- The reply-stack links at a reply id of a state — `replyStackLinks?` applied
to the state's own lookup, so the walk and the frame read one projection. -/
noncomputable def replyStackLinksAt? (st : SystemState) (rid : SeLe4n.ReplyId) :
    Option (Option SeLe4n.ReplyId × Option ReplyStackLink) :=
  replyStackLinks? (st.getObject? rid.toObjId)

@[simp] theorem replyStackLinks?_reply (r : Reply) :
    replyStackLinks? (some (.reply r)) = some (r.prev, r.next) := rfl
@[simp] theorem replyStackLinks?_none : replyStackLinks? none = none := rfl
@[simp] theorem replyStackLinks?_tcb (t : TCB) :
    replyStackLinks? (some (.tcb t)) = none := rfl
@[simp] theorem replyStackLinks?_schedContext (sc : SchedContext) :
    replyStackLinks? (some (.schedContext sc)) = none := rfl
@[simp] theorem schedContextStackHead?_schedContext (sc : SchedContext) :
    schedContextStackHead? (some (.schedContext sc)) = some sc.scReply := rfl
@[simp] theorem schedContextStackHead?_none : schedContextStackHead? none = none := rfl
@[simp] theorem schedContextStackHead?_tcb (t : TCB) :
    schedContextStackHead? (some (.tcb t)) = none := rfl
@[simp] theorem schedContextStackHead?_reply (r : Reply) :
    schedContextStackHead? (some (.reply r)) = none := rfl

/-- A `some` reading of the Reply projection is exactly a Reply with those links. -/
theorem replyStackLinks?_eq_some_iff {o : Option KernelObject}
    {below : Option SeLe4n.ReplyId} {up : Option ReplyStackLink} :
    replyStackLinks? o = some (below, up) ↔
      ∃ r : Reply, o = some (.reply r) ∧ r.prev = below ∧ r.next = up := by
  constructor
  · intro h
    cases o with
    | none => cases h
    | some obj =>
      cases obj with
      | reply r =>
        have hPair := Option.some.inj h
        exact ⟨r, rfl, congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩
      | _ => cases h
  · rintro ⟨r, rfl, rfl, rfl⟩; rfl

/-- A `some` reading of the SchedContext projection is exactly a SchedContext with
that head. -/
theorem schedContextStackHead?_eq_some_iff {o : Option KernelObject}
    {head : Option SeLe4n.ReplyId} :
    schedContextStackHead? o = some head ↔
      ∃ sc : SchedContext, o = some (.schedContext sc) ∧ sc.scReply = head := by
  constructor
  · intro h
    cases o with
    | none => cases h
    | some obj =>
      cases obj with
      | schedContext sc => exact ⟨sc, rfl, Option.some.inj h⟩
      | _ => cases h
  · rintro ⟨sc, rfl, rfl⟩; rfl

/-- WS-OD OD2.4 / `v0.35.4`: **the reply-stack walk**, generalised over the link
each frame is expected to carry upward.

`donationChainWalk st expect fuel rid?` is `some chain` when the `prev`-walk from
`rid?` reaches the bottom of the stack (`none`) in at most `fuel` steps, with
every reply on the way resolving in `st` and **answering the link it was reached
by**: the first frame's `next` must be `expect` — `.head scId` when the walk
starts at a context's head — and every later frame's `next` must be `.frame` of
the frame it was reached from.  It is `none` when the walk runs out of fuel,
meets a `ReplyId` that resolves to no Reply, or meets one whose upward link does
not answer.

Three decisions, each a decision rather than a default.

* **Fuel, not well-founded recursion.**  The `prev` graph is exactly what the
  invariant is *about*, so a definition that presupposed its acyclicity in order
  to terminate would be circular.  Fuel makes the walk total on any store, and
  "this stack terminates" becomes the ∃-statement `donationChainWellFormed`
  carries rather than a side condition of the definition.  It also means the
  fuel is not a budget on call depth: the invariant asks for *some* fuel, so a
  deeper chain is admitted with a larger one, and nothing here caps how far a
  Call chain may nest.
* **A link is validated by the target's own upward link, never by its
  `caller`.**  Reply objects are re-linked to new callers
  (`replyIdEstablishFresh`), so a stale `prev` naming a *reused* Reply would let
  a donation return read the new caller and hand the original thread's
  scheduling context to an unrelated thread, in another domain, driven by object
  reuse.  The reciprocity test is what refuses that: a re-linked Reply carries
  no link back to the frame above, so the walk stops at it rather than walking
  through it.
* **The chain is returned, not merely accepted.**  The list is what makes
  `donationChainFrom_mem` available, and with it the freshness fact the push
  needs — a Reply carrying no upward link is on no chain. -/
noncomputable def donationChainWalk (st : SystemState) :
    ReplyStackLink → Nat → Option SeLe4n.ReplyId → Option (List SeLe4n.ReplyId)
  | _, _, none => some []
  | _, 0, some _ => none
  | expect, fuel + 1, some rid =>
    match replyStackLinksAt? st rid with
    | some (below, up) =>
      if up = some expect then
        (donationChainWalk st (.frame rid) fuel below).map (rid :: ·)
      else none
    | none => none

/-- The walk of a context's stack from its head: the first frame must head this
context, every later frame must answer the frame above it. -/
noncomputable def donationChainFrom (st : SystemState) (scId : SeLe4n.SchedContextId)
    (fuel : Nat) (rid? : Option SeLe4n.ReplyId) : Option (List SeLe4n.ReplyId) :=
  donationChainWalk st (.head scId) fuel rid?

@[simp] theorem donationChainWalk_bottom
    (st : SystemState) (expect : ReplyStackLink) (fuel : Nat) :
    donationChainWalk st expect fuel none = some [] := by
  cases fuel <;> rfl

@[simp] theorem donationChainWalk_zero
    (st : SystemState) (expect : ReplyStackLink) (rid : SeLe4n.ReplyId) :
    donationChainWalk st expect 0 (some rid) = none := rfl

theorem donationChainWalk_succ
    (st : SystemState) (expect : ReplyStackLink) (fuel : Nat) (rid : SeLe4n.ReplyId) :
    donationChainWalk st expect (fuel + 1) (some rid) =
      match replyStackLinksAt? st rid with
      | some (below, up) =>
        if up = some expect then
          (donationChainWalk st (.frame rid) fuel below).map (rid :: ·)
        else none
      | none => none := rfl

@[simp] theorem donationChainFrom_bottom
    (st : SystemState) (scId : SeLe4n.SchedContextId) (fuel : Nat) :
    donationChainFrom st scId fuel none = some [] := by
  unfold donationChainFrom; simp

@[simp] theorem donationChainFrom_zero
    (st : SystemState) (scId : SeLe4n.SchedContextId) (rid : SeLe4n.ReplyId) :
    donationChainFrom st scId 0 (some rid) = none := rfl

theorem donationChainFrom_succ
    (st : SystemState) (scId : SeLe4n.SchedContextId) (fuel : Nat) (rid : SeLe4n.ReplyId) :
    donationChainFrom st scId (fuel + 1) (some rid) =
      match replyStackLinksAt? st rid with
      | some (below, up) =>
        if up = some (.head scId) then
          (donationChainWalk st (.frame rid) fuel below).map (rid :: ·)
        else none
      | none => none := rfl

/-- The walk's first step, unfolded: what a `some` result at `fuel + 1` says
about the frame it started from. -/
theorem donationChainWalk_succ_some
    {st : SystemState} {expect : ReplyStackLink} {fuel : Nat} {rid : SeLe4n.ReplyId}
    {chain : List SeLe4n.ReplyId}
    (h : donationChainWalk st expect (fuel + 1) (some rid) = some chain) :
    ∃ (r : Reply) (tail : List SeLe4n.ReplyId),
      st.objects[rid.toObjId]? = some (.reply r) ∧ r.next = some expect ∧
      donationChainWalk st (.frame rid) fuel r.prev = some tail ∧ chain = rid :: tail := by
  rw [donationChainWalk_succ] at h
  revert h
  cases hLinks : replyStackLinksAt? st rid with
  | none => intro h; cases h
  | some pair =>
    obtain ⟨below, up⟩ := pair
    simp only
    by_cases hUp : up = some expect
    · rw [ite_eq_left hUp]
      intro h
      obtain ⟨r, hR, hPrev, hNext⟩ := replyStackLinks?_eq_some_iff.mp hLinks
      cases hRec : donationChainWalk st (.frame rid) fuel below with
      | none => rw [hRec] at h; cases h
      | some tail =>
        rw [hRec] at h
        simp only [Option.map_some] at h
        refine ⟨r, tail, hR, by rw [hNext, hUp], ?_, (Option.some.inj h).symm⟩
        rw [hPrev]; exact hRec
    · rw [ite_eq_right hUp]; intro h; cases h

/-- More fuel never changes a successful walk. -/
theorem donationChainWalk_mono (st : SystemState) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain →
      donationChainWalk st expect (fuel + 1) rid? = some chain := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h
    cases rid? with
    | none => simp at h ⊢; exact h
    | some rid => cases h
  | succ n ih =>
    intro expect rid? chain h
    cases rid? with
    | none => simp at h ⊢; exact h
    | some rid =>
      obtain ⟨r, tail, hR, hNext, hRec, rfl⟩ := donationChainWalk_succ_some h
      rw [donationChainWalk_succ]
      have hLinks : replyStackLinksAt? st rid = some (r.prev, r.next) := by
        unfold replyStackLinksAt? SystemState.getObject?; rw [hR]; rfl
      rw [hLinks]
      simp only
      rw [ite_eq_left hNext, ih (.frame rid) r.prev tail hRec]
      rfl

theorem donationChainWalk_mono_le (st : SystemState)
    {fuel : Nat} {expect : ReplyStackLink} {rid? : Option SeLe4n.ReplyId}
    {chain : List SeLe4n.ReplyId}
    (h : donationChainWalk st expect fuel rid? = some chain) :
    ∀ fuel', fuel ≤ fuel' → donationChainWalk st expect fuel' rid? = some chain := by
  intro fuel' hLe
  induction fuel' with
  | zero =>
    have hZero : fuel = 0 := Nat.le_zero.mp hLe
    subst hZero; exact h
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hLe with hEq | hLt
    · subst hEq; exact h
    · exact donationChainWalk_mono st m expect rid? chain (ih (Nat.lt_succ_iff.mp hLt))

theorem donationChainFrom_mono (st : SystemState) (scId : SeLe4n.SchedContextId) :
    ∀ (fuel : Nat) (rid? : Option SeLe4n.ReplyId) (chain : List SeLe4n.ReplyId),
      donationChainFrom st scId fuel rid? = some chain →
      donationChainFrom st scId (fuel + 1) rid? = some chain :=
  fun fuel rid? chain h => donationChainWalk_mono st fuel (.head scId) rid? chain h

theorem donationChainFrom_mono_le (st : SystemState) (scId : SeLe4n.SchedContextId)
    {fuel : Nat} {rid? : Option SeLe4n.ReplyId} {chain : List SeLe4n.ReplyId}
    (h : donationChainFrom st scId fuel rid? = some chain) :
    ∀ fuel', fuel ≤ fuel' → donationChainFrom st scId fuel' rid? = some chain :=
  donationChainWalk_mono_le st h

/-- Every member of a walk resolves to a Reply carrying an upward link. -/
theorem donationChainWalk_mem (st : SystemState) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain →
      ∀ rid ∈ chain, ∃ r : Reply,
        st.objects[rid.toObjId]? = some (.reply r) ∧ r.next.isSome := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h rid hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some _ => cases h
  | succ n ih =>
    intro expect rid? chain h rid hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some rid0 =>
      obtain ⟨r, tail, hR, hNext, hRec, rfl⟩ := donationChainWalk_succ_some h
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact ⟨r, hR, by rw [hNext]; rfl⟩
      · exact ih (.frame rid0) r.prev tail hRec rid hTail

/-- Each member of a walk **answers the link it was reached by**: the first the
expected link, every later one `.frame` of an earlier member.  This is what puts
a frame on at most one stack — a Reply heading `scId` answers no link on another
context's walk, and a frame answering `rid` is on no walk `rid` is not on. -/
theorem donationChainWalk_mem_next (st : SystemState) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain →
      ∀ rid ∈ chain, ∃ r : Reply,
        st.objects[rid.toObjId]? = some (.reply r) ∧
        (r.next = some expect ∨ ∃ p ∈ chain, r.next = some (.frame p)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h rid hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some _ => cases h
  | succ n ih =>
    intro expect rid? chain h rid hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some rid0 =>
      obtain ⟨r0, tail, hR0, hNext0, hRec, rfl⟩ := donationChainWalk_succ_some h
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact ⟨r0, hR0, Or.inl hNext0⟩
      · obtain ⟨r, hR, hOr⟩ := ih (.frame rid0) r0.prev tail hRec rid hTail
        refine ⟨r, hR, ?_⟩
        rcases hOr with hEq | ⟨p, hp, hEq⟩
        · exact Or.inr ⟨rid0, List.mem_cons_self, hEq⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hEq⟩

/-- **A set of frames each naming another of the set by its upward link is on no
walk that does not start inside it.**  A walk steps down only to a frame whose
`next` names the frame it came from, so its first member in such a set would have
to be entered from outside — and every member names one inside.  The form the
splice reads of a two-frame cycle, which no context head reaches. -/
theorem donationChainWalk_not_mem_of_closed (st : SystemState) (S : SeLe4n.ReplyId → Prop)
    (hClosed : ∀ (q : SeLe4n.ReplyId) (r : Reply), S q →
      st.objects[q.toObjId]? = some (.reply r) → ∃ p, S p ∧ r.next = some (.frame p)) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain →
      (∀ p, expect = .frame p → ¬ S p) → ∀ q ∈ chain, ¬ S q := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h _ q hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some _ => cases h
  | succ n ih =>
    intro expect rid? chain h hExpect q hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some rid0 =>
      obtain ⟨r0, tail, hR0, hNext0, hRec, rfl⟩ := donationChainWalk_succ_some h
      have hNot0 : ¬ S rid0 := by
        intro hS
        obtain ⟨p, hSp, hNp⟩ := hClosed rid0 r0 hS hR0
        rw [hNp] at hNext0
        exact hExpect p (Option.some.inj hNext0).symm hSp
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact hNot0
      · exact ih (.frame rid0) r0.prev tail hRec
          (fun p hp => by cases hp; exact hNot0) q hTail

/-- Each member of a walk is either the frame the walk started from or the `prev`
of an earlier member — the downward reading of `donationChainWalk_mem_next`, and
what puts a frame no `prev` names on no chain but its own context's head. -/
theorem donationChainWalk_mem_prev (st : SystemState) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain →
      ∀ rid ∈ chain, rid? = some rid ∨
        ∃ (p : SeLe4n.ReplyId) (rp : Reply), p ∈ chain ∧
          st.objects[p.toObjId]? = some (.reply rp) ∧ rp.prev = some rid := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h rid hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some _ => cases h
  | succ n ih =>
    intro expect rid? chain h rid hMem
    cases rid? with
    | none => simp at h; subst h; cases hMem
    | some rid0 =>
      obtain ⟨r0, tail, hR0, _, hRec, rfl⟩ := donationChainWalk_succ_some h
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact Or.inl rfl
      · rcases ih (.frame rid0) r0.prev tail hRec rid hTail with hEq | ⟨p, rp, hp, hRp, hPrev⟩
        · exact Or.inr ⟨rid0, r0, List.mem_cons_self, hR0, hEq⟩
        · exact Or.inr ⟨p, rp, List.mem_cons_of_mem _ hp, hRp, hPrev⟩

/-- **A walk survives clearing one member's `prev`.**  If the post-state agrees
with the pre-state on every member's links, except that some members have had
their `prev` cleared with `next` kept, the post-state walk exists: it follows the
same frames and stops at the first cleared one.  This is what the splice's
degenerate (severed) arm costs the chain invariant — a shorter stack, never a
broken one; the reciprocating arm reconnects the stack instead
(`cutReplyFrameOut_preserves_donationChainWellFormed`). -/
theorem donationChainWalk_exists_of_agree_or_cut {st st' : SystemState} :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain →
      (∀ q ∈ chain, replyStackLinksAt? st' q = replyStackLinksAt? st q ∨
        ∃ (rq rq' : Reply), st.objects[q.toObjId]? = some (.reply rq) ∧
          st'.objects[q.toObjId]? = some (.reply rq') ∧ rq'.prev = none ∧ rq'.next = rq.next) →
      ∃ chain', donationChainWalk st' expect fuel rid? = some chain' := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h _
    cases rid? with
    | none => exact ⟨[], by simp⟩
    | some _ => cases h
  | succ n ih =>
    intro expect rid? chain h hAgree
    cases rid? with
    | none => exact ⟨[], by simp⟩
    | some rid0 =>
      obtain ⟨r0, tail, hR0, hNext0, hRec, rfl⟩ := donationChainWalk_succ_some h
      rcases hAgree rid0 List.mem_cons_self with hEq | ⟨rq, rq', hRq, hRq', hPrev', hNext'⟩
      · obtain ⟨tail', hTail'⟩ := ih (.frame rid0) r0.prev tail hRec
          (fun q hq => hAgree q (List.mem_cons_of_mem _ hq))
        refine ⟨rid0 :: tail', ?_⟩
        rw [donationChainWalk_succ]
        have hLinks : replyStackLinksAt? st' rid0 = some (r0.prev, r0.next) := by
          rw [hEq]; unfold replyStackLinksAt? SystemState.getObject?; rw [hR0]; rfl
        rw [hLinks]
        simp [hNext0, hTail']
      · have hrq : rq = r0 := KernelObject.reply.inj (Option.some.inj (hRq.symm.trans hR0))
        refine ⟨[rid0], ?_⟩
        rw [donationChainWalk_succ]
        have hLinks : replyStackLinksAt? st' rid0 = some (none, r0.next) := by
          unfold replyStackLinksAt? SystemState.getObject?; rw [hRq']; simp [hPrev', hNext', hrq]
        rw [hLinks]
        simp [hNext0]

theorem donationChainFrom_mem (st : SystemState) (scId : SeLe4n.SchedContextId) :
    ∀ (fuel : Nat) (rid? : Option SeLe4n.ReplyId) (chain : List SeLe4n.ReplyId),
      donationChainFrom st scId fuel rid? = some chain →
      ∀ rid ∈ chain, ∃ r : Reply,
        st.objects[rid.toObjId]? = some (.reply r) ∧ r.next.isSome :=
  fun fuel rid? chain h => donationChainWalk_mem st fuel (.head scId) rid? chain h

/-- **Freshness**: a Reply carrying no upward link is on no chain — the fact the
push consumes about the frame it is about to push (`donationPushFrame?` admits
only a frame with both links clear). -/
theorem not_mem_donationChainFrom_of_unlinked
    {st : SystemState} {scId : SeLe4n.SchedContextId} {fuel : Nat}
    {rid? : Option SeLe4n.ReplyId} {chain : List SeLe4n.ReplyId}
    (hChain : donationChainFrom st scId fuel rid? = some chain)
    {rid : SeLe4n.ReplyId} {r : Reply}
    (hR : st.objects[rid.toObjId]? = some (.reply r))
    (hNext : r.next = none) :
    rid ∉ chain := by
  intro hMem
  obtain ⟨r', hR', hSome⟩ := donationChainFrom_mem st scId fuel rid? chain hChain rid hMem
  rw [hR] at hR'
  have hEq : r = r' := KernelObject.reply.inj (Option.some.inj hR')
  subst hEq
  rw [hNext] at hSome; cases hSome

/-- Two states agreeing on the Reply projection at every key walk identically. -/
theorem donationChainWalk_congr {st st' : SystemState}
    (hLinks : ∀ oid : SeLe4n.ObjId,
      replyStackLinks? st'.objects[oid]? = replyStackLinks? st.objects[oid]?) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId),
      donationChainWalk st' expect fuel rid? = donationChainWalk st expect fuel rid? := by
  intro fuel
  induction fuel with
  | zero => intro expect rid?; cases rid? <;> rfl
  | succ n ih =>
    intro expect rid?
    cases rid? with
    | none => rfl
    | some rid =>
      rw [donationChainWalk_succ, donationChainWalk_succ]
      have hAt : replyStackLinksAt? st' rid = replyStackLinksAt? st rid := hLinks rid.toObjId
      rw [hAt]
      cases replyStackLinksAt? st rid with
      | none => rfl
      | some pair =>
        obtain ⟨below, up⟩ := pair
        simp only
        rw [ih (.frame rid) below]

theorem donationChainFrom_congr {st st' : SystemState} (scId : SeLe4n.SchedContextId)
    (hLinks : ∀ oid : SeLe4n.ObjId,
      replyStackLinks? st'.objects[oid]? = replyStackLinks? st.objects[oid]?) :
    ∀ (fuel : Nat) (rid? : Option SeLe4n.ReplyId),
      donationChainFrom st' scId fuel rid? = donationChainFrom st scId fuel rid? :=
  fun fuel rid? => donationChainWalk_congr hLinks fuel (.head scId) rid?

theorem donationChainWalk_length_le (st : SystemState) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain → chain.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h
    cases rid? with
    | none => simp at h; subst h; exact Nat.le_refl 0
    | some _ => cases h
  | succ n ih =>
    intro expect rid? chain h
    cases rid? with
    | none => simp at h; subst h; exact Nat.zero_le _
    | some rid =>
      obtain ⟨r, tail, _, _, hRec, rfl⟩ := donationChainWalk_succ_some h
      exact Nat.succ_le_succ (ih (.frame rid) r.prev tail hRec)

theorem donationChainFrom_length_le (st : SystemState) (scId : SeLe4n.SchedContextId) :
    ∀ (fuel : Nat) (rid? : Option SeLe4n.ReplyId) (chain : List SeLe4n.ReplyId),
      donationChainFrom st scId fuel rid? = some chain → chain.length ≤ fuel :=
  fun fuel rid? chain h => donationChainWalk_length_le st fuel (.head scId) rid? chain h

/-- **A walk from a frame is a function of the frame alone**: whatever link it
was expected to answer and whatever fuel sufficed, two successful walks from the
same frame return the same chain.  The first step pins the expected link (the
frame's `next` answers exactly one), and every later step is the same recursion. -/
theorem donationChainWalk_deterministic (st : SystemState) :
    ∀ (f₁ : Nat) (e₁ e₂ : ReplyStackLink) (f₂ : Nat) (rid? : Option SeLe4n.ReplyId)
      (c₁ c₂ : List SeLe4n.ReplyId),
      donationChainWalk st e₁ f₁ rid? = some c₁ →
      donationChainWalk st e₂ f₂ rid? = some c₂ → c₁ = c₂ := by
  intro f₁
  induction f₁ with
  | zero =>
    intro e₁ e₂ f₂ rid? c₁ c₂ h₁ h₂
    cases rid? with
    | none => simp at h₁ h₂; subst h₁; subst h₂; rfl
    | some _ => cases h₁
  | succ n ih =>
    intro e₁ e₂ f₂ rid? c₁ c₂ h₁ h₂
    cases rid? with
    | none => simp at h₁ h₂; subst h₁; subst h₂; rfl
    | some rid =>
      cases f₂ with
      | zero => cases h₂
      | succ m =>
        obtain ⟨r, t₁, hR, _, hRec₁, rfl⟩ := donationChainWalk_succ_some h₁
        obtain ⟨r', t₂, hR', _, hRec₂, rfl⟩ := donationChainWalk_succ_some h₂
        rw [hR] at hR'
        have hEq : r = r' := KernelObject.reply.inj (Option.some.inj hR')
        subst hEq
        rw [ih (.frame rid) (.frame rid) m r.prev t₁ t₂ hRec₁ hRec₂]

theorem donationChainFrom_deterministic (st : SystemState) (scId : SeLe4n.SchedContextId)
    {f₁ f₂ : Nat} {rid? : Option SeLe4n.ReplyId} {c₁ c₂ : List SeLe4n.ReplyId}
    (h₁ : donationChainFrom st scId f₁ rid? = some c₁)
    (h₂ : donationChainFrom st scId f₂ rid? = some c₂) :
    c₁ = c₂ :=
  donationChainWalk_deterministic st f₁ (.head scId) (.head scId) f₂ rid? c₁ c₂ h₁ h₂

/-- Every suffix of a walk beginning at a member is itself a walk from that
member — for some expected link and no more fuel. -/
theorem donationChainWalk_suffix_walk (st : SystemState) :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (pre : List SeLe4n.ReplyId) (rid : SeLe4n.ReplyId) (rest : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some (pre ++ rid :: rest) →
      ∃ (f : Nat) (e : ReplyStackLink), f ≤ fuel ∧
        donationChainWalk st e f (some rid) = some (rid :: rest) := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? pre rid rest h
    cases rid? with
    | none => simp at h
    | some _ => cases h
  | succ n ih =>
    intro expect rid? pre rid rest h
    cases rid? with
    | none => simp at h
    | some rid0 =>
      obtain ⟨r, tail, hR, hNext, hRec, hEq⟩ := donationChainWalk_succ_some h
      cases pre with
      | nil =>
        simp only [List.nil_append] at hEq
        obtain ⟨hRid, hTail⟩ := List.cons.inj hEq
        subst hRid; subst hTail
        exact ⟨n + 1, expect, Nat.le_refl _, h⟩
      | cons p ps =>
        simp only [List.cons_append] at hEq
        have hTail := (List.cons.inj hEq).2
        subst hTail
        obtain ⟨f, e, hLe, hWalk⟩ := ih (.frame rid0) r.prev ps rid rest hRec
        exact ⟨f, e, Nat.le_succ_of_le hLe, hWalk⟩

theorem donationChainFrom_suffix_walk (st : SystemState) (scId : SeLe4n.SchedContextId) :
    ∀ (fuel : Nat) (rid? : Option SeLe4n.ReplyId) (pre : List SeLe4n.ReplyId)
      (rid : SeLe4n.ReplyId) (rest : List SeLe4n.ReplyId),
      donationChainFrom st scId fuel rid? = some (pre ++ rid :: rest) →
      ∃ (f : Nat) (e : ReplyStackLink), f ≤ fuel ∧
        donationChainWalk st e f (some rid) = some (rid :: rest) :=
  fun fuel rid? pre rid rest h =>
    donationChainWalk_suffix_walk st fuel (.head scId) rid? pre rid rest h

/-- **Acyclicity is derived, not assumed.**  A frame never appears again below
itself: the walk from its second occurrence would return a proper suffix of the
walk from the first, and a walk from a frame is a function of the frame alone. -/
theorem donationChainWalk_head_not_mem_tail (st : SystemState)
    {fuel : Nat} {expect : ReplyStackLink} {rid : SeLe4n.ReplyId}
    {rest : List SeLe4n.ReplyId}
    (h : donationChainWalk st expect fuel (some rid) = some (rid :: rest)) :
    rid ∉ rest := by
  intro hMem
  obtain ⟨pre, post, hSplit⟩ := List.append_of_mem hMem
  have hFull : donationChainWalk st expect fuel (some rid)
      = some ((rid :: pre) ++ rid :: post) := by
    rw [h, hSplit]; rfl
  obtain ⟨f, e, _, hSuffix⟩ :=
    donationChainWalk_suffix_walk st fuel expect (some rid) (rid :: pre) rid post hFull
  have hEqChains : rid :: rest = rid :: post :=
    donationChainWalk_deterministic st fuel expect e f (some rid) _ _ h hSuffix
  have hRest : rest = post := (List.cons.inj hEqChains).2
  rw [hSplit] at hRest
  have hLen : (pre ++ rid :: post).length = post.length := congrArg List.length hRest
  simp only [List.length_append, List.length_cons] at hLen
  omega

theorem donationChainFrom_head_not_mem_tail (st : SystemState)
    (scId : SeLe4n.SchedContextId) {fuel : Nat} {rid : SeLe4n.ReplyId}
    {rest : List SeLe4n.ReplyId}
    (h : donationChainFrom st scId fuel (some rid) = some (rid :: rest)) :
    rid ∉ rest :=
  donationChainWalk_head_not_mem_tail st h

/-- **The walk reads only its own members.**  Two states that agree on the Reply
projection at every member of a chain walk it identically from the same start —
the congruence a step that rewrites keys *off* the chain needs, where
`donationChainWalk_congr` (agreement at every key) is false of it. -/
theorem donationChainWalk_congr_on_chain {st st' : SystemState} :
    ∀ (fuel : Nat) (expect : ReplyStackLink) (rid? : Option SeLe4n.ReplyId)
      (chain : List SeLe4n.ReplyId),
      donationChainWalk st expect fuel rid? = some chain →
      (∀ rid ∈ chain, replyStackLinksAt? st' rid = replyStackLinksAt? st rid) →
      donationChainWalk st' expect fuel rid? = some chain := by
  intro fuel
  induction fuel with
  | zero =>
    intro expect rid? chain h _
    cases rid? with
    | none => simpa using h
    | some _ => cases h
  | succ n ih =>
    intro expect rid? chain h hAgree
    cases rid? with
    | none => simpa using h
    | some rid =>
      obtain ⟨r, tail, hR, hNext, hRec, rfl⟩ := donationChainWalk_succ_some h
      rw [donationChainWalk_succ]
      have hLinks : replyStackLinksAt? st rid = some (r.prev, r.next) := by
        unfold replyStackLinksAt? SystemState.getObject?; rw [hR]; rfl
      rw [hAgree rid List.mem_cons_self, hLinks]
      simp only
      rw [ite_eq_left hNext,
        ih (.frame rid) r.prev tail hRec (fun x hx => hAgree x (List.mem_cons_of_mem _ hx))]
      rfl

theorem donationChainFrom_congr_on_chain {st st' : SystemState}
    (scId : SeLe4n.SchedContextId) :
    ∀ (fuel : Nat) (rid? : Option SeLe4n.ReplyId) (chain : List SeLe4n.ReplyId),
      donationChainFrom st scId fuel rid? = some chain →
      (∀ rid ∈ chain, replyStackLinksAt? st' rid = replyStackLinksAt? st rid) →
      donationChainFrom st' scId fuel rid? = some chain :=
  fun fuel rid? chain h hAgree =>
    donationChainWalk_congr_on_chain fuel (.head scId) rid? chain h hAgree

/-- WS-OD OD2.4 / `v0.35.4`: **the SchedContext donation chain is well formed.**

Five fields, each a *relation* rather than the presence of a link, and each the
answer to one question a reader of the stack asks.

* `replyWellFormed` — every stored Reply satisfies `Reply.wellFormed`: a Reply
  whose caller is gone carries no stack link.  This is what makes `Reply.isFree`
  the exact test for "may be linked or retyped", and what rules a consumed frame
  out from below a head: a frame the pop reaches always has a blocked caller to
  hand the context back to.
* `headLinkReciprocal` — a context's head (`scReply = some rid`) resolves to a
  Reply that **heads this context** (`next = some (.head scId)`).  This is the
  fact `donationHeadOf?` validates, so the pop's head validation succeeds on
  every well-formed state (`donationHeadResolves_of_chainWellFormed`).
* `headLinkResolves` — the converse for heads: a Reply that says it heads a
  context names a context that exists and whose head it is.  Without it a stale
  `.head` link could survive a context's retype and be reused by the next
  context at that id.
* `prevLinkReciprocal` — every `prev` link is answered: the frame below resolves
  and links back up to the frame above (`next = some (.frame rid)`).  This is the
  fact the walk and `replyStackOuterCaller?` validate at every step, and the
  reason a stale `prev` over a reused Reply cannot redirect a context
  (plan §3.4).
* `headTerminates` — each context's stack, walked from its head, terminates:
  some fuel suffices.  With reciprocity in place the walk never fails a
  validation, so this clause is acyclicity — in principle derivable from
  `donationChainWalk_head_not_mem_tail` and the finiteness of the store, stated
  outright so every consumer has a walk to read the chain off.

* `nextLinkReciprocal` — every upward `.frame` link is answered: the frame above
  resolves and links back down (`prev = some rid`).  The final delete of a frame
  reads it, so that a frame with no `prev` is named by no frame's `next`.

**What is deliberately absent**: any completeness clause over a per-frame context
field — a frame below the head does not know its context, which is exactly what
makes the splice `O(1)`.

**Not a conjunct of `ipcInvariantFull`.**  That bundle has exactly twenty
conjuncts and a family of theorems whose size a Tier-0 gate holds equal to the
prose that quotes it; widening it is a change of a different size.  This
predicate joins `ipcReachable` and the two dispatch quiescence packs instead —
where, per the same discipline, it is *preserved* rather than assumed: the frame
family below is what every transition discharges it through. -/
structure donationChainWellFormed (st : SystemState) : Prop where
  /-- Every stored Reply is locally well formed: no stack link on a Reply whose
  caller is gone. -/
  replyWellFormed : ∀ (rid : SeLe4n.ReplyId) (r : Reply),
    st.objects[rid.toObjId]? = some (.reply r) → r.wellFormed
  /-- A context's head resolves to a Reply heading that context. -/
  headLinkReciprocal : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
    st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∀ rid : SeLe4n.ReplyId, sc.scReply = some rid →
      ∃ r : Reply, st.objects[rid.toObjId]? = some (.reply r) ∧ r.next = some (.head scId)
  /-- A Reply heading a context is that context's head. -/
  headLinkResolves : ∀ (rid : SeLe4n.ReplyId) (r : Reply) (scId : SeLe4n.SchedContextId),
    st.objects[rid.toObjId]? = some (.reply r) → r.next = some (.head scId) →
    ∃ sc : SchedContext, st.objects[scId.toObjId]? = some (.schedContext sc) ∧
      sc.scReply = some rid
  /-- Every `prev` link is answered by the frame it names. -/
  prevLinkReciprocal : ∀ (rid : SeLe4n.ReplyId) (r : Reply) (below : SeLe4n.ReplyId),
    st.objects[rid.toObjId]? = some (.reply r) → r.prev = some below →
    ∃ b : Reply, st.objects[below.toObjId]? = some (.reply b) ∧ b.next = some (.frame rid)
  /-- Each context's stack, walked from its head, terminates. -/
  headTerminates : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
    st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∃ (fuel : Nat) (chain : List SeLe4n.ReplyId),
      donationChainFrom st scId fuel sc.scReply = some chain
  /-- Every upward `.frame` link is answered by the frame it names: that frame's
  `prev` is the one below (seL4's `sym_refs` over `replyNext` / `replyPrev`). -/
  nextLinkReciprocal : ∀ (rid : SeLe4n.ReplyId) (r : Reply) (above : SeLe4n.ReplyId),
    st.objects[rid.toObjId]? = some (.reply r) → r.next = some (.frame above) →
    ∃ a : Reply, st.objects[above.toObjId]? = some (.reply a) ∧ a.prev = some rid

/-- **WS-RM (`v0.35.6`): the chain invariant with `Reply.wellFormed` relaxed at one
key** — the honest statement about the state a reply leg leaves when the frame it
answered is a stack **head**.

A head keeps its links when its caller is consumed, deliberately: the donation pop
that removes it runs in the same transition right after the reply leg and
validates the head by that very link (WS-OD plan §3.3).  So between the two the
frame at `rid` has `caller = none` and a live `.head` link, which
`Reply.wellFormed` forbids — and **only** that: the context still names the frame
and the frame still names the context, no `prev` names it (its `next` is a
`.head`, so `prevLinkReciprocal` in the pre-state admits none), and every walk is
over links nothing moved.

It stands to the reply leg as `ipcInvariantFullExceptDonationOwner` stands to the
bare reply: the composite that discharges it is where the pop runs
(`endpointReplyCrossCoreDispatch_preserves_donationChainWellFormed`), and
`donationChainWellFormed_of_except` is the upgrade. -/
structure donationChainWellFormedExcept (st : SystemState) (rid : SeLe4n.ReplyId) : Prop where
  /-- Every stored Reply **other than `rid`** is locally well formed. -/
  replyWellFormedExcept : ∀ (q : SeLe4n.ReplyId) (r : Reply), q ≠ rid →
    st.objects[q.toObjId]? = some (.reply r) → r.wellFormed
  /-- A context's head resolves to a Reply heading that context. -/
  headLinkReciprocal : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
    st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∀ q : SeLe4n.ReplyId, sc.scReply = some q →
      ∃ r : Reply, st.objects[q.toObjId]? = some (.reply r) ∧ r.next = some (.head scId)
  /-- A Reply heading a context is that context's head. -/
  headLinkResolves : ∀ (q : SeLe4n.ReplyId) (r : Reply) (scId : SeLe4n.SchedContextId),
    st.objects[q.toObjId]? = some (.reply r) → r.next = some (.head scId) →
    ∃ sc : SchedContext, st.objects[scId.toObjId]? = some (.schedContext sc) ∧
      sc.scReply = some q
  /-- Every `prev` link is answered by the frame it names. -/
  prevLinkReciprocal : ∀ (q : SeLe4n.ReplyId) (r : Reply) (below : SeLe4n.ReplyId),
    st.objects[q.toObjId]? = some (.reply r) → r.prev = some below →
    ∃ b : Reply, st.objects[below.toObjId]? = some (.reply b) ∧ b.next = some (.frame q)
  /-- Each context's stack, walked from its head, terminates. -/
  headTerminates : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
    st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∃ (fuel : Nat) (chain : List SeLe4n.ReplyId),
      donationChainFrom st scId fuel sc.scReply = some chain
  /-- Every upward `.frame` link is answered by the frame it names: that frame's
  `prev` is the one below (seL4's `sym_refs` over `replyNext` / `replyPrev`). -/
  nextLinkReciprocal : ∀ (rid : SeLe4n.ReplyId) (r : Reply) (above : SeLe4n.ReplyId),
    st.objects[rid.toObjId]? = some (.reply r) → r.next = some (.frame above) →
    ∃ a : Reply, st.objects[above.toObjId]? = some (.reply a) ∧ a.prev = some rid

/-- The whole invariant is the relaxed one plus well-formedness at the one key it
relaxes — so a composite that later removes that frame discharges the transient
by supplying exactly that fact. -/
theorem donationChainWellFormed_of_except {st : SystemState} {rid : SeLe4n.ReplyId}
    (h : donationChainWellFormedExcept st rid)
    (hAt : ∀ r : Reply, st.objects[rid.toObjId]? = some (.reply r) → r.wellFormed) :
    donationChainWellFormed st where
  replyWellFormed := by
    intro q r hq
    by_cases hEq : q = rid
    · subst hEq; exact hAt r hq
    · exact h.replyWellFormedExcept q r hEq hq
  headLinkReciprocal := h.headLinkReciprocal
  headLinkResolves := h.headLinkResolves
  prevLinkReciprocal := h.prevLinkReciprocal
  headTerminates := h.headTerminates
  nextLinkReciprocal := h.nextLinkReciprocal

/-- **What `nextLinkReciprocal` refuses**: a frame naming a frame above whose
`prev` does not name it back.  That is the state in which the frame above could
be freed by its final delete, reading only its own links, while the frame below
still names it. -/
theorem donationChainWellFormed.not_of_dangling_next {st : SystemState}
    {rid above : SeLe4n.ReplyId} {r : Reply}
    (hR : st.objects[rid.toObjId]? = some (.reply r)) (hN : r.next = some (.frame above))
    (hA : ∀ a : Reply, st.objects[above.toObjId]? = some (.reply a) → a.prev ≠ some rid) :
    ¬ donationChainWellFormed st := fun h => by
  obtain ⟨a, hA', hP⟩ := h.nextLinkReciprocal rid r above hR hN
  exact hA a hA' hP

/-- The relaxed form is weaker, at any key. -/
theorem donationChainWellFormedExcept_of_wellFormed {st : SystemState}
    (h : donationChainWellFormed st) (rid : SeLe4n.ReplyId) :
    donationChainWellFormedExcept st rid where
  replyWellFormedExcept := fun q r _ hq => h.replyWellFormed q r hq
  headLinkReciprocal := h.headLinkReciprocal
  headLinkResolves := h.headLinkResolves
  prevLinkReciprocal := h.prevLinkReciprocal
  headTerminates := h.headTerminates
  nextLinkReciprocal := h.nextLinkReciprocal

/-- WS-OD OD3.2: **the pop's head validation succeeds.**

`returnDonatedSchedContext` refuses a scheduling context whose stack head does
not resolve to a Reply heading that very context — the fail-closed guard
`donationHeadOf?` applies.  This is the property that rules that arm out, named
so that a caller states the fact it has rather than the whole chain invariant,
and so that the two ways of establishing it (the invariant itself, or a frame
across a step that writes no chain object) are visible side by side. -/
def donationHeadResolves (st : SystemState) (scId : SeLe4n.SchedContextId) : Prop :=
  ∀ sc : SchedContext, st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∃ head?, donationHeadOf? st scId sc = .ok head? ∧
      ∀ (rid : SeLe4n.ReplyId) (r : Reply) (below : SeLe4n.ReplyId),
        head? = some ⟨rid, r⟩ → r.prev = some below →
        ∃ b : Reply, st.objects[below.toObjId]? = some (.reply b)

/-- The head validation, unfolded on a resolving head. -/
theorem donationHeadOf?_of_reciprocal (st : SystemState) (scId : SeLe4n.SchedContextId)
    (sc : SchedContext) (rid : SeLe4n.ReplyId) (r : Reply)
    (hHead : sc.scReply = some rid)
    (hR : st.objects[rid.toObjId]? = some (.reply r))
    (hNext : r.next = some (.head scId)) :
    donationHeadOf? st scId sc = .ok (some ⟨rid, r⟩) := by
  unfold donationHeadOf?
  rw [hHead]
  have hGet : st.getReply? rid = some r := (SystemState.getReply?_eq_some_iff _ _ _).mpr hR
  simp only [hGet, hNext, bne_self_eq_false, Bool.false_eq_true, ite_false]

/-- WS-OD OD3.2: the chain invariant establishes the pop's head validation —
`headLinkReciprocal` is exactly what `donationHeadOf?` checks. -/
theorem donationHeadResolves_of_chainWellFormed (st : SystemState)
    (scId : SeLe4n.SchedContextId) (hChain : donationChainWellFormed st) :
    donationHeadResolves st scId := by
  intro sc hSc
  cases hR : sc.scReply with
  | none => exact ⟨none, donationHeadOf?_of_no_stack st scId sc hR, fun _ _ _ h => by cases h⟩
  | some rid =>
    obtain ⟨r, hRObj, hNext⟩ := hChain.headLinkReciprocal scId sc hSc rid hR
    refine ⟨some ⟨rid, r⟩, donationHeadOf?_of_reciprocal st scId sc rid r hR hRObj hNext, ?_⟩
    intro rid' r' below hEq hPrev
    obtain ⟨hRid, hR'⟩ := StackFrame.mk.inj (Option.some.inj hEq)
    subst hRid; subst hR'
    obtain ⟨b, hB, _⟩ := hChain.prevLinkReciprocal rid r below hRObj hPrev
    exact ⟨b, hB⟩

/-- WS-OD OD3.4: **the outer-caller resolution succeeds** — the resolver walks one
frame past the head, so it needs the head to resolve, the frame below it to
answer its link, and that frame to still have a caller. -/
def replyStackOuterCallerResolves (st : SystemState) (scId : SeLe4n.SchedContextId) : Prop :=
  ∀ sc : SchedContext, st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∃ outer?, replyStackOuterCaller? st scId = .ok outer?

/-- **A context whose outer caller resolves has a resolving head**: the
resolver's success validates the head (`donationHeadOf?`) and reads the frame
below it. -/
theorem donationHeadResolves_of_outerCallerResolves (st : SystemState)
    (scId : SeLe4n.SchedContextId) (h : replyStackOuterCallerResolves st scId) :
    donationHeadResolves st scId := by
  intro sc hSc
  obtain ⟨n, hRes⟩ := h sc hSc
  have hGetSc : st.getSchedContext? scId = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc
  unfold replyStackOuterCaller? at hRes
  rw [hGetSc] at hRes
  simp only at hRes
  cases hH : donationHeadOf? st scId sc with
  | error e => rw [hH] at hRes; cases hRes
  | ok head? =>
    refine ⟨head?, rfl, fun rid r below hEq hPrev => ?_⟩
    subst hEq
    rw [hH] at hRes
    simp only at hRes
    rw [hPrev] at hRes
    simp only at hRes
    cases hGb : st.getReply? below with
    | none => rw [hGb] at hRes; cases hRes
    | some b => exact ⟨b, (SystemState.getReply?_eq_some_iff _ _ _).mp hGb⟩

/-- WS-OD OD3.4 / `v0.35.4`: the chain invariant establishes the outer-caller
resolution.  The head validation needs `headLinkReciprocal`; this needs one link
more — `prevLinkReciprocal` for the frame below the head — and `replyWellFormed`
for that frame's caller: a frame that answers a link is on a stack, and a Reply
on a stack has a caller, so the resolver never meets the consumed frame it
refuses. -/
theorem replyStackOuterCallerResolves_of_chainWellFormed (st : SystemState)
    (scId : SeLe4n.SchedContextId) (hChain : donationChainWellFormed st) :
    replyStackOuterCallerResolves st scId := by
  intro sc hSc
  have hGetSc : st.getSchedContext? scId = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hSc
  cases hR : sc.scReply with
  | none => exact ⟨none, replyStackOuterCaller?_of_no_stack st scId sc hGetSc hR⟩
  | some rid =>
    obtain ⟨r, hRObj, hNext⟩ := hChain.headLinkReciprocal scId sc hSc rid hR
    have hHead := donationHeadOf?_of_reciprocal st scId sc rid r hR hRObj hNext
    cases hPrev : r.prev with
    | none =>
      exact ⟨none, replyStackOuterCaller?_of_bottom_head st scId sc rid r hGetSc hHead hPrev⟩
    | some below =>
      obtain ⟨b, hBObj, hBNext⟩ := hChain.prevLinkReciprocal rid r below hRObj hPrev
      have hBGet : st.getReply? below = some b :=
        (SystemState.getReply?_eq_some_iff _ _ _).mpr hBObj
      have hBCaller : ∃ outer, b.caller = some outer := by
        cases hC : b.caller with
        | some outer => exact ⟨outer, rfl⟩
        | none =>
          have hWf := hChain.replyWellFormed below b hBObj hC
          rw [hWf.2] at hBNext; cases hBNext
      obtain ⟨outer, hOuter⟩ := hBCaller
      refine ⟨some outer, ?_⟩
      unfold replyStackOuterCaller?
      rw [hGetSc]
      simp only [hHead, hPrev, hBGet, hBNext, bne_self_eq_false, Bool.false_eq_true, ite_false,
        hOuter]

/-- WS-OD OD2.6: the chain invariant holds of a store holding neither Replies nor
SchedContexts — the empty boot store. -/
theorem donationChainWellFormed_of_no_reply_or_schedContext
    (st : SystemState)
    (hNoReply : ∀ (rid : SeLe4n.ReplyId) (r : Reply),
      st.objects[rid.toObjId]? ≠ some (.reply r))
    (hNoSc : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
      st.objects[scId.toObjId]? ≠ some (.schedContext sc)) :
    donationChainWellFormed st :=
  ⟨fun rid r hR => absurd hR (hNoReply rid r),
   fun scId sc hSc => absurd hSc (hNoSc scId sc),
   fun rid r _ hR _ => absurd hR (hNoReply rid r),
   fun rid r _ hR _ => absurd hR (hNoReply rid r),
   fun scId sc hSc => absurd hSc (hNoSc scId sc),
   fun rid r _ hR _ => absurd hR (hNoReply rid r)⟩

/-- WS-OD OD2.6: the chain invariant holds of a store in which no Reply carries a
link and no context heads a stack — the two dispatch-pack witnesses. -/
theorem donationChainWellFormed_of_no_donations
    (st : SystemState)
    (hReplies : ∀ (rid : SeLe4n.ReplyId) (r : Reply),
      st.objects[rid.toObjId]? = some (.reply r) → r.prev = none ∧ r.next = none)
    (hHeads : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
      st.objects[scId.toObjId]? = some (.schedContext sc) → sc.scReply = none) :
    donationChainWellFormed st := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rid r hR _
    exact hReplies rid r hR
  · intro scId sc hSc rid hRid
    rw [hHeads scId sc hSc] at hRid; cases hRid
  · intro rid r scId hR hNext
    rw [(hReplies rid r hR).2] at hNext; cases hNext
  · intro rid r below hR hPrev
    rw [(hReplies rid r hR).1] at hPrev; cases hPrev
  · intro scId sc hSc
    exact ⟨0, [], by rw [hHeads scId sc hSc]; simp⟩
  · intro rid r above hR hNext
    rw [(hReplies rid r hR).2] at hNext; cases hNext

-- ----------------------------------------------------------------------------
-- OD2.5: the frame family
-- ----------------------------------------------------------------------------

/-- WS-OD OD2.5 / `v0.35.4`: **the data `donationChainWellFormed` reads.**

A step frames the donation chain when it leaves every key's `replyStackLinks?`
and `schedContextStackHead?` alone **and consumes no caller link on a Reply**:
the third field says a post-state Reply with no caller had none before.  The
first two projections are exactly what the walk and the four link fields
consult; the third is what `replyWellFormed` — a Reply whose caller is gone
carries no link — needs, since a step could otherwise consume the caller of a
linked frame while framing its links, which is the one shape that is not a frame
— a head frame's consumption on the reply path, since `Reply.consumed` keeps a
head's links deliberately.  It is a *transient*, not an exception: the reply leg
leaves `donationChainWellFormedExcept` at that one key and the donation pop that
follows it in the same transition discharges it
(`endpointReplyCrossCoreDispatch_preserves_donationChainWellFormed`, WS-RM
`v0.35.6`).  A **non**-head consumption clears the links too, so it fails
`replyLinks` as well and is not a borderline case.  Every step that rewrites no Reply satisfies the
third field trivially (`of_no_chain_object_write`), and a step that *links* a
caller (`linkReply`) satisfies it vacuously.

Mirrors `replyLinkageFrame`: reflexive, transitive,
and trivially satisfied by any step that leaves the object store untouched, so a
folded transition's frame is the composition of its primitives'. -/
structure donationChainFrame (st st' : SystemState) : Prop where
  /-- No Reply is created, destroyed, or has either stack link rewritten. -/
  replyLinks : ∀ oid : SeLe4n.ObjId,
    replyStackLinks? st'.objects[oid]? = replyStackLinks? st.objects[oid]?
  /-- No SchedContext is created, destroyed, or has its stack head rewritten. -/
  stackHeads : ∀ oid : SeLe4n.ObjId,
    schedContextStackHead? st'.objects[oid]? = schedContextStackHead? st.objects[oid]?
  /-- No Reply's caller link is consumed: a post-state Reply with no caller had
  none before. -/
  callerKept : ∀ (oid : SeLe4n.ObjId) (r' : Reply),
    st'.objects[oid]? = some (.reply r') → r'.caller = none →
    ∃ r : Reply, st.objects[oid]? = some (.reply r) ∧ r.caller = none

namespace donationChainFrame

/-- Reflexivity: a state frames onto itself. -/
theorem refl (st : SystemState) : donationChainFrame st st :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ r' hR hC => ⟨r', hR, hC⟩⟩

/-- Transitivity: chain two donation-chain frames. -/
theorem trans {st st' st'' : SystemState}
    (h1 : donationChainFrame st st') (h2 : donationChainFrame st' st'') :
    donationChainFrame st st'' :=
  ⟨fun oid => (h2.replyLinks oid).trans (h1.replyLinks oid),
   fun oid => (h2.stackHeads oid).trans (h1.stackHeads oid),
   fun oid r'' hR hC =>
     let ⟨r', hR', hC'⟩ := h2.callerKept oid r'' hR hC
     h1.callerKept oid r' hR' hC'⟩

/-- WS-OD OD2.5: **the objects-equality frame.**  A scheduler-only or
machine-only step frames the chain, which reads the object store and nothing
else. -/
theorem of_objects_eq {st st' : SystemState} (hObjs : st'.objects = st.objects) :
    donationChainFrame st st' :=
  ⟨fun oid => by rw [hObjs], fun oid => by rw [hObjs],
   fun oid r' hR hC => ⟨r', by rw [← hObjs]; exact hR, hC⟩⟩

/-- WS-OD OD2.5: **the no-chain-object-write frame.**  A step that creates,
destroys or rewrites no Reply and no SchedContext frames the chain, however many
objects of other kinds it writes — which is the shape of every endpoint-queue
splice, every TCB rewrite and every scheduler write in the tree, so most
transitions reach `donationChainWellFormed_of_frame` through this. -/
theorem of_no_chain_object_write {st st' : SystemState}
    (hReply : ∀ (oid : SeLe4n.ObjId) (r : Reply),
      st'.objects[oid]? = some (.reply r) ↔ st.objects[oid]? = some (.reply r))
    (hSc : ∀ (oid : SeLe4n.ObjId) (sc : SchedContext),
      st'.objects[oid]? = some (.schedContext sc) ↔ st.objects[oid]? = some (.schedContext sc)) :
    donationChainFrame st st' := by
  refine ⟨fun oid => ?_, fun oid => ?_, fun oid r' hR hC => ⟨r', (hReply oid r').mp hR, hC⟩⟩
  · cases hPost : replyStackLinks? st'.objects[oid]? with
    | none =>
      cases hPre : replyStackLinks? st.objects[oid]? with
      | none => rfl
      | some pair =>
        obtain ⟨below, up⟩ := pair
        obtain ⟨r, hR, _, _⟩ := replyStackLinks?_eq_some_iff.mp hPre
        rw [(hReply oid r).mpr hR] at hPost
        cases hPost
    | some pair =>
      obtain ⟨below, up⟩ := pair
      obtain ⟨r, hR, hB, hU⟩ := replyStackLinks?_eq_some_iff.mp hPost
      rw [(hReply oid r).mp hR]
      simp [hB, hU]
  · cases hPost : schedContextStackHead? st'.objects[oid]? with
    | none =>
      cases hPre : schedContextStackHead? st.objects[oid]? with
      | none => rfl
      | some head =>
        obtain ⟨sc, hSc', _⟩ := schedContextStackHead?_eq_some_iff.mp hPre
        rw [(hSc oid sc).mpr hSc'] at hPost
        cases hPost
    | some head =>
      obtain ⟨sc, hSc', hH⟩ := schedContextStackHead?_eq_some_iff.mp hPost
      rw [(hSc oid sc).mp hSc']
      simp [hH]

/-- WS-ZA ZA4.5: a step that writes only run-queue links frames the chain — it
writes no Reply and no SchedContext. -/
theorem of_objectsAgreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st) :
    donationChainFrame st st' :=
  of_no_chain_object_write (fun _ _ => h.get_reply_iff) (fun _ _ => h.get_schedContext_iff)

end donationChainFrame

/-- WS-OD OD2.5: a single `storeObject` frames the chain when the stored object
carries the same reply-stack data as the object it replaces, and consumes no
caller. -/
theorem donationChainFrame_of_storeObject
    {st st' : SystemState} {oid : SeLe4n.ObjId} {obj : KernelObject}
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid obj st = .ok ((), st'))
    (hLinks : replyStackLinks? (some obj) = replyStackLinks? st.objects[oid]?)
    (hHead : schedContextStackHead? (some obj) = schedContextStackHead? st.objects[oid]?)
    (hCaller : ∀ r' : Reply, obj = .reply r' → r'.caller = none →
      ∃ r : Reply, st.objects[oid]? = some (.reply r) ∧ r.caller = none) :
    donationChainFrame st st' := by
  refine ⟨fun k => ?_, fun k => ?_, fun k r' hR hC => ?_⟩
  · by_cases hk : k = oid
    · subst hk; rw [storeObject_objects_eq' st k obj _ hObjInv hStore]; exact hLinks
    · rw [storeObject_objects_ne st st' oid k obj hk hObjInv hStore]
  · by_cases hk : k = oid
    · subst hk; rw [storeObject_objects_eq' st k obj _ hObjInv hStore]; exact hHead
    · rw [storeObject_objects_ne st st' oid k obj hk hObjInv hStore]
  · by_cases hk : k = oid
    · subst hk
      rw [storeObject_objects_eq' st k obj _ hObjInv hStore] at hR
      exact hCaller r' (Option.some.inj hR) hC
    · rw [storeObject_objects_ne st st' oid k obj hk hObjInv hStore] at hR
      exact ⟨r', hR, hC⟩

/-- **WS-OD OD5.6**: a single object-store insert frames the donation chain when
the inserted object carries the same reply-stack data as the object it replaces
and consumes no caller.

The `storeObject`-free sibling of `donationChainFrame_of_storeObject`: several
transitions write the object store with a direct `ObjectStore.insert` rather than
through `storeObject`, and stating the frame once is what keeps each of them
from re-deriving the same two-case lookup split.

**WS-RM (`v0.35.6`)** re-homed it here, beside the predicate it is about.  It
was private to the cancellation shape module, and the fault-reply path needs the
same fact -- a second copy in a module the first does not import is the
one-question-two-answers shape this tree keeps paying for. -/
theorem donationChainFrame_of_objects_insert
    {st : SystemState} {k0 : SeLe4n.ObjId} {obj : KernelObject}
    (hInv : st.objects.invExt)
    (hLinks : replyStackLinks? (some obj) = replyStackLinks? st.objects[k0]?)
    (hHead : schedContextStackHead? (some obj) = schedContextStackHead? st.objects[k0]?)
    (hCaller : ∀ r' : Reply, obj = .reply r' → r'.caller = none →
      ∃ r : Reply, st.objects[k0]? = some (.reply r) ∧ r.caller = none) :
    donationChainFrame st { st with objects := st.objects.insert k0 obj } := by
  have hPoint : ∀ k : SeLe4n.ObjId,
      (st.objects.insert k0 obj)[k]? = if k = k0 then some obj else st.objects[k]? := by
    intro k
    by_cases hk : k = k0
    · subst hk
      rw [ite_eq_left rfl]
      exact ObjectStore.getElem?_insert_self st.objects k obj hInv
    · rw [ite_eq_right hk]
      exact ObjectStore.getElem?_insert_ne st.objects obj hk hInv
  refine ⟨fun k => ?_, fun k => ?_, fun k r' hR hC => ?_⟩
  · show replyStackLinks? ((st.objects.insert k0 obj)[k]?) = _
    rw [hPoint k]
    by_cases hk : k = k0
    · subst hk; rw [ite_eq_left rfl]; exact hLinks
    · rw [ite_eq_right hk]
  · show schedContextStackHead? ((st.objects.insert k0 obj)[k]?) = _
    rw [hPoint k]
    by_cases hk : k = k0
    · subst hk; rw [ite_eq_left rfl]; exact hHead
    · rw [ite_eq_right hk]
  · have hR' : (st.objects.insert k0 obj)[k]? = some (.reply r') := hR
    rw [hPoint k] at hR'
    by_cases hk : k = k0
    · subst hk
      rw [ite_eq_left rfl] at hR'
      exact hCaller r' (Option.some.inj hR') hC
    · rw [ite_eq_right hk] at hR'
      exact ⟨r', hR', hC⟩

/-- A TCB store at a key holding no Reply and no SchedContext frames the chain. -/
theorem donationChainFrame_of_storeObject_tcb
    {st st' : SystemState} {oid : SeLe4n.ObjId} {tcb : TCB}
    (hObjInv : st.objects.invExt)
    (hStore : storeObject oid (.tcb tcb) st = .ok ((), st'))
    (hNoLinks : replyStackLinks? st.objects[oid]? = none)
    (hNoHead : schedContextStackHead? st.objects[oid]? = none) :
    donationChainFrame st st' :=
  donationChainFrame_of_storeObject hObjInv hStore (by rw [hNoLinks]; rfl)
    (by rw [hNoHead]; rfl) (fun _ h => by cases h)

/-- A TCB rewrite frames the chain. -/
theorem donationChainFrame_of_tcb_rewrite
    {st st' : SystemState} {oid : SeLe4n.ObjId} {tcbOld tcb : TCB}
    (hObjInv : st.objects.invExt)
    (hOld : st.objects[oid]? = some (.tcb tcbOld))
    (hStore : storeObject oid (.tcb tcb) st = .ok ((), st')) :
    donationChainFrame st st' :=
  donationChainFrame_of_storeObject_tcb hObjInv hStore (by rw [hOld]; rfl) (by rw [hOld]; rfl)

/-- A SchedContext rewrite that keeps the stack head frames the chain. -/
theorem donationChainFrame_of_storeObject_schedContext
    {st st' : SystemState} {scId : SeLe4n.SchedContextId} {scOld sc : SchedContext}
    (hObjInv : st.objects.invExt)
    (hOld : st.objects[scId.toObjId]? = some (.schedContext scOld))
    (hHeadEq : sc.scReply = scOld.scReply)
    (hStore : storeObject scId.toObjId (.schedContext sc) st = .ok ((), st')) :
    donationChainFrame st st' :=
  donationChainFrame_of_storeObject hObjInv hStore (by rw [hOld]; rfl)
    (by rw [hOld]; simp [hHeadEq]) (fun _ h => by cases h)

/-- A Reply rewrite that keeps both stack links and consumes no caller frames the
chain. -/
theorem donationChainFrame_of_storeObject_reply
    {st st' : SystemState} {rid : SeLe4n.ReplyId} {rOld r : Reply}
    (hObjInv : st.objects.invExt)
    (hOld : st.objects[rid.toObjId]? = some (.reply rOld))
    (hPrevEq : r.prev = rOld.prev)
    (hNextEq : r.next = rOld.next)
    (hCaller : r.caller = none → rOld.caller = none)
    (hStore : storeObject rid.toObjId (.reply r) st = .ok ((), st')) :
    donationChainFrame st st' :=
  donationChainFrame_of_storeObject hObjInv hStore (by rw [hOld]; simp [hPrevEq, hNextEq])
    (by rw [hOld]; rfl)
    (fun r' hEq hC => ⟨rOld, hOld, by
      have hr : r' = r := KernelObject.reply.inj hEq.symm
      subst hr; exact hCaller hC⟩)

/-- `linkReply` frames the chain: it rewrites one Reply's `caller` from `none` to
`some`, keeping both links, and consumes nothing. -/
theorem linkReply_donationChainFrame (st st' : SystemState)
    (rid : SeLe4n.ReplyId) (caller : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkReply rid caller st = .ok ((), st')) :
    donationChainFrame st st' := by
  unfold SystemState.linkReply at hStep
  revert hStep
  cases hGet : st.getReply? rid with
  | none => intro h; cases h
  | some r =>
    simp only
    cases hFree : (r.isFree && !rid.isReserved) with
    | false => simp only [Bool.false_eq_true, ite_false]; intro h; cases h
    | true =>
      simp only [ite_true]
      intro hStore
      exact donationChainFrame_of_storeObject_reply (r := { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) })
        hObjInv ((SystemState.getReply?_eq_some_iff _ _ _).mp hGet) rfl rfl
        (fun _ => ((Reply.isFree_iff r).mp ((Bool.and_eq_true _ _).mp hFree).1).1) hStore

/-- `linkCallerReply` frames the chain: `linkReply` then a TCB store. -/
theorem linkCallerReply_donationChainFrame (st st' : SystemState)
    (caller : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId)
    (hObjInv : st.objects.invExt)
    (hStep : SystemState.linkCallerReply caller rid st = .ok ((), st')) :
    donationChainFrame st st' := by
  unfold SystemState.linkCallerReply at hStep
  revert hStep
  cases hLink : SystemState.linkReply rid caller st with
  | error _ => intro h; cases h
  | ok p1 =>
    obtain ⟨u, st1⟩ := p1; cases u
    simp only
    have hF1 := linkReply_donationChainFrame st st1 rid caller hObjInv hLink
    have hInv1 := SystemState.linkReply_preserves_objects_invExt st st1 rid caller hObjInv hLink
    cases hT : st1.getTcb? caller with
    | none => intro h; cases h
    | some tcb =>
      simp only
      cases hRO : tcb.replyObject.isNone with
      | false => simp only [Bool.false_eq_true, ite_false]; intro h; cases h
      | true =>
        simp only [ite_true]
        intro hStore
        exact hF1.trans (donationChainFrame_of_tcb_rewrite hInv1
          ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT) hStore)

/-- WS-OD OD2.5: **the frame transports the whole predicate.**  Every field is
stated over the two projections and the caller relation the frame preserves, so
no case analysis on the step is needed. -/
theorem donationChainWellFormed_of_frame {st st' : SystemState}
    (hFrame : donationChainFrame st st') (hInv : donationChainWellFormed st) :
    donationChainWellFormed st' := by
  -- The two projections at any key, read back to the pre-state.
  have hReplyPre : ∀ (oid : SeLe4n.ObjId) (r' : Reply),
      st'.objects[oid]? = some (.reply r') →
      ∃ r : Reply, st.objects[oid]? = some (.reply r) ∧ r.prev = r'.prev ∧ r.next = r'.next := by
    intro oid r' hR'
    have hEq := hFrame.replyLinks oid
    rw [hR'] at hEq
    obtain ⟨r, hR, hP, hN⟩ := replyStackLinks?_eq_some_iff.mp hEq.symm
    exact ⟨r, hR, hP, hN⟩
  have hReplyPost : ∀ (oid : SeLe4n.ObjId) (r : Reply),
      st.objects[oid]? = some (.reply r) →
      ∃ r' : Reply, st'.objects[oid]? = some (.reply r') ∧ r'.prev = r.prev ∧ r'.next = r.next := by
    intro oid r hR
    have hEq := hFrame.replyLinks oid
    rw [hR] at hEq
    obtain ⟨r', hR', hP, hN⟩ := replyStackLinks?_eq_some_iff.mp hEq
    exact ⟨r', hR', hP, hN⟩
  have hScPre : ∀ (oid : SeLe4n.ObjId) (sc' : SchedContext),
      st'.objects[oid]? = some (.schedContext sc') →
      ∃ sc : SchedContext, st.objects[oid]? = some (.schedContext sc) ∧ sc.scReply = sc'.scReply := by
    intro oid sc' hSc'
    have hEq := hFrame.stackHeads oid
    rw [hSc'] at hEq
    obtain ⟨sc, hSc, hH⟩ := schedContextStackHead?_eq_some_iff.mp hEq.symm
    exact ⟨sc, hSc, hH⟩
  have hScPost : ∀ (oid : SeLe4n.ObjId) (sc : SchedContext),
      st.objects[oid]? = some (.schedContext sc) →
      ∃ sc' : SchedContext, st'.objects[oid]? = some (.schedContext sc') ∧ sc'.scReply = sc.scReply := by
    intro oid sc hSc
    have hEq := hFrame.stackHeads oid
    rw [hSc] at hEq
    obtain ⟨sc', hSc', hH⟩ := schedContextStackHead?_eq_some_iff.mp hEq
    exact ⟨sc', hSc', hH⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rid r' hR' hC
    obtain ⟨r, hR, hCPre⟩ := hFrame.callerKept rid.toObjId r' hR' hC
    obtain ⟨r0, hR0, hP, hN⟩ := hReplyPre rid.toObjId r' hR'
    rw [hR] at hR0
    have hEq : r0 = r := KernelObject.reply.inj (Option.some.inj hR0).symm
    subst hEq
    have hWf := hInv.replyWellFormed rid r0 hR hCPre
    exact ⟨by rw [← hP]; exact hWf.1, by rw [← hN]; exact hWf.2⟩
  · intro scId sc' hSc' rid hRid
    obtain ⟨sc, hSc, hH⟩ := hScPre scId.toObjId sc' hSc'
    obtain ⟨r, hR, hNext⟩ := hInv.headLinkReciprocal scId sc hSc rid (by rw [hH]; exact hRid)
    obtain ⟨r', hR', _, hN⟩ := hReplyPost rid.toObjId r hR
    exact ⟨r', hR', by rw [hN]; exact hNext⟩
  · intro rid r' scId hR' hNext'
    obtain ⟨r, hR, _, hN⟩ := hReplyPre rid.toObjId r' hR'
    obtain ⟨sc, hSc, hHead⟩ := hInv.headLinkResolves rid r scId hR (by rw [hN]; exact hNext')
    obtain ⟨sc', hSc', hH⟩ := hScPost scId.toObjId sc hSc
    exact ⟨sc', hSc', by rw [hH]; exact hHead⟩
  · intro rid r' below hR' hPrev'
    obtain ⟨r, hR, hP, _⟩ := hReplyPre rid.toObjId r' hR'
    obtain ⟨b, hB, hBNext⟩ := hInv.prevLinkReciprocal rid r below hR (by rw [hP]; exact hPrev')
    obtain ⟨b', hB', _, hBN⟩ := hReplyPost below.toObjId b hB
    exact ⟨b', hB', by rw [hBN]; exact hBNext⟩
  · intro scId sc' hSc'
    obtain ⟨sc, hSc, hH⟩ := hScPre scId.toObjId sc' hSc'
    obtain ⟨fuel, chain, hChain⟩ := hInv.headTerminates scId sc hSc
    refine ⟨fuel, chain, ?_⟩
    rw [hH] at hChain
    unfold donationChainFrom at hChain ⊢
    rw [donationChainWalk_congr hFrame.replyLinks]
    exact hChain
  · intro q r' above hR' hNext'
    obtain ⟨r, hR, _, hN⟩ := hReplyPre q.toObjId r' hR'
    obtain ⟨a, hA, hAP⟩ := hInv.nextLinkReciprocal q r above hR (by rw [hN]; exact hNext')
    obtain ⟨a', hA', hAP', _⟩ := hReplyPost above.toObjId a hA
    exact ⟨a', hA', by rw [hAP']; exact hAP⟩

/-- **WS-RM (`v0.35.6`): the frame transports the relaxed form too**, at the same
key — so a step that moves no chain data cannot turn the head transient into a
different one.  Every clause but the first is the unrelaxed clause verbatim; the
first is the unrelaxed argument with the exempt key carried through. -/
theorem donationChainWellFormedExcept_of_frame {st st' : SystemState}
    {rid : SeLe4n.ReplyId} (hFrame : donationChainFrame st st')
    (hInv : donationChainWellFormedExcept st rid) :
    donationChainWellFormedExcept st' rid := by
  have hReplyPre : ∀ (oid : SeLe4n.ObjId) (r' : Reply),
      st'.objects[oid]? = some (.reply r') →
      ∃ r : Reply, st.objects[oid]? = some (.reply r) ∧ r.prev = r'.prev ∧ r.next = r'.next := by
    intro oid r' hR'
    have hEq := hFrame.replyLinks oid
    rw [hR'] at hEq
    obtain ⟨r, hR, hP, hN⟩ := replyStackLinks?_eq_some_iff.mp hEq.symm
    exact ⟨r, hR, hP, hN⟩
  have hReplyPost : ∀ (oid : SeLe4n.ObjId) (r : Reply),
      st.objects[oid]? = some (.reply r) →
      ∃ r' : Reply, st'.objects[oid]? = some (.reply r') ∧ r'.prev = r.prev ∧ r'.next = r.next := by
    intro oid r hR
    have hEq := hFrame.replyLinks oid
    rw [hR] at hEq
    obtain ⟨r', hR', hP, hN⟩ := replyStackLinks?_eq_some_iff.mp hEq
    exact ⟨r', hR', hP, hN⟩
  have hScPre : ∀ (oid : SeLe4n.ObjId) (sc' : SchedContext),
      st'.objects[oid]? = some (.schedContext sc') →
      ∃ sc : SchedContext, st.objects[oid]? = some (.schedContext sc) ∧ sc.scReply = sc'.scReply := by
    intro oid sc' hSc'
    have hEq := hFrame.stackHeads oid
    rw [hSc'] at hEq
    obtain ⟨sc, hSc, hH⟩ := schedContextStackHead?_eq_some_iff.mp hEq.symm
    exact ⟨sc, hSc, hH⟩
  have hScPost : ∀ (oid : SeLe4n.ObjId) (sc : SchedContext),
      st.objects[oid]? = some (.schedContext sc) →
      ∃ sc' : SchedContext, st'.objects[oid]? = some (.schedContext sc') ∧ sc'.scReply = sc.scReply := by
    intro oid sc hSc
    have hEq := hFrame.stackHeads oid
    rw [hSc] at hEq
    obtain ⟨sc', hSc', hH⟩ := schedContextStackHead?_eq_some_iff.mp hEq
    exact ⟨sc', hSc', hH⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q r' hNe hR' hC
    obtain ⟨r, hR, hCPre⟩ := hFrame.callerKept q.toObjId r' hR' hC
    obtain ⟨r0, hR0, hP, hN⟩ := hReplyPre q.toObjId r' hR'
    rw [hR] at hR0
    have hEq : r0 = r := KernelObject.reply.inj (Option.some.inj hR0).symm
    subst hEq
    have hWf := hInv.replyWellFormedExcept q r0 hNe hR hCPre
    exact ⟨by rw [← hP]; exact hWf.1, by rw [← hN]; exact hWf.2⟩
  · intro scId sc' hSc' q hRid
    obtain ⟨sc, hSc, hH⟩ := hScPre scId.toObjId sc' hSc'
    obtain ⟨r, hR, hNext⟩ := hInv.headLinkReciprocal scId sc hSc q (by rw [hH]; exact hRid)
    obtain ⟨r', hR', _, hN⟩ := hReplyPost q.toObjId r hR
    exact ⟨r', hR', by rw [hN]; exact hNext⟩
  · intro q r' scId hR' hNext'
    obtain ⟨r, hR, _, hN⟩ := hReplyPre q.toObjId r' hR'
    obtain ⟨sc, hSc, hHead⟩ := hInv.headLinkResolves q r scId hR (by rw [hN]; exact hNext')
    obtain ⟨sc', hSc', hH⟩ := hScPost scId.toObjId sc hSc
    exact ⟨sc', hSc', by rw [hH]; exact hHead⟩
  · intro q r' below hR' hPrev'
    obtain ⟨r, hR, hP, _⟩ := hReplyPre q.toObjId r' hR'
    obtain ⟨b, hB, hBNext⟩ := hInv.prevLinkReciprocal q r below hR (by rw [hP]; exact hPrev')
    obtain ⟨b', hB', _, hBN⟩ := hReplyPost below.toObjId b hB
    exact ⟨b', hB', by rw [hBN]; exact hBNext⟩
  · intro scId sc' hSc'
    obtain ⟨sc, hSc, hH⟩ := hScPre scId.toObjId sc' hSc'
    obtain ⟨fuel, chain, hChain⟩ := hInv.headTerminates scId sc hSc
    refine ⟨fuel, chain, ?_⟩
    rw [hH] at hChain
    unfold donationChainFrom at hChain ⊢
    rw [donationChainWalk_congr hFrame.replyLinks]
    exact hChain
  · intro q r' above hR' hNext'
    obtain ⟨r, hR, _, hN⟩ := hReplyPre q.toObjId r' hR'
    obtain ⟨a, hA, hAP⟩ := hInv.nextLinkReciprocal q r above hR (by rw [hN]; exact hNext')
    obtain ⟨a', hA', hAP', _⟩ := hReplyPost above.toObjId a hA
    exact ⟨a', hA', by rw [hAP']; exact hAP⟩

/-- WS-RR RR3.7: **a linked caller is always `.blockedOnReply`.**

Reading the two clauses of `replyCallerLinkageReciprocal` in sequence: a TCB with
`replyObject = some rid` has a Reply naming it (forward), and a Reply naming a
thread has that thread `.blockedOnReply` (backward).  The composite is the fact
every de-threading proof in this phase actually uses, because its contrapositive
— *a thread that is not `.blockedOnReply` carries no reply object* — turns the
`hSenderNotReply` / `hWaiterNotReply` / `hCallerNotReply` side conditions the
bundles already carry into the "unlinked" premise the linkage frames need. -/
theorem replyCallerLinkageReciprocal.linkedIsBlockedOnReply {st : SystemState}
    (h : replyCallerLinkageReciprocal st) {tid : SeLe4n.ThreadId} {tcb : TCB}
    {rid : SeLe4n.ReplyId}
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hRO : tcb.replyObject = some rid) :
    ∃ (ep : SeLe4n.ObjId), tcb.ipcState = .blockedOnReply ep := by
  obtain ⟨r, hReply, hCaller⟩ := h.1 tid tcb rid hTcb hRO
  obtain ⟨tcb2, hTcb2, _, hBlk⟩ := h.2 rid r tid hReply hCaller
  rw [hTcb2] at hTcb
  obtain rfl := KernelObject.tcb.inj (Option.some.inj hTcb.symm)
  exact hBlk

/-- WS-RR RR3.7: the contrapositive, in the shape the bundles supply it — a thread
the transition is about to rewrite, known not to be awaiting a reply, carries no
reply object and so is invisible to `replyCallerLinkageReciprocal`. -/
theorem replyCallerLinkageReciprocal.unlinkedOfNotBlockedOnReply {st : SystemState}
    (h : replyCallerLinkageReciprocal st) {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hNotReply : ∀ (ep : SeLe4n.ObjId),
      tcb.ipcState ≠ .blockedOnReply ep) :
    tcb.replyObject = none := by
  cases hRO : tcb.replyObject with
  | none => rfl
  | some rid =>
    obtain ⟨ep, hBlk⟩ := h.linkedIsBlockedOnReply hTcb hRO
    exact absurd hBlk (hNotReply ep)

/-- WS-RR RR3.7: the reply-linkage data `replyCallerLinkageReciprocal` reads.

Three obligations, one per thing the conjunct looks at: every Reply object's
`caller` back-link, every TCB's `replyObject` forward link, and — for a TCB that
**is** linked — its `.blockedOnReply`-ness, which the backward clause demands.

An **unlinked** thread's `ipcState` is deliberately unconstrained.  That is what
makes the frame usable at all: a send blocks its sender, a wake readies its
receiver, a notification parks its waiter, and none of those touches the linkage
— provided the rewritten thread carries no reply object, which
`replyCallerLinkageReciprocal.unlinkedOfNotBlockedOnReply` derives from the
`hSenderNotReply`-shaped side conditions the bundles already have.

Mirrors `donationChainFrame`: reflexive, transitive, and trivially satisfied
by any step that leaves the object map untouched, so a folded transition's frame
is the composition of its primitives'. -/
structure replyLinkageFrame (st st' : SystemState) : Prop where
  /-- No Reply's caller back-link is created, destroyed or rewritten.

  WS-OD OD3.2: stated on the `caller` projection rather than on the whole
  object.  `replyCallerLinkageReciprocal` — the only conjunct this frame serves
  — reads exactly that field, and the donation return's reply-stack pop resets
  the popped Reply's `prev` and `next`, which makes whole-object agreement
  false of it.  Every other transition in the tree still has full identity and
  reaches this through `callerAgree_of_objectAgree`. -/
  replyCallerAgree : ∀ (rid : SeLe4n.ReplyId) (caller : Option SeLe4n.ThreadId),
    (∃ r : Reply, st'.objects[rid.toObjId]? = some (.reply r) ∧ r.caller = caller) ↔
    (∃ r : Reply, st.objects[rid.toObjId]? = some (.reply r) ∧ r.caller = caller)
  /-- Every post-state TCB came from a pre-state TCB with the same `replyObject`. -/
  pullback : ∀ (tid : SeLe4n.ThreadId) (tcb' : TCB),
    st'.objects[tid.toObjId]? = some (.tcb tcb') →
    ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb'.replyObject = tcb.replyObject
  /-- A **linked** pre-state TCB survives with the same `replyObject`, and stays
  `.blockedOnReply` if it was. -/
  pushLinked : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.replyObject = some rid →
    ∃ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') ∧
      tcb'.replyObject = tcb.replyObject ∧
      ∀ (ep : SeLe4n.ObjId),
        tcb.ipcState = .blockedOnReply ep →
        ∃ (ep' : SeLe4n.ObjId),
          tcb'.ipcState = .blockedOnReply ep'

namespace replyLinkageFrame

/-- WS-OD OD3.2: the caller-level agreement from **exact** Reply agreement — the
shape every transition but the donation return has, and the one this structure's
field asked for before the reply-stack pop existed.  Named so that a construction
site states the stronger fact it actually proves and this lemma does the
weakening once. -/
theorem callerAgree_of_objectAgree {st st' : SystemState}
    (h : ∀ (rid : SeLe4n.ReplyId) (r : Reply),
      st'.objects[rid.toObjId]? = some (.reply r) ↔ st.objects[rid.toObjId]? = some (.reply r)) :
    ∀ (rid : SeLe4n.ReplyId) (caller : Option SeLe4n.ThreadId),
      (∃ r : Reply, st'.objects[rid.toObjId]? = some (.reply r) ∧ r.caller = caller) ↔
      (∃ r : Reply, st.objects[rid.toObjId]? = some (.reply r) ∧ r.caller = caller) :=
  fun rid _ => ⟨fun ⟨r, hr, hc⟩ => ⟨r, (h rid r).mp hr, hc⟩,
                fun ⟨r, hr, hc⟩ => ⟨r, (h rid r).mpr hr, hc⟩⟩

/-- Reflexivity: a state frames onto itself. -/
theorem refl (st : SystemState) : replyLinkageFrame st st :=
  ⟨fun _ _ => Iff.rfl, fun _ tcb' h => ⟨tcb', h, rfl⟩,
   fun _ tcb _ h _ => ⟨tcb, h, rfl, fun ep hb => ⟨ep, hb⟩⟩⟩

/-- Transitivity: chain two reply-linkage frames.  The middle state's TCB is
still linked (its `replyObject` is the pre-state's), which is what lets
`pushLinked` compose. -/
theorem trans {st st' st'' : SystemState}
    (h1 : replyLinkageFrame st st') (h2 : replyLinkageFrame st' st'') :
    replyLinkageFrame st st'' :=
  ⟨fun rid c => (h2.replyCallerAgree rid c).trans (h1.replyCallerAgree rid c),
   fun tid tcb'' h => by
     obtain ⟨tcb', h', hEq'⟩ := h2.pullback tid tcb'' h
     obtain ⟨tcb, hh, hEq⟩ := h1.pullback tid tcb' h'
     exact ⟨tcb, hh, hEq'.trans hEq⟩,
   fun tid tcb rid h hRO => by
     obtain ⟨tcb', h', hEq', hBlk'⟩ := h1.pushLinked tid tcb rid h hRO
     obtain ⟨tcb'', h'', hEq'', hBlk''⟩ :=
       h2.pushLinked tid tcb' rid h' (hEq'.trans hRO)
     refine ⟨tcb'', h'', hEq''.trans hEq', fun ep hb => ?_⟩
     obtain ⟨ep', hb'⟩ := hBlk' ep hb
     exact hBlk'' ep' hb'⟩

/-- A step that leaves the object map untouched frames trivially. -/
theorem of_objects_eq {st st' : SystemState} (hObjs : st'.objects = st.objects) :
    replyLinkageFrame st st' :=
  ⟨fun _ _ => by rw [hObjs], fun _ tcb' h => ⟨tcb', by rw [hObjs] at h; exact h, rfl⟩,
   fun _ tcb _ h _ => ⟨tcb, by rw [hObjs]; exact h, rfl, fun ep hb => ⟨ep, hb⟩⟩⟩

/-- WS-ZA ZA4.5: a step writing only run-queue links keeps every reply link. -/
theorem of_objectsAgreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st) :
    replyLinkageFrame st st' := by
  refine ⟨fun rid _ => ?_, fun tid tcb' hT => ?_, fun tid tcb _ hT _ => ?_⟩
  · exact ⟨fun ⟨r, hr, hc⟩ => ⟨r, h.get_reply_iff.mp hr, hc⟩,
      fun ⟨r, hr, hc⟩ => ⟨r, h.get_reply_iff.mpr hr, hc⟩⟩
  · run_links_back h at tcb' hT
    exact ⟨tcb', hT, rfl⟩
  · run_links_fwd h at tcb hT
    exact ⟨_, hT, rfl, fun ep hb => ⟨ep, hb⟩⟩

theorem of_ntfnLinksRewritten {st st' : SystemState} (h : ntfnLinksRewritten st st') :
    replyLinkageFrame st st' := by
  refine ⟨fun rid _ => ?_, fun tid tcb' hT => ?_, fun tid tcb _ hT _ => ?_⟩
  · exact ⟨fun ⟨r, hr, hc⟩ => ⟨r, h.reply_iff.mp hr, hc⟩,
      fun ⟨r, hr, hc⟩ => ⟨r, h.reply_iff.mpr hr, hc⟩⟩
  · ntfn_links_back h at tcb' hT
    exact ⟨tcb', hT, rfl⟩
  · ntfn_links_fwd h at tcb hT
    exact ⟨_, hT, rfl, fun ep hb => ⟨ep, hb⟩⟩

/-- The pointwise form, for steps whose object map agrees key by key rather than
definitionally. -/
theorem of_getElem_eq {st st' : SystemState}
    (hObjs : ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]?) :
    replyLinkageFrame st st' :=
  ⟨fun rid _ => by rw [hObjs], fun tid tcb' h => ⟨tcb', by rw [hObjs] at h; exact h, rfl⟩,
   fun tid tcb _ h _ => ⟨tcb, by rw [hObjs]; exact h, rfl, fun ep hb => ⟨ep, hb⟩⟩⟩

/-- WS-RR RR3.7: unlinkedness transports forward across a frame — a slot whose
pre-state thread carried no reply object still carries none, because the frame
preserves `replyObject`.  The step every folded transition needs to state its
"the rewritten thread is unlinked" premise on the *intermediate* state. -/
theorem unlinked_forward {st st' : SystemState} (hF : replyLinkageFrame st st')
    {tid : SeLe4n.ThreadId}
    (hU : ∀ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) → tcb.replyObject = none) :
    ∀ tcb', st'.objects[tid.toObjId]? = some (.tcb tcb') → tcb'.replyObject = none := by
  intro tcb' hTcb'
  obtain ⟨tcb, hTcb, hEq⟩ := hF.pullback tid tcb' hTcb'
  rw [hEq]; exact hU tcb hTcb

end replyLinkageFrame

/-- WS-RR RR3.7: `replyCallerLinkageReciprocal` preservation from the reusable
frame — the de-threading lever for every transition that does not itself create
or consume a caller↔Reply edge. -/
theorem replyCallerLinkageReciprocal_of_frame {st st' : SystemState}
    (hFrame : replyLinkageFrame st st')
    (hInv : replyCallerLinkageReciprocal st) :
    replyCallerLinkageReciprocal st' := by
  refine ⟨fun tid tcb' rid hTcb' hRO' => ?_, fun rid r tid hReply' hCaller => ?_⟩
  · obtain ⟨tcb, hTcb, hEq⟩ := hFrame.pullback tid tcb' hTcb'
    obtain ⟨r, hReply, hCaller⟩ := hInv.1 tid tcb rid hTcb (hEq ▸ hRO')
    exact (hFrame.replyCallerAgree rid (some tid)).mpr ⟨r, hReply, hCaller⟩
  · obtain ⟨r0, hReply0, hCaller0⟩ :=
      (hFrame.replyCallerAgree rid (some tid)).mp ⟨r, hReply', hCaller⟩
    obtain ⟨tcb, hTcb, hRO, hBlk⟩ := hInv.2 rid r0 tid hReply0 hCaller0
    obtain ⟨tcb', hTcb', hEq, hBlk'⟩ := hFrame.pushLinked tid tcb rid hTcb hRO
    obtain ⟨ep, hb⟩ := hBlk
    exact ⟨tcb', hTcb', hEq.trans hRO, hBlk' ep hb⟩

-- ============================================================================
-- Z7-I: Donation budget transfer consistency
-- ============================================================================

/-- Z7-I: At most one thread holds a given SchedContext at any time.

If a SchedContext is donated (some thread has `.donated(scId, _)` binding),
then no other thread has `.bound(scId)` or `.donated(scId, _)` binding for
the same SchedContext. This prevents double-spending of CPU budget. -/
def donationBudgetTransfer (st : SystemState) : Prop :=
  ∀ (tid1 tid2 : SeLe4n.ThreadId) (tcb1 tcb2 : TCB)
    (scId : SeLe4n.SchedContextId),
    st.objects[tid1.toObjId]? = some (.tcb tcb1) →
    st.objects[tid2.toObjId]? = some (.tcb tcb2) →
    tid1 ≠ tid2 →
    tcb1.schedContextBinding.scId? = some scId →
    tcb2.schedContextBinding.scId? = some scId →
    False

-- ============================================================================
-- Z7: Default state proofs for donation invariants
-- ============================================================================

/-- Z7: donationChainAcyclic holds trivially when no TCBs have donated bindings. -/
theorem donationChainAcyclic_of_no_donated
    (st : SystemState)
    (hNone : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ scId owner, tcb.schedContextBinding ≠ .donated scId owner) :
    donationChainAcyclic st := by
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 _
  exact absurd hB1 (hNone tid1 tcb1 h1 scId1 tid2)

-- ============================================================================
-- AG8-F: Donation Chain Cycle Prevention (H3-PROOF-03)
-- ============================================================================

/-- AG8-F: `donationOwnerValid` subsumes `donationChainAcyclic`.

Proves that 2-cycles are structurally impossible when donation owners
have `.unbound` bindings (Finding F-3: the donor relinquishes its
SchedContext on donation). If thread `tid1` has `.donated scId1 tid2`, then
by `donationOwnerValid`, `tid2` has `.unbound`. Since `.unbound` and
`.donated` are distinct constructors of `SchedContextBinding`, `tid2` cannot
simultaneously have `.donated scId2 tid1`. Contradiction. -/
theorem donationOwnerValid_implies_donationChainAcyclic
    (st : SystemState)
    (hDOV : donationOwnerValid st) :
    donationChainAcyclic st := by
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 hTcb1 hTcb2 hDon1 hDon2
  -- tid1 has .donated scId1 tid2, so by donationOwnerValid:
  -- tid2 (the owner) has .unbound
  have ⟨_, hOwner⟩ := hDOV tid1 tcb1 scId1 tid2 hTcb1 hDon1
  obtain ⟨ownerTcb, hOwnerTcb, hBound, _⟩ := hOwner
  -- Equate ownerTcb with tcb2: both come from st.objects[tid2.toObjId]?
  rw [hTcb2] at hOwnerTcb
  cases hOwnerTcb -- ownerTcb = tcb2
  -- Now: hBound : tcb2.schedContextBinding = .unbound
  --      hDon2  : tcb2.schedContextBinding = .donated scId2 tid1
  -- .unbound ≠ .donated — constructor disjointness
  rw [hDon2] at hBound; cases hBound

/-- AG8-F: Donation chains cannot extend beyond length 1.

If thread `tid` has `.donated scId owner`, then by `donationOwnerValid`,
the `owner` has `schedContextBinding = .unbound` (Finding F-3: the donor
relinquishes its SchedContext on donation). Since `.unbound` and
`.donated` are distinct constructors of `SchedContextBinding`, the owner
cannot also have a `.donated` binding. This prevents donation chains of
length ≥ 2 entirely — not just cycles, but all extensions. -/
theorem donationChain_no_extension
    (st : SystemState)
    (hDOV : donationOwnerValid st)
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb))
    (hDonated : tcb.schedContextBinding = .donated scId owner) :
    ∀ (ownerTcb : TCB),
      st.objects[owner.toObjId]? = some (.tcb ownerTcb) →
      ∀ scId2 owner2, ownerTcb.schedContextBinding ≠ .donated scId2 owner2 := by
  intro ownerTcb hOwnerTcb scId2 owner2 hContra
  have ⟨_, hOwner⟩ := hDOV tid tcb scId owner hTcb hDonated
  obtain ⟨ownerTcb', hOwnerTcb', hBound, _⟩ := hOwner
  rw [hOwnerTcb] at hOwnerTcb'
  cases hOwnerTcb' -- ownerTcb' = ownerTcb
  -- hBound : ownerTcb.schedContextBinding = .unbound
  -- hContra : ownerTcb.schedContextBinding = .donated scId2 owner2
  rw [hContra] at hBound; cases hBound

-- ============================================================================
-- IPC de-threading D6: SchedContext-binding frame for `donationBudgetTransfer`
-- ============================================================================

/-- AG8-F: Blocked-on-reply threads cannot initiate calls.
A thread in `.blockedOnReply` state has `ipcState ≠ .ready`, so it
cannot enter `endpointCall` (which requires `.ready` state per the
`runnableThreadIpcReady` scheduler invariant — only `.ready` threads
are in the runnable queue and thus dispatched to execute). -/
theorem blockedOnReply_cannot_call
    (ipcState : ThreadIpcState)
    (epId : SeLe4n.ObjId)
    (h : ipcState = .blockedOnReply epId) :
    ipcState ≠ .ready := by
  rw [h]; intro hContra; cases hContra

/-- Z7: donationOwnerValid holds vacuously when no TCBs have donated bindings. -/
theorem donationOwnerValid_of_no_donated
    (st : SystemState)
    (hNone : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      ∀ scId owner, tcb.schedContextBinding ≠ .donated scId owner) :
    donationOwnerValid st := by
  intro tid tcb scId owner hTcb hBinding
  exact absurd hBinding (hNone tid tcb hTcb scId owner)

/-- Z7: donationBudgetTransfer holds trivially when no two threads share a SchedContext. -/
theorem donationBudgetTransfer_of_no_shared
    (st : SystemState)
    (hNone : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding = .unbound) :
    donationBudgetTransfer st := by
  intro tid1 tid2 tcb1 tcb2 scId h1 h2 _ hB1 _
  have := hNone tid1 tcb1 h1
  simp [this, SchedContextBinding.scId?] at hB1

-- ============================================================================
-- IPC de-threading D6: SchedContext-binding frame for `donationBudgetTransfer`
-- ============================================================================

-- `sameSchedContextBindings` and its `refl` / `trans` / `of_objects_eq` were declared
-- here from IPC de-threading D6 until WS-RR RR8.12 Cut C1 (`v0.35.160`), which moved
-- them to `IPC/Operations/Endpoint.lean`, beside the two primitives that write the
-- field they frame: `IPC/Operations/Donation.lean` needs the frame at the resolver
-- `callDonationSchedContext?` and could not import this module (register row 55).
-- The namespace is unchanged, so every citation resolves as before; the two
-- invariant consumers below stay here because they read `donationBudgetTransfer`
-- and `donationOwnerUnique`, which the operations layer does not know.

/-- IPC de-threading D6: `donationBudgetTransfer` transfers across any transition that
preserves every TCB's `schedContextBinding`.  The frame reads the two witness TCBs'
bindings back into the pre-state, where `donationBudgetTransfer st` rules out the shared
SchedContext. -/
theorem donationBudgetTransfer_of_sameSchedContextBindings
    {st st' : SystemState}
    (hSame : sameSchedContextBindings st st')
    (hDBT : donationBudgetTransfer st) :
    donationBudgetTransfer st' := by
  intro tid1 tid2 tcb1 tcb2 scId h1 h2 hNe hB1 hB2
  obtain ⟨tc1, hP1, hEq1⟩ := hSame tid1 tcb1 h1
  obtain ⟨tc2, hP2, hEq2⟩ := hSame tid2 tcb2 h2
  exact hDBT tid1 tid2 tc1 tc2 scId hP1 hP2 hNe
    (by rw [hEq1]; exact hB1) (by rw [hEq2]; exact hB2)

/-- IPC de-threading D6 (`donationOwnerUnique`): every binding-frame transition preserves
donation-owner uniqueness.  `sameSchedContextBindings` pulls each post-state `.donated _ owner`
back to a pre-state `.donated _ owner` (same owner), so two post-state donations sharing an owner
pull back to two pre-state donations sharing it — equal by `donationOwnerUnique st`. -/
theorem donationOwnerUnique_of_sameSchedContextBindings
    {st st' : SystemState}
    (hSame : sameSchedContextBindings st st')
    (hInv : donationOwnerUnique st) :
    donationOwnerUnique st' := by
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 h2 hB1 hB2
  obtain ⟨tc1, hP1, hEq1⟩ := hSame tid1 tcb1 h1
  obtain ⟨tc2, hP2, hEq2⟩ := hSame tid2 tcb2 h2
  exact hInv tid1 tid2 tc1 tc2 scId1 scId2 owner hP1 hP2
    (by rw [hEq1]; exact hB1) (by rw [hEq2]; exact hB2)

/-- IPC de-threading D6 (`donationOwnerValid`): the **forward** half of the preservation
frame, packaged so it composes through a transition's store-op decomposition with
`.trans` exactly the way `sameSchedContextBindings` does for the backward binding half.

`donationOwnerValid` reads, about a donation `tid ↦ .donated scId owner`: the donated
SchedContext `scId` (clause 1's existence + `boundThread`) and the `owner`'s TCB
(clause 2's `.unbound` binding + `.blockedOnReply` state).  Both are read on the
**owner/SchedContext** side, so they must be carried **forward** (`st → st'`):

* `scForward` — every donated SchedContext object survives the step, bound to
  the thread it was bound to (its other fields, the release-queue links among
  them, are the step's to rewrite: WS-ZA ZA6.3); and
* `ownerForward` — every thread that is `.unbound` and `.blockedOnReply` in the
  pre-state stays `.unbound` and `.blockedOnReply` in the post-state (so it is still a
  valid donation owner).

A transition's `tid`-side binding is pulled **backward** by `sameSchedContextBindings`;
the two together feed `donationOwnerValid_of_frames`. -/
structure donationOwnerFrame (st st' : SystemState) : Prop where
  scForward : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
    st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∃ sc' : SchedContext, st'.objects[scId.toObjId]? = some (.schedContext sc') ∧
      sc'.boundThread = sc.boundThread
  ownerForward : ∀ (owner : SeLe4n.ThreadId) (ownerTcb : TCB),
    st.objects[owner.toObjId]? = some (.tcb ownerTcb) →
    ownerTcb.schedContextBinding.isDonated = false →
    (∃ epId, ownerTcb.ipcState = .blockedOnReply epId) →
    ∃ ownerTcb', st'.objects[owner.toObjId]? = some (.tcb ownerTcb') ∧
      ownerTcb'.schedContextBinding.isDonated = false ∧
      ∃ epId, ownerTcb'.ipcState = .blockedOnReply epId

namespace donationOwnerFrame

/-- Reflexivity: a state frames onto itself. -/
theorem refl (st : SystemState) : donationOwnerFrame st st :=
  ⟨fun _ sc h => ⟨sc, h, rfl⟩, fun _ ownerTcb h hU hR => ⟨ownerTcb, h, hU, hR⟩⟩

/-- Transitivity: chain two donation-owner frames. -/
theorem trans {st st' st'' : SystemState}
    (h1 : donationOwnerFrame st st') (h2 : donationOwnerFrame st' st'') :
    donationOwnerFrame st st'' :=
  ⟨fun scId sc h => by
     obtain ⟨sc1, h1', hb1⟩ := h1.scForward scId sc h
     obtain ⟨sc2, h2', hb2⟩ := h2.scForward scId sc1 h1'
     exact ⟨sc2, h2', hb2.trans hb1⟩,
   fun owner ownerTcb h hU hR => by
     obtain ⟨t', h', hU', hR'⟩ := h1.ownerForward owner ownerTcb h hU hR
     exact h2.ownerForward owner t' h' hU' hR'⟩

/-- A step that leaves the object map untouched frames trivially (scheduler-only
ops: `removeRunnable`, `ensureRunnable`, `removeRunnableOnCore`, …). -/
theorem of_objects_eq {st st' : SystemState}
    (hEq : st'.objects = st.objects) : donationOwnerFrame st st' :=
  ⟨fun _ sc h => ⟨sc, by rw [hEq]; exact h, rfl⟩,
   fun owner ownerTcb h hU hR => ⟨ownerTcb, by rw [hEq]; exact h, hU, hR⟩⟩

/-- WS-ZA ZA4.5: a step writing only run-queue links frames every owner. -/
theorem of_objectsAgreeOffRunLinks {st st' : SystemState} (h : st'.objectsAgreeOffRunLinks st) :
    donationOwnerFrame st st' := by
  refine ⟨fun _ sc hSc => ⟨sc, h.get_schedContext_iff.mpr hSc, rfl⟩, fun owner ownerTcb hT hU hR => ?_⟩
  run_links_fwd h at ownerTcb hT
  exact ⟨_, hT, hU, hR⟩

theorem of_ntfnLinksRewritten {st st' : SystemState} (h : ntfnLinksRewritten st st') :
    donationOwnerFrame st st' := by
  refine ⟨fun _ sc hSc => ⟨sc, h.schedContext_iff.mpr hSc, rfl⟩, fun owner ownerTcb hT hU hR => ?_⟩
  ntfn_links_fwd h at ownerTcb hT
  exact ⟨_, hT, hU, hR⟩

end donationOwnerFrame

/-- IPC de-threading D6 (`donationOwnerValid`): the reusable preservation frame.

A transition preserves `donationOwnerValid` whenever it preserves every TCB's
`schedContextBinding` **backward** (`hBind`, to pull a post-state `.donated` binding
back to the pre-state) and frames the SchedContext/owner side **forward**
(`hFrame : donationOwnerFrame`).

Binding-free, SchedContext-free, owner-non-waking transitions (the notification pair,
`endpointSendDual`) discharge `hBind` from the existing `sameSchedContextBindings`
frame and `hFrame` because the only TCBs they rewrite are the running caller / a
freshly-woken `.blockedOnReceive`|`.blockedOnNotification` thread — never a
`.blockedOnReply` donation owner — and they store no SchedContext object.  The
reply/call transitions that *do* wake the owner restore the witness through
`applyReplyDonation` / `applyCallDonation` at the donation-wrapper level, not the
bare transition. -/
theorem donationOwnerValid_of_frames
    {st st' : SystemState}
    (hBind : sameSchedContextBindings st st')
    (hFrame : donationOwnerFrame st st')
    (hInv : donationOwnerValid st) :
    donationOwnerValid st' := by
  intro tid tcb scId owner hTcb hBinding
  obtain ⟨tcbSt, hTcbSt, hBindEq⟩ := hBind tid tcb hTcb
  rw [hBinding] at hBindEq
  obtain ⟨⟨sc, hScSt, hBound⟩, ⟨ownerTcb, hOwnerSt, hUnbound, ep, hReply⟩⟩ :=
    hInv tid tcbSt scId owner hTcbSt hBindEq
  obtain ⟨sc', hSc', hBound'⟩ := hFrame.scForward scId sc hScSt
  exact ⟨⟨sc', hSc', hBound'.trans hBound⟩,
    hFrame.ownerForward owner ownerTcb hOwnerSt hUnbound ⟨ep, hReply⟩⟩

-- ============================================================================
-- WS-RR RR3.12: `donationOwnerValid`, relaxed at the thread a reply has woken
-- ============================================================================

/-- WS-RR RR3.12: `donationOwnerValid`, **relaxed at one thread**.

`donationOwnerValid` requires every donation owner to be `.blockedOnReply`, which
is the state a donor sits in from its `Call` until the answer arrives.  The
kernel's reply is deliberately *not* atomic in that respect: `endpointReply` wakes
the answered caller `.ready` and the donated SchedContext is handed back
afterwards, by `applyReplyDonation` (`endpointReplyWithDonation`) or
`applyReplyDonationOnCore` (`endpointReplyCrossCoreDispatch`) — the AUD-3 ordering,
because the server needs the donated budget *while* it replies.  Between those two
steps `donationOwnerValid` is **false** of the state whenever the answered call
donated, which is the ordinary seL4-MCS path.

`donationOwnerValidExcept st woken` is what is true there: every clause of
`donationOwnerValid` except that an owner equal to `woken` need not be
`.blockedOnReply` (it is the thread the reply just woke).  Its `.unbound` clause is
kept, so `donationChainAcyclic` still follows — see
`donationOwnerValidExcept_implies_donationChainAcyclic`.

The pair `(donationOwnerValidExcept, donationOwnerValid)` is what lets the reply
chain state honest bundles: the bare reply **establishes** the relaxed form, and the
donation return **upgrades** it back to the full one
(`returnDonatedSchedContext_establishes_donationOwnerValid_of_except`).  Before
RR3.12 the reply bundles instead threaded `donationOwnerValid` on their own
post-state — a hypothesis no state on the donating path satisfies, so those bundles
asserted nothing exactly where the donation machinery runs. -/
def donationOwnerValidExcept (st : SystemState) (woken : SeLe4n.ThreadId) : Prop :=
  ∀ (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId),
    st.objects[tid.toObjId]? = some (.tcb tcb) →
    tcb.schedContextBinding = .donated scId owner →
    (∃ sc, st.objects[scId.toObjId]? = some (.schedContext sc) ∧
      sc.boundThread = some tid) ∧
    (∃ ownerTcb, st.objects[owner.toObjId]? = some (.tcb ownerTcb) ∧
      ownerTcb.schedContextBinding.isDonated = false ∧
      (owner = woken ∨
        ∃ epId, ownerTcb.ipcState = .blockedOnReply epId))

/-- WS-RR RR3.12: the full invariant is the relaxed one at every `woken`. -/
theorem donationOwnerValidExcept_of_donationOwnerValid
    {st : SystemState} (woken : SeLe4n.ThreadId) (h : donationOwnerValid st) :
    donationOwnerValidExcept st woken := by
  intro tid tcb scId owner hTcb hBind
  obtain ⟨hSc, ownerTcb, hOwner, hUnbound, hReply⟩ := h tid tcb scId owner hTcb hBind
  exact ⟨hSc, ownerTcb, hOwner, hUnbound, Or.inr hReply⟩

/-- **WS-HP HP5.2 / `v0.35.157`: the donation a thread owns is the one its own reply
frame heads** — binding → head, the local coherence fact both the cancellation
reclaim and the reply pop's origin redirect consume.

Stated over the reply path's own resolver (`answeredFrameHeadContext?`: the thread's
`replyObject`, then `replyFrameHeadHolder?` of that frame), because it lives here
upstream of both askers.  The cancellation form — the reclaim's trigger
`Lifecycle.Suspend.cancelledCallerDonation?` answering the same pair — is the
corollary `donatedContextIsOwnerFrameHead_cancelledCallerDonation?` in
`Lifecycle/Invariant/CancellationReplyShape.lean`, where the fact was first stated at
WS-HP HP5.2 (`v0.35.39`) and where HP5.1's bridge ties the two resolvers together.
It moved here at `v0.35.157` because the reply path became its second asker and
could not see it: *when a question has one owner and an asker that cannot see it,
the owner is in the wrong layer.*

**Why it is stated and not derived.**  `donationOwnerValid` relates a donation's
owner to no reply object and `donationChainWellFormed` carries no binding clause
(see its docstring's *what is deliberately absent*), so nothing in the bundle says
the owner's frame heads the context.  It is true on the seL4-MCS path because
`donateSchedContext` mints the `.donated` binding and pushes the donor's own
`replyObject` as that context's stack head in **one** step, and every later writer
of either — the pop, the splice, the cancellation reclaim — keeps them together.
The one window in which it fails is the reply leg's, at the thread the reply just
woke (its frame consumed while the holder's binding still names it).  Registered in
`docs/REGISTERED_DEBT.md` table C beside `replyFrameHeadHolderDonation`, its
head → binding sibling. -/
def donatedContextIsOwnerFrameHead (st : SystemState) (owner : SeLe4n.ThreadId) : Prop :=
  ∀ ownerTcb, lookupTcb st owner = some ownerTcb →
    ∀ (holder : SeLe4n.ThreadId) (holderTcb : TCB) (scId : SeLe4n.SchedContextId),
      st.objects[holder.toObjId]? = some (.tcb holderTcb) →
      holderTcb.schedContextBinding = .donated scId owner →
        answeredFrameHeadContext? st owner = some (scId, holder) ∧
        lookupTcb st holder = some holderTcb

/-- **WS-HP HP5.2**: vacuous on a state that cannot resolve the owner -- the
discharge a cancellation of a reserved or absent thread takes. -/
theorem donatedContextIsOwnerFrameHead_of_no_owner (st : SystemState)
    (owner : SeLe4n.ThreadId) (h : lookupTcb st owner = none) :
    donatedContextIsOwnerFrameHead st owner := by
  intro _ hLk
  rw [h] at hLk
  cases hLk

/-- **WS-HP HP5.2**: and vacuous wherever nothing is donated by the owner -- every
state outside the passive-server pattern, which is the discharge every
cancellation with no donation to reclaim takes. -/
theorem donatedContextIsOwnerFrameHead_of_no_donation (st : SystemState)
    (owner : SeLe4n.ThreadId)
    (hNone : ∀ (holder : SeLe4n.ThreadId) (holderTcb : TCB) (scId : SeLe4n.SchedContextId),
      st.objects[holder.toObjId]? = some (.tcb holderTcb) →
      holderTcb.schedContextBinding ≠ .donated scId owner) :
    donatedContextIsOwnerFrameHead st owner :=
  fun _ _ holder holderTcb scId hAt hBind => absurd hBind (hNone holder holderTcb scId hAt)

/-- **WS-HP HP5.2: the builder, and the measurement of what the fact costs.**

Everything but two clauses comes out of `donationOwnerValid`: that the donated
context exists and is bound to the holder, and that the owner is a stored thread.
What is left over -- and therefore what this coherence fact is actually *about* --
is that the owner's own reply object **heads** that context, and that the holder is
a promotable thread id.  Neither is entailed by any invariant in this tree, which is
why the fact is stated rather than derived, and stating the builder this way is what
keeps that boundary visible instead of buried in a `Prop`. -/
theorem donatedContextIsOwnerFrameHead_of_donationOwnerValid (st : SystemState)
    (owner : SeLe4n.ThreadId)
    (hOwnerValid : donationOwnerValid st)
    (hHeads : ∀ (ownerTcb : TCB) (holder : SeLe4n.ThreadId) (holderTcb : TCB)
        (scId : SeLe4n.SchedContextId),
      lookupTcb st owner = some ownerTcb →
      st.objects[holder.toObjId]? = some (.tcb holderTcb) →
      holderTcb.schedContextBinding = .donated scId owner →
        (∃ rid, ownerTcb.replyObject = some rid ∧
          replyFrameHeadContext? st rid = some scId) ∧ ¬ holder.isReserved) :
    donatedContextIsOwnerFrameHead st owner := by
  intro ownerTcb hLkOwner holder holderTcb scId hAt hBind
  obtain ⟨⟨rid, hRO, hHead⟩, hNR⟩ := hHeads ownerTcb holder holderTcb scId hLkOwner hAt hBind
  obtain ⟨⟨sc, hScObj, hScBound⟩, _⟩ := hOwnerValid holder holderTcb scId owner hAt hBind
  refine ⟨?_, lookupTcb_of_objects_of_not_reserved st holder holderTcb hAt hNR⟩
  refine answeredFrameHeadContext?_of_head st owner rid scId holder ?_ hHead ?_
  · unfold answeredReplyObject?
    rw [getTcb?_of_lookupTcb st owner ownerTcb hLkOwner]
    simpa using hRO
  · rw [(SystemState.getSchedContext?_eq_some_iff st scId sc).mpr hScObj]
    simpa using hScBound

/-- WS-RR RR3.12: the relaxed form is the full one once nothing is donated **by**
the relaxed thread — the state the donation return leaves behind, and the state a
reply that carried no donation was in all along. -/
theorem donationOwnerValid_of_except_of_no_donation_owned_by
    {st : SystemState} {woken : SeLe4n.ThreadId}
    (h : donationOwnerValidExcept st woken)
    (hNone : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (scId : SeLe4n.SchedContextId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding ≠ .donated scId woken) :
    donationOwnerValid st := by
  intro tid tcb scId owner hTcb hBind
  obtain ⟨hSc, ownerTcb, hOwner, hUnbound, hCase⟩ := h tid tcb scId owner hTcb hBind
  refine ⟨hSc, ownerTcb, hOwner, hUnbound, ?_⟩
  cases hCase with
  | inl hEq => exact absurd hBind (hEq ▸ hNone tid tcb scId hTcb)
  | inr hReply => exact hReply

/-- WS-RR RR3.12: acyclicity survives the relaxation.  The argument reads only the
owner's `.unbound` binding — `.unbound` and `.donated` are distinct constructors —
and the relaxed form keeps that clause; only the `.blockedOnReply` clause is
dropped. -/
theorem donationOwnerValidExcept_implies_donationChainAcyclic
    (st : SystemState) (woken : SeLe4n.ThreadId)
    (hDOV : donationOwnerValidExcept st woken) :
    donationChainAcyclic st := by
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 hTcb1 hTcb2 hDon1 hDon2
  obtain ⟨_, ownerTcb, hOwnerTcb, hBound, _⟩ := hDOV tid1 tcb1 scId1 tid2 hTcb1 hDon1
  rw [hTcb2] at hOwnerTcb
  cases hOwnerTcb
  rw [hDon2] at hBound; cases hBound

/-- WS-RR RR3.12: the relaxed invariant depends only on the object store. -/
theorem donationOwnerValidExcept_of_objects_eq {st st' : SystemState}
    {woken : SeLe4n.ThreadId} (hObjs : st'.objects = st.objects)
    (h : donationOwnerValidExcept st woken) : donationOwnerValidExcept st' woken := by
  intro tid tcb scId owner hTcb hBind
  rw [hObjs] at hTcb ⊢
  exact h tid tcb scId owner hTcb hBind

/-- WS-RR RR3.12: the **forward** half of the relaxed preservation frame — the
counterpart of `donationOwnerFrame` for a transition that wakes one thread.

Both clauses `donationOwnerValidExcept` reads on the owner/SchedContext side are
carried forward: every donated SchedContext survives, and every TCB survives with
its `schedContextBinding` intact and — everywhere but at `woken` — its `ipcState`
too.  Stating `tcbForward` over *every* TCB rather than only over owners is what
makes it compose: the reply is three stores, and the thread that is an owner after
one of them need not have been one before it. -/
structure donationOwnerFrameExcept (st st' : SystemState) (woken : SeLe4n.ThreadId) :
    Prop where
  scForward : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
    st.objects[scId.toObjId]? = some (.schedContext sc) →
    ∃ sc' : SchedContext, st'.objects[scId.toObjId]? = some (.schedContext sc') ∧
      sc'.boundThread = sc.boundThread
  tcbForward : ∀ (t : SeLe4n.ThreadId) (tcb : TCB),
    st.objects[t.toObjId]? = some (.tcb tcb) →
    ∃ tcb', st'.objects[t.toObjId]? = some (.tcb tcb') ∧
      tcb'.schedContextBinding = tcb.schedContextBinding ∧
      (t = woken ∨ tcb'.ipcState = tcb.ipcState)

namespace donationOwnerFrameExcept

/-- Reflexivity: a state frames onto itself. -/
theorem refl (st : SystemState) (woken : SeLe4n.ThreadId) :
    donationOwnerFrameExcept st st woken :=
  ⟨fun _ sc h => ⟨sc, h, rfl⟩, fun _ tcb h => ⟨tcb, h, rfl, Or.inr rfl⟩⟩

/-- Transitivity: chain two relaxed frames sharing the same relaxed thread. -/
theorem trans {st st' st'' : SystemState} {woken : SeLe4n.ThreadId}
    (h1 : donationOwnerFrameExcept st st' woken)
    (h2 : donationOwnerFrameExcept st' st'' woken) :
    donationOwnerFrameExcept st st'' woken :=
  ⟨fun scId sc h => by
     obtain ⟨sc1, h1', hb1⟩ := h1.scForward scId sc h
     obtain ⟨sc2, h2', hb2⟩ := h2.scForward scId sc1 h1'
     exact ⟨sc2, h2', hb2.trans hb1⟩,
   fun t tcb h => by
     obtain ⟨tcb1, h1', hB1, hI1⟩ := h1.tcbForward t tcb h
     obtain ⟨tcb2, h2', hB2, hI2⟩ := h2.tcbForward t tcb1 h1'
     refine ⟨tcb2, h2', hB2.trans hB1, ?_⟩
     cases hI1 with
     | inl hw => exact Or.inl hw
     | inr hi1 => cases hI2 with
       | inl hw => exact Or.inl hw
       | inr hi2 => exact Or.inr (hi2.trans hi1)⟩

/-- A step that leaves the object map untouched frames trivially (scheduler-only
ops: `removeRunnable`, `ensureRunnable`, `removeRunnableOnCore`, …). -/
theorem of_objects_eq {st st' : SystemState} {woken : SeLe4n.ThreadId}
    (hEq : st'.objects = st.objects) : donationOwnerFrameExcept st st' woken :=
  ⟨fun _ sc h => ⟨sc, by rw [hEq]; exact h, rfl⟩,
   fun _ tcb h => ⟨tcb, by rw [hEq]; exact h, rfl, Or.inr rfl⟩⟩

/-- WS-ZA ZA4.5: a step writing only run-queue links frames every owner. -/
theorem of_objectsAgreeOffRunLinks {st st' : SystemState} {woken : SeLe4n.ThreadId}
    (h : st'.objectsAgreeOffRunLinks st) : donationOwnerFrameExcept st st' woken := by
  refine ⟨fun _ sc hSc => ⟨sc, h.get_schedContext_iff.mpr hSc, rfl⟩, fun _ tcb hT => ?_⟩
  run_links_fwd h at tcb hT
  exact ⟨_, hT, rfl, Or.inr rfl⟩

/-- The pointwise form: object lookups that agree everywhere frame trivially.  This
is the shape a cross-core transition's `OffSchedulerAgrees` supplies. -/
theorem of_getElem_eq {st st' : SystemState} {woken : SeLe4n.ThreadId}
    (hEq : ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]?) :
    donationOwnerFrameExcept st st' woken :=
  ⟨fun _ sc h => ⟨sc, by rw [hEq]; exact h, rfl⟩,
   fun _ tcb h => ⟨tcb, by rw [hEq]; exact h, rfl, Or.inr rfl⟩⟩

/-- Every plain donation-owner frame whose TCB side is a pointwise forward map is
also a relaxed frame — the shape a transition that touches no `ipcState` supplies
(`consumeCallerReply`, the queue-link stores). -/
theorem of_tcbForward {st st' : SystemState} {woken : SeLe4n.ThreadId}
    (hSc : ∀ (scId : SeLe4n.SchedContextId) (sc : SchedContext),
      st.objects[scId.toObjId]? = some (.schedContext sc) →
      st'.objects[scId.toObjId]? = some (.schedContext sc))
    (hTcb : ∀ (t : SeLe4n.ThreadId) (tcb : TCB),
      st.objects[t.toObjId]? = some (.tcb tcb) →
      ∃ tcb', st'.objects[t.toObjId]? = some (.tcb tcb') ∧
        tcb'.schedContextBinding = tcb.schedContextBinding ∧
        tcb'.ipcState = tcb.ipcState) :
    donationOwnerFrameExcept st st' woken :=
  ⟨fun s sc h => ⟨sc, hSc s sc h, rfl⟩, fun t tcb h => by
    obtain ⟨tcb', h', hB, hI⟩ := hTcb t tcb h
    exact ⟨tcb', h', hB, Or.inr hI⟩⟩

end donationOwnerFrameExcept

/-- WS-RR RR3.12: the relaxed counterpart of `donationOwnerValid_of_frames` — the
`tid`-side binding is pulled **backward** by `sameSchedContextBindings`, the
SchedContext/owner side carried **forward** by the relaxed frame. -/
theorem donationOwnerValidExcept_of_frames
    {st st' : SystemState} {woken : SeLe4n.ThreadId}
    (hBind : sameSchedContextBindings st st')
    (hFrame : donationOwnerFrameExcept st st' woken)
    (hInv : donationOwnerValid st) :
    donationOwnerValidExcept st' woken := by
  intro tid tcb scId owner hTcb hBinding
  obtain ⟨tcbSt, hTcbSt, hBindEq⟩ := hBind tid tcb hTcb
  rw [hBinding] at hBindEq
  obtain ⟨⟨sc, hScSt, hBound⟩, ⟨ownerTcb, hOwnerSt, hUnbound, ep, hReply⟩⟩ :=
    hInv tid tcbSt scId owner hTcbSt hBindEq
  obtain ⟨ownerTcb', hOwner', hBind', hCase⟩ := hFrame.tcbForward owner ownerTcb hOwnerSt
  obtain ⟨sc', hSc', hBound'⟩ := hFrame.scForward scId sc hScSt
  refine ⟨⟨sc', hSc', hBound'.trans hBound⟩,
    ⟨ownerTcb', hOwner', by rw [hBind']; exact hUnbound, ?_⟩⟩
  cases hCase with
  | inl hw => exact Or.inl hw
  | inr hi => exact Or.inr ⟨ep, hi.trans hReply⟩

/-- **No loan names a thread that is not waiting on a reply**, read across a
binding frame: `donationOwnerValid` puts every loan's owner on a reply wait.  The
call donation's donor obligation (`hCallerNotOwner`) at the state the donation
runs on, from the state before the call blocked the donor. -/
theorem notDonationOwner_of_notBlockedOnReply {st st' : SystemState} {x : SeLe4n.ThreadId}
    (hDOV : donationOwnerValid st) (hBind : sameSchedContextBindings st st')
    (hX : ∀ tcb, st.getTcb? x = some tcb → ∀ ep, tcb.ipcState ≠ .blockedOnReply ep) :
    ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (scId : SeLe4n.SchedContextId),
      st'.getTcb? tid = some tcb → tcb.schedContextBinding ≠ .donated scId x := by
  intro tid tcb scId hT hB
  obtain ⟨t0, h0, e0⟩ := hBind tid tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)
  obtain ⟨-, oT, hO, -, ep, hR⟩ := hDOV tid t0 scId x h0 (e0.trans hB)
  exact hX oT ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hO) ep hR

-- ============================================================================
-- Notification binding reciprocity
-- ============================================================================

/-- A bound-notification word's reciprocity code (`KernelObject.bindingCodes`)
is `0` exactly for the word `0`. -/
theorem boundNotificationBindingCode_eq_zero {n : UInt64}
    (h : SeLe4n.ObjId.optCode (SeLe4n.ObjId.ofLinkCode n) = 0) : n = 0 := by
  by_cases hn : n = 0
  · exact hn
  · simp [SeLe4n.ObjId.ofLinkCode, hn, SeLe4n.ObjId.optCode] at h

/-- Two bound-notification words with one reciprocity code are one word. -/
theorem boundNotificationBindingCode_inj {a b : UInt64}
    (h : SeLe4n.ObjId.optCode (SeLe4n.ObjId.ofLinkCode a) =
      SeLe4n.ObjId.optCode (SeLe4n.ObjId.ofLinkCode b)) : a = b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp_all [SeLe4n.ObjId.ofLinkCode, SeLe4n.ObjId.optCode]

/-- **The two notification-binding codes a slot holds**: a thread's
bound-notification code (`TCB.boundNotificationCode`) and a notification's
bound thread (`Notification.boundTCB`, as `SeLe4n.ThreadId.optCode`), each
`id + 1` or `0`; every
other kind, and an empty slot, holds neither (`KernelObject.bindingCodes`).  The
reciprocity below reads a slot through this view alone, so a write that keeps a
slot's view keeps the invariant. -/
@[inline] def notificationBindingCodes : Option KernelObject → Nat × Nat
  | some o => o.bindingCodes
  | none => (0, 0)

/-- **Notification binding reciprocity**: a thread bound to a notification is
named back by it, and a notification bound to a thread is named back by it —
seL4's `tcbBoundNotification` / `ntfnBoundTCB` pair, which `bindNotification`
writes as one fact on the two ends and `unbindNotification` clears as one.
Stated over the slots' binding views (`notificationBindingCodes`): a nonzero
code names a slot whose opposite code is this slot's id plus one, so the named
slot is the opposite kind. -/
def notificationBindingReciprocal (st : SystemState) : Prop :=
  ∀ k : SeLe4n.ObjId,
    (∀ c : SeLe4n.ObjId, (notificationBindingCodes st.objects[k]?).1 = c.val + 1 →
      (notificationBindingCodes st.objects[c]?).2 = k.val + 1) ∧
    (∀ c : SeLe4n.ObjId, (notificationBindingCodes st.objects[k]?).2 = c.val + 1 →
      (notificationBindingCodes st.objects[c]?).1 = k.val + 1)

/-- **Two states hold the same notification-binding codes at every slot** — the
frame `notificationBindingReciprocal` reads.  Every transition that writes neither
a thread's bound-notification code nor a notification's bound-thread code, and
neither creates nor deletes an object holding one, keeps it; a bind, an unbind
and a final delete are the writers that leave it. -/
def sameNotificationBindings (st st' : SystemState) : Prop :=
  ∀ k : SeLe4n.ObjId,
    notificationBindingCodes st'.objects[k]? = notificationBindingCodes st.objects[k]?

namespace sameNotificationBindings

theorem refl (st : SystemState) : sameNotificationBindings st st := fun _ => rfl

theorem trans {st st' st'' : SystemState}
    (h1 : sameNotificationBindings st st') (h2 : sameNotificationBindings st' st'') :
    sameNotificationBindings st st'' := fun k => (h2 k).trans (h1 k)

theorem of_getElem_eq {st st' : SystemState}
    (h : ∀ k : SeLe4n.ObjId, st'.objects[k]? = st.objects[k]?) :
    sameNotificationBindings st st' := fun k => by rw [h k]

theorem of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects) :
    sameNotificationBindings st st' := fun k => by rw [h]

/-- Stores whose slots map to the same model-level codes (`KernelObject.bindingCodes`). -/
theorem of_map_bindingCodes {st st' : SystemState}
    (h : ∀ k : SeLe4n.ObjId, (st'.objects[k]?).map KernelObject.bindingCodes =
      (st.objects[k]?).map KernelObject.bindingCodes) :
    sameNotificationBindings st st' := by
  intro k
  have hk := h k
  cases h1 : st'.objects[k]? <;> cases h2 : st.objects[k]? <;>
    simp only [h1, h2, Option.map_some, Option.map_none, Option.some.injEq,
      reduceCtorEq] at hk <;>
    simp only [notificationBindingCodes, hk]

/-- A kind-preserving write keeps every slot's codes: it is the frame every IPC
and scheduler chain step is built from. -/
theorem of_kindPreservingWrite {st st' : SystemState} (h : kindPreservingWrite st st') :
    sameNotificationBindings st st' :=
  of_map_bindingCodes h.bindingCodes

/-- One `storeObject` whose object holds the codes the slot held. -/
theorem of_storeObject {st st' : SystemState} {id : SeLe4n.ObjId} {obj : KernelObject}
    (hObjInv : st.objects.invExt)
    (hStore : storeObject id obj st = .ok ((), st'))
    (hC : notificationBindingCodes (some obj) = notificationBindingCodes st.objects[id]?) :
    sameNotificationBindings st st' := by
  intro k
  by_cases hk : k = id
  · subst hk; rw [storeObject_objects_eq st st' k obj hObjInv hStore]; exact hC
  · rw [storeObject_objects_ne st st' id k obj hk hObjInv hStore]

/-- A thread store keeping the thread's bound-notification code. -/
theorem of_storeObject_tcb {st st' : SystemState} {id : SeLe4n.ObjId} {t t' : TCB}
    (hObjInv : st.objects.invExt)
    (hOrig : st.objects[id]? = some (.tcb t))
    (hB : t'.boundNotificationCode = t.boundNotificationCode)
    (hStore : storeObject id (.tcb t') st = .ok ((), st')) :
    sameNotificationBindings st st' :=
  of_storeObject hObjInv hStore (by rw [hOrig]; simp only [notificationBindingCodes, KernelObject.bindingCodes, hB])

/-- A notification store keeping the notification's bound-thread code. -/
theorem of_storeObject_notification {st st' : SystemState} {id : SeLe4n.ObjId}
    {n n' : Notification}
    (hObjInv : st.objects.invExt)
    (hOrig : st.objects[id]? = some (.notification n))
    (hB : n'.boundTCBCode = n.boundTCBCode)
    (hStore : storeObject id (.notification n') st = .ok ((), st')) :
    sameNotificationBindings st st' :=
  of_storeObject hObjInv hStore (by rw [hOrig]; simp only [notificationBindingCodes, KernelObject.bindingCodes, Notification.boundTCB, hB])

/-- A store over a slot that held no binding, of an object that holds none. -/
theorem of_storeObject_unbound {st st' : SystemState} {id : SeLe4n.ObjId}
    {obj : KernelObject}
    (hObjInv : st.objects.invExt)
    (hOld : notificationBindingCodes st.objects[id]? = (0, 0))
    (hNew : notificationBindingCodes (some obj) = (0, 0))
    (hStore : storeObject id obj st = .ok ((), st')) :
    sameNotificationBindings st st' :=
  of_storeObject hObjInv hStore (hNew.trans hOld.symm)

/-- An endpoint store over an endpoint. -/
theorem of_storeObject_endpoint {st st' : SystemState} {id : SeLe4n.ObjId}
    {ep ep' : Endpoint}
    (hObjInv : st.objects.invExt)
    (hOrig : st.objects[id]? = some (.endpoint ep))
    (hStore : storeObject id (.endpoint ep') st = .ok ((), st')) :
    sameNotificationBindings st st' :=
  of_storeObject_unbound hObjInv (by rw [hOrig]; rfl) rfl hStore

/-- A reply store over a reply. -/
theorem of_storeObject_reply {st st' : SystemState} {id : SeLe4n.ObjId}
    {r r' : SeLe4n.Kernel.Reply}
    (hObjInv : st.objects.invExt)
    (hOrig : st.objects[id]? = some (.reply r))
    (hStore : storeObject id (.reply r') st = .ok ((), st')) :
    sameNotificationBindings st st' :=
  of_storeObject_unbound hObjInv (by rw [hOrig]; rfl) rfl hStore

/-- A SchedContext store over a SchedContext. -/
theorem of_storeObject_schedContext {st st' : SystemState} {id : SeLe4n.ObjId}
    {sc sc' : SeLe4n.Kernel.SchedContext}
    (hObjInv : st.objects.invExt)
    (hOrig : st.objects[id]? = some (.schedContext sc))
    (hStore : storeObject id (.schedContext sc') st = .ok ((), st')) :
    sameNotificationBindings st st' :=
  of_storeObject_unbound hObjInv (by rw [hOrig]; rfl) rfl hStore

end sameNotificationBindings

namespace notificationBindingReciprocal

/-- **The frame**: states whose slots hold the same binding views. -/
theorem of_codes {st st' : SystemState}
    (h : sameNotificationBindings st st')
    (hR : notificationBindingReciprocal st) : notificationBindingReciprocal st' := by
  intro k
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [h c]; exact (hR k).1 c (by rw [← h k]; exact hc)
  · rw [h c]; exact (hR k).2 c (by rw [← h k]; exact hc)

/-- An empty store is reciprocal. -/
theorem of_objects_none {st : SystemState} (h : ∀ k : SeLe4n.ObjId, st.objects[k]? = none) :
    notificationBindingReciprocal st := fun k => by
  rw [h k]
  exact ⟨fun c hc => absurd hc (by simp [notificationBindingCodes]),
    fun c hc => absurd hc (by simp [notificationBindingCodes])⟩

/-- Every kind-preserving chain step keeps the reciprocity. -/
theorem of_kindPreservingWrite {st st' : SystemState} (h : kindPreservingWrite st st')
    (hR : notificationBindingReciprocal st) : notificationBindingReciprocal st' :=
  of_codes (.of_kindPreservingWrite h) hR

/-- A thread's bound notification is a notification that names it back. -/
theorem tcb {st : SystemState} (h : notificationBindingReciprocal st)
    {k : SeLe4n.ObjId} {t : TCB} {c : SeLe4n.ObjId}
    (hT : st.objects[k]? = some (.tcb t)) (hc : t.boundNotification = some c) :
    ∃ n : Notification, st.objects[c]? = some (.notification n) ∧
      SeLe4n.ThreadId.optCode n.boundTCB = k.val + 1 := by
  have hB := (h k).1 c (by
    rw [hT]; show SeLe4n.ObjId.optCode t.boundNotification = c.val + 1; rw [hc]; rfl)
  revert hB
  cases hO : st.objects[c]? with
  | none => intro hB; simp [notificationBindingCodes] at hB
  | some o =>
    cases o <;> intro hB <;> simp [notificationBindingCodes, KernelObject.bindingCodes] at hB
    exact ⟨_, rfl, hB⟩

/-- A notification's bound thread is a thread that names it back. -/
theorem notification {st : SystemState} (h : notificationBindingReciprocal st)
    {k : SeLe4n.ObjId} {n : Notification} {c : SeLe4n.ObjId}
    (hN : st.objects[k]? = some (.notification n))
    (hc : SeLe4n.ThreadId.optCode n.boundTCB = c.val + 1) :
    ∃ t : TCB, st.objects[c]? = some (.tcb t) ∧
      t.boundNotificationCode = k.word := by
  have hB := (h k).2 c (by rw [hN]; exact hc)
  revert hB
  cases hO : st.objects[c]? with
  | none => intro hB; simp [notificationBindingCodes] at hB
  | some o =>
    cases o <;> intro hB <;> simp [notificationBindingCodes, KernelObject.bindingCodes] at hB
    refine ⟨_, rfl, ?_⟩
    revert hB
    unfold SeLe4n.ObjId.ofLinkCode
    split <;> simp_all [SeLe4n.ObjId.optCode]
    exact fun e => UInt64.toNat_inj.mp e

/-- **One write that keeps its slot's binding view** keeps every slot's. -/
theorem codes_of_single_write {st st' : SystemState} {x : SeLe4n.ObjId}
    {o : Option KernelObject}
    (hAt : st'.objects[x]? = o)
    (hNe : ∀ k : SeLe4n.ObjId, k ≠ x → st'.objects[k]? = st.objects[k]?)
    (hC : notificationBindingCodes o = notificationBindingCodes st.objects[x]?) :
    ∀ k : SeLe4n.ObjId,
      notificationBindingCodes st'.objects[k]? = notificationBindingCodes st.objects[k]? := by
  intro k
  by_cases hk : k = x
  · subst hk; rw [hAt]; exact hC
  · rw [hNe k hk]

/-- **Two stores that agree on every bound slot**: a slot that holds a binding
code in either holds the same codes in both.  An unbound slot may change freely —
an object stored or erased there, an idle thread or a boot root installed —
since a reciprocal store names no unbound slot. -/
theorem of_boundCodes_agree {st st' : SystemState}
    (hR : notificationBindingReciprocal st)
    (hBack : ∀ k : SeLe4n.ObjId, notificationBindingCodes st'.objects[k]? ≠ (0, 0) →
      notificationBindingCodes st'.objects[k]? = notificationBindingCodes st.objects[k]?)
    (hFwd : ∀ k : SeLe4n.ObjId, notificationBindingCodes st.objects[k]? ≠ (0, 0) →
      notificationBindingCodes st'.objects[k]? = notificationBindingCodes st.objects[k]?) :
    notificationBindingReciprocal st' := by
  intro k
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hk := hBack k (fun h => by rw [h] at hc; exact absurd hc (by simp))
    have hB := (hR k).1 c (hk ▸ hc)
    rw [hFwd _ (fun h => by rw [h] at hB; exact absurd hB (by simp))]; exact hB
  · have hk := hBack k (fun h => by rw [h] at hc; exact absurd hc (by simp))
    have hB := (hR k).2 c (hk ▸ hc)
    rw [hFwd _ (fun h => by rw [h] at hB; exact absurd hB (by simp))]; exact hB

/-- **A bind keeps the reciprocity**: a thread slot `t` and a notification slot
`n`, both unbound, are written to name each other, and every other slot keeps
its codes.  No other slot named either of them, since each was unbound and the
pre-state is reciprocal. -/
theorem of_bindCodes {st st' : SystemState} {t n : SeLe4n.ObjId}
    (hR : notificationBindingReciprocal st) (hTN : t ≠ n)
    (hT : notificationBindingCodes st.objects[t]? = (0, 0))
    (hN : notificationBindingCodes st.objects[n]? = (0, 0))
    (hT' : notificationBindingCodes st'.objects[t]? = (n.val + 1, 0))
    (hN' : notificationBindingCodes st'.objects[n]? = (0, t.val + 1))
    (hO : ∀ k : SeLe4n.ObjId, k ≠ t → k ≠ n →
      notificationBindingCodes st'.objects[k]? = notificationBindingCodes st.objects[k]?) :
    notificationBindingReciprocal st' := by
  intro k
  by_cases hkt : k = t
  · subst hkt
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [hT'] at hc
      have hcn : c = n := SeLe4n.ObjId.ext (by simp at hc; omega)
      rw [hcn, hN']
    · rw [hT'] at hc; exact absurd hc (by simp)
  by_cases hkn : k = n
  · subst hkn
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [hN'] at hc; exact absurd hc (by simp)
    · rw [hN'] at hc
      have hct : c = t := SeLe4n.ObjId.ext (by simp at hc; omega)
      rw [hct, hT']
  · rw [hO k hkt hkn]
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have hB := (hR k).1 c hc
      by_cases hct : c = t
      · rw [hct, hT] at hB; exact absurd hB (by simp)
      by_cases hcn : c = n
      · rw [hcn, hN] at hB; exact absurd hB (by simp)
      rw [hO _ hct hcn]; exact hB
    · have hB := (hR k).2 c hc
      by_cases hct : c = t
      · rw [hct, hT] at hB; exact absurd hB (by simp)
      by_cases hcn : c = n
      · rw [hcn, hN] at hB; exact absurd hB (by simp)
      rw [hO _ hct hcn]; exact hB

/-- **An unbind keeps the reciprocity**: a thread slot `t` and the notification
slot `n` it is bound to are both cleared, and every other slot keeps its codes.
No other slot named either of them: the pre-state's reciprocal pair is the only
one through `t` and `n`. -/
theorem of_unbindCodes {st st' : SystemState} {t n : SeLe4n.ObjId}
    (hR : notificationBindingReciprocal st)
    (hT : notificationBindingCodes st.objects[t]? = (n.val + 1, 0))
    (hN : notificationBindingCodes st.objects[n]? = (0, t.val + 1))
    (hT' : notificationBindingCodes st'.objects[t]? = (0, 0))
    (hN' : notificationBindingCodes st'.objects[n]? = (0, 0))
    (hO : ∀ k : SeLe4n.ObjId, k ≠ t → k ≠ n →
      notificationBindingCodes st'.objects[k]? = notificationBindingCodes st.objects[k]?) :
    notificationBindingReciprocal st' := by
  intro k
  by_cases hkt : k = t
  · subst hkt; rw [hT']; exact ⟨fun c hc => absurd hc (by simp), fun c hc => absurd hc (by simp)⟩
  by_cases hkn : k = n
  · subst hkn; rw [hN']; exact ⟨fun c hc => absurd hc (by simp), fun c hc => absurd hc (by simp)⟩
  rw [hO k hkt hkn]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hB := (hR k).1 c hc
    by_cases hct : c = t
    · rw [hct, hT] at hB; exact absurd hB (by simp)
    by_cases hcn : c = n
    · rw [hcn, hN] at hB
      exact absurd (SeLe4n.ObjId.ext (by simp at hB; omega)) hkt
    rw [hO _ hct hcn]; exact hB
  · have hB := (hR k).2 c hc
    by_cases hct : c = t
    · rw [hct, hT] at hB
      exact absurd (SeLe4n.ObjId.ext (by simp at hB; omega)) hkn
    by_cases hcn : c = n
    · rw [hcn, hN] at hB; exact absurd hB (by simp)
    rw [hO _ hct hcn]; exact hB

end notificationBindingReciprocal

-- ============================================================================
-- Full IPC invariant bundle
-- ============================================================================

/-- The structural IPC invariant: thirteen conjuncts.

Three of them are donation invariants:
- `donationChainAcyclic`: no circular donation chains
- `donationOwnerValid`: donated bindings reference valid objects
- `donationBudgetTransfer`: at most one thread per SchedContext

WS-RC R4.C.7 (close-out C2) retired `uniqueWaiters` when waiter uniqueness
became structural (since WS-ZA ZA4.4, through the intrusive TCB queue).
`v0.36.136` retired `passiveServerIdle`, which stated that no unbound thread
off the boot core's queue is blocked sending or calling: seL4 MCS lets such a
thread wait unbound (`schedContext_unbindTCB` leaves it blocked), and the
final delete of its context now does the same.  `v0.36.203` retired
`blockedOnReplyHasTarget`, which stated that every reply-blocked thread records
the server it waits on: seL4 MCS's thread finalisation leaves a deleted
server's callers `BlockedOnReply` with no server, answerable through their
reply capability, so a reply-blocked thread may record none. -/
def ipcInvariantCore (st : SystemState) : Prop :=
  ipcInvariant st ∧ allPendingMessagesBounded st ∧
  badgeWellFormed st ∧ blockedThreadsPendingMessageConsistent st ∧
  blockedThreadTimeoutConsistent st ∧
  donationChainAcyclic st ∧ donationOwnerValid st ∧
  donationBudgetTransfer st

/-- WS-SM SM6.D (PR #822 review): the full IPC invariant — **twelve conjuncts**:
the eight structural conjuncts (`ipcInvariantCore`) **plus** the bidirectional
`replyCallerLinkage` tying every `TCB.replyObject` to a reciprocating
`Reply.caller`, **plus** the `pendingReceiveReplyWellFormed` server-first stash
conjunct (PR #822 review 6J9Kjg/6J9Kp6) tying every
`TCB.pendingReceiveReply` to a still-`.blockedOnReceive` server holding a free
existing Reply, **plus** `donationOwnerUnique`, **plus** notification binding
reciprocity (`notificationBindingReciprocal`), which lets a final delete read a
thread's or a notification's own binding code instead of scanning the object
table for the other end.  The endpoint queue conjuncts the dual queue needed
are gone (WS-WQ WQ2.1): the wait rings (`waitRingsConsistent`, carried beside
this bundle) say what they said.
The core is split out so the reply-store building blocks (`storeObject_reply` /
`storeObject_tcb_replyObject`) — whose *intermediate* state legitimately breaks the
reciprocal link — can be sequenced through the core before `linkCallerReply` /
`consumeCallerReply` re-establish the linkage on the final state. -/
def ipcInvariantFull (st : SystemState) : Prop :=
  ipcInvariant st ∧ allPendingMessagesBounded st ∧
  badgeWellFormed st ∧ blockedThreadsPendingMessageConsistent st ∧
  blockedThreadTimeoutConsistent st ∧
  donationChainAcyclic st ∧ donationOwnerValid st ∧
  donationBudgetTransfer st ∧
  replyCallerLinkage st ∧
  pendingReceiveReplyWellFormed st ∧ donationOwnerUnique st ∧
  notificationBindingReciprocal st

-- ============================================================================
-- WS-OD OD1.3 — the object store, compared **pointwise**
-- ============================================================================

/-- WS-OD OD1.3: two states hold the same object at every key.

This is the pointwise reading of "the object store is unchanged", and it is
weaker than `st'.objects = st.objects`: the store's capacity records how far
it has grown, which no lookup reads, so two runs that write the same objects to
the same keys agree here whatever their growth.  It is the relation between this
tree's endpoint-queue writes, which can write the endpoint a different number
of times in a different order.

Nothing in `ipcInvariantFull` can tell the two apart: every one of its
conjuncts reads the store through `getElem?` and nothing else, so no frame of
the bundle names the scheduler.

The family below is the pointwise counterpart of the `_of_objects_eq` frames;
a `_of_storeAgrees` wrapper exists for every conjunct. -/
def objectStoreAgrees (st st' : SystemState) : Prop :=
  ∀ k : SeLe4n.ObjId, st'.objects[k]? = st.objects[k]?

theorem objectStoreAgrees.refl (st : SystemState) : objectStoreAgrees st st :=
  fun _ => rfl

/-- The `Inactive` store of a call answered by nothing (`TCB.inactiveAfterCall`)
keeps every badge well formed: notifications are untouched and a thread's slot
capabilities are neither its scheduler state nor its saved registers. -/
theorem badgeWellFormed_of_updateTcb_inactiveAfterCall {s : SystemState} (tid : SeLe4n.ThreadId)
    (rewind : Bool) (hInv : s.objects.invExt) (h : badgeWellFormed s) :
    badgeWellFormed (s.updateTcb tid (TCB.inactiveAfterCall rewind)) := by
  have hBack : ∀ (oid : SeLe4n.ObjId) (o' : KernelObject),
      (s.updateTcb tid (TCB.inactiveAfterCall rewind)).objects[oid]? = some o' →
      ∃ o, s.objects[oid]? = some o ∧ o'.slotCap = o.slotCap ∧
        (∀ n, o' = .notification n → o = .notification n) := by
    intro oid o' hO
    by_cases hk : tid.toObjId = oid
    · subst hk
      cases hT : s.getTcb? tid with
      | none => rw [SystemState.updateTcb_eq_self_of_none hT] at hO; exact ⟨o', hO, rfl, fun _ e => e⟩
      | some t =>
        have hRaw := (SystemState.getTcb?_eq_some_iff s tid t).mp hT
        rw [updateTcb_objects_self_of_tcb _ hInv hRaw] at hO
        cases Option.some.inj hO
        exact ⟨.tcb t, hRaw, rfl, fun _ e => KernelObject.noConfusion e⟩
    · rw [SystemState.updateTcb_objects_ne s tid _ oid hk hInv] at hO
      exact ⟨o', hO, rfl, fun _ e => e⟩
  refine ⟨fun oid n b hO hb => ?_, capabilityBadgesWellFormed_of_slotCap_back h.2 fun oid o' hO =>
    let ⟨o, ho, hs, _⟩ := hBack oid o' hO; ⟨o, ho, hs⟩⟩
  obtain ⟨o, ho, _, hn⟩ := hBack oid _ hO
  exact h.1 oid n b (hn n rfl ▸ ho) hb

theorem objectStoreAgrees.trans {st st' st'' : SystemState}
    (h : objectStoreAgrees st st') (h' : objectStoreAgrees st' st'') :
    objectStoreAgrees st st'' :=
  fun k => (h' k).trans (h k)

/-- WS-OD OD1.3: literal store equality is the special case. -/
theorem objectStoreAgrees_of_objects_eq {st st' : SystemState}
    (hObjs : st'.objects = st.objects) : objectStoreAgrees st st' :=
  fun k => by rw [hObjs]

theorem ipcInvariant_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : ipcInvariant st) : ipcInvariant st' := by
  intro oid ntfn hL
  rw [hA] at hL
  exact h oid ntfn hL

theorem allPendingMessagesBounded_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : allPendingMessagesBounded st) :
    allPendingMessagesBounded st' := by
  intro tid tcb msg hTcb hMsg
  rw [hA] at hTcb
  exact h tid tcb msg hTcb hMsg

theorem badgeWellFormed_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : badgeWellFormed st) :
    badgeWellFormed st' :=
  ⟨fun oid ntfn badge hLk hP => h.1 oid ntfn badge (by rw [hA] at hLk; exact hLk) hP,
   fun oid cn slot cap badge hLk hS hB =>
     h.2 oid cn slot cap badge (by rw [hA] at hLk; exact hLk) hS hB⟩

theorem blockedThreadsPendingMessageConsistent_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st')
    (h : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent st' := by
  intro tid tcb hTcb
  rw [hA] at hTcb
  exact h tid tcb hTcb

theorem blockedThreadTimeoutConsistent_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : blockedThreadTimeoutConsistent st) :
    blockedThreadTimeoutConsistent st' := by
  intro tid tcb scId hTcb hBudget
  rw [hA] at hTcb
  obtain ⟨⟨sc, hSc⟩, hBlocked⟩ := h tid tcb scId hTcb hBudget
  exact ⟨⟨sc, by rw [hA]; exact hSc⟩, hBlocked⟩

theorem donationChainAcyclic_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : donationChainAcyclic st) :
    donationChainAcyclic st' := by
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 hB2
  rw [hA] at h1 h2
  exact h tid1 tid2 tcb1 tcb2 scId1 scId2 h1 h2 hB1 hB2

theorem donationOwnerValid_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : donationOwnerValid st) :
    donationOwnerValid st' := by
  intro tid tcb scId owner hTcb hBind
  rw [hA] at hTcb
  obtain ⟨⟨sc, hSc, hBound⟩, ownerTcb, hOwner, hUnbound, hBlk⟩ :=
    h tid tcb scId owner hTcb hBind
  exact ⟨⟨sc, by rw [hA]; exact hSc, hBound⟩,
    ownerTcb, by rw [hA]; exact hOwner, hUnbound, hBlk⟩

theorem donationBudgetTransfer_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : donationBudgetTransfer st) :
    donationBudgetTransfer st' := by
  intro tid1 tid2 tcb1 tcb2 scId h1 h2 hNe hS1 hS2
  rw [hA] at h1 h2
  exact h tid1 tid2 tcb1 tcb2 scId h1 h2 hNe hS1 hS2

theorem replyCallerLinkage_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : replyCallerLinkage st) :
    replyCallerLinkage st' := by
  obtain ⟨⟨hFwd, hBwd⟩, hHas⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro tid tcb rid hTcb hRep
    rw [hA] at hTcb
    obtain ⟨r, hR, hCaller⟩ := hFwd tid tcb rid hTcb hRep
    exact ⟨r, by rw [hA]; exact hR, hCaller⟩
  · intro rid r tid hR hCaller
    rw [hA] at hR
    obtain ⟨tcb, hTcb, hRep, ep, hBlk⟩ := hBwd rid r tid hR hCaller
    exact ⟨tcb, by rw [hA]; exact hTcb, hRep, ep, hBlk⟩
  · intro tid tcb ep hTcb hBlk
    rw [hA] at hTcb
    exact hHas tid tcb ep hTcb hBlk

theorem pendingReceiveReplyWellFormed_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : pendingReceiveReplyWellFormed st) :
    pendingReceiveReplyWellFormed st' := by
  obtain ⟨hWf, hInj, hRec⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro tid tcb rid hTcb hStash
    unfold SystemState.getTcb? at hTcb
    rw [hA] at hTcb
    obtain ⟨hRecv, r, hR, hCaller⟩ := hWf tid tcb rid hTcb hStash
    refine ⟨hRecv, r, ?_, hCaller⟩
    unfold SystemState.getReply? at hR ⊢
    rw [hA]; exact hR
  · intro tid1 tid2 tcb1 tcb2 rid hT1 hT2 hS1 hS2
    unfold SystemState.getTcb? at hT1 hT2
    rw [hA] at hT1 hT2
    exact hInj tid1 tid2 tcb1 tcb2 rid hT1 hT2 hS1 hS2
  · intro tid tcb rid hTcb hStash
    unfold SystemState.getTcb? at hTcb
    rw [hA] at hTcb
    obtain ⟨r, hR, hS⟩ := hRec tid tcb rid hTcb hStash
    refine ⟨r, ?_, hS⟩
    unfold SystemState.getReply? at hR ⊢
    rw [hA]; exact hR

theorem donationOwnerUnique_of_storeAgrees {st st' : SystemState}
    (hA : objectStoreAgrees st st') (h : donationOwnerUnique st) :
    donationOwnerUnique st' := by
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 h2 hB1 hB2
  rw [hA] at h1 h2
  exact h tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 h2 hB1 hB2

/-- WS-RR RR3.12: `ipcInvariantFull` with `donationOwnerValid` relaxed at one
thread — the honest post-state of a **bare** reply delivery.

The reply wakes the answered caller before the donated SchedContext is handed
back (see `donationOwnerValidExcept` for why that ordering is deliberate), so on
the donating path no state between the two steps satisfies `ipcInvariantFull`.
This is what such a state does satisfy: nineteen conjuncts unchanged, and
`donationOwnerValid` relaxed exactly at the woken caller.

`donationChainAcyclic` is kept at full strength — it follows from the relaxed form
too (`donationOwnerValidExcept_implies_donationChainAcyclic`), because the
relaxation drops only the owner's `.blockedOnReply` clause and acyclicity reads its
`.unbound` one.

Use `ipcInvariantFull_of_exceptDonationOwner` to recover the full bundle once the
donation return has run, or once it is known that nothing was donated by the woken
thread. -/
def ipcInvariantFullExceptDonationOwner (st : SystemState) (woken : SeLe4n.ThreadId) :
    Prop :=
  ipcInvariant st ∧ allPendingMessagesBounded st ∧
  badgeWellFormed st ∧ blockedThreadsPendingMessageConsistent st ∧
  blockedThreadTimeoutConsistent st ∧
  donationChainAcyclic st ∧ donationOwnerValidExcept st woken ∧
  donationBudgetTransfer st ∧
  replyCallerLinkage st ∧
  pendingReceiveReplyWellFormed st ∧ donationOwnerUnique st ∧
  notificationBindingReciprocal st

/-- WS-RR RR3.12: the full bundle relaxes at every thread. -/
theorem ipcInvariantFullExceptDonationOwner_of_full {st : SystemState}
    (woken : SeLe4n.ThreadId) (h : ipcInvariantFull st) :
    ipcInvariantFullExceptDonationOwner st woken :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   donationOwnerValidExcept_of_donationOwnerValid woken h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- WS-RR RR3.12: the relaxed bundle plus the full `donationOwnerValid` is the full
bundle.  The donation return supplies the second argument
(`returnDonatedSchedContext_establishes_donationOwnerValid_of_except`); so does
`donationOwnerValid_of_except_of_no_donation_owned_by` on a reply that carried no
donation. -/
theorem ipcInvariantFull_of_exceptDonationOwner {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken)
    (hDOV : donationOwnerValid st) :
    ipcInvariantFull st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hDOV, h.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### WS-RR RR8.7 — the bundle relaxed at a woken caller's reply linkage

`replyCallerLinkageReciprocal`'s second direction says that a Reply whose `caller`
names a thread has that thread `.blockedOnReply`.  Every path that answers a
caller therefore passes through a state where it is **false at exactly one
thread**: the caller has been woken and its reply link has not yet been torn down.
The cancellation's reply arm is such a path (`restoreToReadyCancelled` before
`consumeReplyLink`), and so is the live reply leg.

Before this the tree stated the teardown's bundle result the other way round —
the *full* bundle of the pre-state together with the caller already woken — and
those two are **contradictory**, so `consumeCallerReply_preserves_ipcInvariantFull`
and `removeCallerReplyFrame_preserves_ipcInvariantFull` had premises no state
could satisfy and asserted nothing.  Both are deleted; this predicate is what
their content becomes, and `consumeReplyLink_closes_exceptReplyLinkage` is the
statement that survives.

The relaxation is the **narrowest** one that admits the state: at the woken thread
the reciprocal pair is still required to exist, and only the blocking clause is
dropped.  Clause 1 and `blockedOnReplyHasReplyObject` are untouched, because
waking a caller costs neither. -/
def replyCallerLinkageReciprocalExcept (st : SystemState) (woken : SeLe4n.ThreadId) :
    Prop :=
  (∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (rid : SeLe4n.ReplyId),
      st.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.replyObject = some rid →
      ∃ r, st.objects[rid.toObjId]? = some (.reply r) ∧ r.caller = some tid) ∧
  (∀ (rid : SeLe4n.ReplyId) (r : Reply) (tid : SeLe4n.ThreadId),
      st.objects[rid.toObjId]? = some (.reply r) →
      r.caller = some tid →
      ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.replyObject = some rid ∧
        (tid = woken ∨ ∃ (ep : SeLe4n.ObjId),
          tcb.ipcState = .blockedOnReply ep))

/-- WS-RR RR8.16: the relaxed linkage, split exactly as the full one is.

`replyCallerLinkage` is `replyCallerLinkageReciprocal ∧ blockedOnReplyHasReplyObject`,
and this is the same split one strength down — which is what lets the *pair* be
transported across a `replyLinkageFrame` (`replyCallerLinkageReciprocalExcept_of_frame`)
the way its full sibling already is, with the third clause supplied by whoever
knows the step writes no TCB.  Stated flat, the relaxed triple had no unit at
which that transport could be written, so the splice's relaxed carriage had to
re-run the full store's whole case analysis instead of composing the frame. -/
def replyCallerLinkageExcept (st : SystemState) (woken : SeLe4n.ThreadId) : Prop :=
  replyCallerLinkageReciprocalExcept st woken ∧ blockedOnReplyHasReplyObject st

/-- WS-RR RR8.7: **a relaxed reciprocal pair with nothing referencing the woken
thread is the full pair.**  This is what the reply-link teardown supplies: it
clears the one Reply that named the caller, and under the relaxed clause it is the
only one that could (a second would force the caller's single `replyObject` to
name two Reply objects). -/
theorem replyCallerLinkageReciprocal_of_except_of_unreferenced {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : replyCallerLinkageReciprocalExcept st woken)
    (hFree : ∀ (rid : SeLe4n.ReplyId) (r : Reply),
      st.objects[rid.toObjId]? = some (.reply r) → r.caller ≠ some woken) :
    replyCallerLinkageReciprocal st := by
  refine ⟨h.1, ?_⟩
  intro rid r tid hR hC
  obtain ⟨tcb, hT, hRO, hCase⟩ := h.2 rid r tid hR hC
  rcases hCase with hEq | hBlk
  · exact absurd hC (by rw [hEq] at hC ⊢; exact hFree rid r hR)
  · exact ⟨tcb, hT, hRO, hBlk⟩

/-- WS-RR RR8.7: and the bundle-level lift. -/
theorem replyCallerLinkage_of_except_of_unreferenced {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : replyCallerLinkageExcept st woken)
    (hFree : ∀ (rid : SeLe4n.ReplyId) (r : Reply),
      st.objects[rid.toObjId]? = some (.reply r) → r.caller ≠ some woken) :
    replyCallerLinkage st :=
  ⟨replyCallerLinkageReciprocal_of_except_of_unreferenced h.1 hFree, h.2⟩

/-- **WS-RR RR8.16: the relaxed reciprocal pair transports across the very frame
its full sibling does.**

`replyCallerLinkageReciprocal_of_frame` is the same theorem one strength up, and
the proofs differ in exactly one place: where that one reads the pre-state's
`.blockedOnReply` witness and pushes it forward, this one case-splits the
relaxation — `tid = woken` survives untouched (the frame moves no thread's
identity), and the blocked branch pushes forward exactly as before.  Nothing else
about a frame is needed, which is the measurement that the relaxation is about the
*blocking* clause alone and not about the pair's existence.

The third clause (`blockedOnReplyHasReplyObject`) is deliberately not concluded
here, for the reason its full sibling does not conclude it either: a
`replyLinkageFrame` says nothing about an **unlinked** thread's `ipcState`, so a
step that blocks a reply-less thread satisfies the frame and breaks that clause.
Whoever knows their step writes no TCB supplies it. -/
theorem replyCallerLinkageReciprocalExcept_of_frame {st st' : SystemState}
    {woken : SeLe4n.ThreadId}
    (hFrame : replyLinkageFrame st st')
    (hInv : replyCallerLinkageReciprocalExcept st woken) :
    replyCallerLinkageReciprocalExcept st' woken := by
  refine ⟨fun tid tcb' rid hTcb' hRO' => ?_, fun rid r tid hReply' hCaller => ?_⟩
  · obtain ⟨tcb, hTcb, hEq⟩ := hFrame.pullback tid tcb' hTcb'
    obtain ⟨r, hReply, hCaller⟩ := hInv.1 tid tcb rid hTcb (hEq ▸ hRO')
    exact (hFrame.replyCallerAgree rid (some tid)).mpr ⟨r, hReply, hCaller⟩
  · obtain ⟨r0, hReply0, hCaller0⟩ :=
      (hFrame.replyCallerAgree rid (some tid)).mp ⟨r, hReply', hCaller⟩
    obtain ⟨tcb, hTcb, hRO, hCase⟩ := hInv.2 rid r0 tid hReply0 hCaller0
    obtain ⟨tcb', hTcb', hEq, hBlk'⟩ := hFrame.pushLinked tid tcb rid hTcb hRO
    refine ⟨tcb', hTcb', hEq.trans hRO, ?_⟩
    rcases hCase with hW | ⟨ep, hb⟩
    · exact Or.inl hW
    · exact Or.inr (hBlk' ep hb)

/-- **WS-RR RR8.7: `ipcInvariantFull` with the reply linkage relaxed at one woken
caller** — the honest statement about the state a reply path reaches between
waking its caller and tearing that caller's reply link down.

It stands to the reply-link teardown as `ipcInvariantFullExceptDonationOwner`
stands to the bare reply and `ipcInvariantFullExceptMembership` to the bare
splice.  Use `ipcInvariantFull_of_exceptReplyLinkage` to recover the full bundle
once the link is gone. -/
def ipcInvariantFullExceptReplyLinkage (st : SystemState) (woken : SeLe4n.ThreadId) :
    Prop :=
  ipcInvariant st ∧ allPendingMessagesBounded st ∧
  badgeWellFormed st ∧ blockedThreadsPendingMessageConsistent st ∧
  blockedThreadTimeoutConsistent st ∧
  donationChainAcyclic st ∧ donationOwnerValid st ∧
  donationBudgetTransfer st ∧
  replyCallerLinkageExcept st woken ∧
  pendingReceiveReplyWellFormed st ∧ donationOwnerUnique st ∧
  notificationBindingReciprocal st

/-- **WS-RR RR8.7: the superseded hypothesis set was contradictory, and this is
the pin that it must not come back.**

The reply-link teardown's bundle theorems used to ask for the *full* bundle of the
state they run on **and** that the answered caller was no longer `.blockedOnReply`.
Those two cannot both hold: reciprocity's second direction says a Reply whose
`caller` names a thread has that thread `.blockedOnReply`.  So the premises were
unsatisfiable and the theorems asserted nothing, while their names and docstrings
read as coverage of the teardown.

Nothing in the tree can catch that shape by counting: the de-threading gate asks
whether a conjunct is bound on a *post*-state and says nothing about whether the
pre-state hypotheses are jointly satisfiable.  A theorem is the only check that
fires, so this is one — and it is decisive rather than illustrative, because it
would fail to elaborate the moment anyone weakened reciprocity in a way that made
the old pairing consistent again. -/
theorem replyCallerLinkage_refutes_woken_linked_caller {st : SystemState}
    {caller : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {r0 : Reply}
    (hRCL : replyCallerLinkage st)
    (hGetR0 : st.objects[rid.toObjId]? = some (.reply r0))
    (hLinked : r0.caller = some caller)
    (hCallerWoken : ∀ (tcb : TCB), st.objects[caller.toObjId]? = some (.tcb tcb) →
        ∀ ep, tcb.ipcState ≠ .blockedOnReply ep) :
    False := by
  obtain ⟨tcb, hTcb, _, ep, hBlk⟩ := hRCL.1.2 rid r0 caller hGetR0 hLinked
  exact hCallerWoken tcb hTcb ep hBlk

/-- WS-RR RR8.7: the relaxed bundle plus the full reply linkage is the full
bundle. -/
theorem ipcInvariantFull_of_exceptReplyLinkage {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptReplyLinkage st woken)
    (hRCL : replyCallerLinkage st) :
    ipcInvariantFull st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, hRCL, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- WS-RR RR8.7: the relaxed bundle's thirteen structural conjuncts are
`ipcInvariantCore` verbatim — the relaxation is the fourteenth. -/
theorem ipcInvariantFullExceptReplyLinkage.toCore {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptReplyLinkage st woken) :
    ipcInvariantCore st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- WS-RR RR8.7: the relaxed fourteenth conjunct. -/
theorem ipcInvariantFullExceptReplyLinkage.replyCallerLinkageExcept {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptReplyLinkage st woken) :
    _root_.SeLe4n.Kernel.replyCallerLinkageExcept st woken :=
  h.2.2.2.2.2.2.2.2.1

/-- WS-RR RR8.7: the relaxed bundle's remaining named projections. -/
theorem ipcInvariantFullExceptReplyLinkage.pendingReceiveReplyWellFormed {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptReplyLinkage st woken) :
    _root_.SeLe4n.Kernel.pendingReceiveReplyWellFormed st :=
  h.2.2.2.2.2.2.2.2.2.1

theorem ipcInvariantFullExceptReplyLinkage.donationOwnerUnique {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptReplyLinkage st woken) :
    _root_.SeLe4n.Kernel.donationOwnerUnique st :=
  h.2.2.2.2.2.2.2.2.2.2.1

theorem ipcInvariantFullExceptReplyLinkage.notificationBindingReciprocal {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptReplyLinkage st woken) :
    _root_.SeLe4n.Kernel.notificationBindingReciprocal st :=
  h.2.2.2.2.2.2.2.2.2.2.2

/-- WS-RR RR3.12: the relaxed bundle's own `donationOwnerValidExcept` projection. -/
theorem ipcInvariantFullExceptDonationOwner.donationOwnerValidExcept
    {st : SystemState} {woken : SeLe4n.ThreadId}
    (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.donationOwnerValidExcept st woken :=
  h.2.2.2.2.2.2.1

/-- WS-RR RR3.12: the relaxed bundle's `donationOwnerUnique` projection — the
companion the donation return needs alongside the relaxed validity. -/
theorem ipcInvariantFullExceptDonationOwner.donationOwnerUnique
    {st : SystemState} {woken : SeLe4n.ThreadId}
    (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.donationOwnerUnique st :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- WS-RR RR3.12: the relaxed bundle's remaining named projections — the same
surface `ipcInvariantFull` exposes, minus the one conjunct that is relaxed. -/
theorem ipcInvariantFullExceptDonationOwner.ipcInvariant {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.ipcInvariant st := h.1

theorem ipcInvariantFullExceptDonationOwner.allPendingMessagesBounded {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.allPendingMessagesBounded st := h.2.1

theorem ipcInvariantFullExceptDonationOwner.badgeWellFormed {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.badgeWellFormed st := h.2.2.1

theorem ipcInvariantFullExceptDonationOwner.blockedThreadsPendingMessageConsistent {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.blockedThreadsPendingMessageConsistent st := h.2.2.2.1

theorem ipcInvariantFullExceptDonationOwner.blockedThreadTimeoutConsistent {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.blockedThreadTimeoutConsistent st := h.2.2.2.2.1

theorem ipcInvariantFullExceptDonationOwner.donationChainAcyclic {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.donationChainAcyclic st := h.2.2.2.2.2.1
theorem ipcInvariantFullExceptDonationOwner.donationBudgetTransfer {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.donationBudgetTransfer st := h.2.2.2.2.2.2.2.1
theorem ipcInvariantFullExceptDonationOwner.replyCallerLinkage {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.replyCallerLinkage st := h.2.2.2.2.2.2.2.2.1
theorem ipcInvariantFullExceptDonationOwner.pendingReceiveReplyWellFormed {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.pendingReceiveReplyWellFormed st := h.2.2.2.2.2.2.2.2.2.1
theorem ipcInvariantFullExceptDonationOwner.notificationBindingReciprocal {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    _root_.SeLe4n.Kernel.notificationBindingReciprocal st := h.2.2.2.2.2.2.2.2.2.2.2

/-- WS-SM SM6.D (PR #822 review): the structural core is exactly the first 13
conjuncts of `ipcInvariantFull`. -/
theorem ipcInvariantFull.toCore {st : SystemState} (h : ipcInvariantFull st) :
    ipcInvariantCore st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- WS-SM SM6.D (PR #822 review): assemble `ipcInvariantFull` from its structural
core plus the reply linkage and the server-first stash well-formedness — the seam
the reply mutators use (core preserved by the object stores, `replyCallerLinkage`
re-established by `linkCallerReply` / `consumeCallerReply`, and
`pendingReceiveReplyWellFormed` framed/established on the final state). -/
theorem ipcInvariantFull_of_core_replyCallerLinkage {st : SystemState}
    (hCore : ipcInvariantCore st) (hLink : replyCallerLinkage st)
    (hPRR : pendingReceiveReplyWellFormed st) (hUnique : donationOwnerUnique st)
    (hNBR : notificationBindingReciprocal st) :
    ipcInvariantFull st :=
  ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2.1, hCore.2.2.2.2.2.1,
   hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2, hLink, hPRR, hUnique, hNBR⟩

/-- **WS-RR RR8.16: the relaxed bundle's assembler**, the sibling of
`ipcInvariantFull_of_core_replyCallerLinkage` one strength down.

The two differ in their second argument and nowhere else, which is the statement
that the relaxation is confined to the reciprocal pair: a step that carries the
other nineteen conjuncts carries them for both bundles, so the reply-stack
writers prove those once and assemble twice. -/
theorem ipcInvariantFullExceptReplyLinkage_of_core_replyCallerLinkageExcept
    {st : SystemState} {woken : SeLe4n.ThreadId}
    (hCore : ipcInvariantCore st) (hLink : replyCallerLinkageExcept st woken)
    (hPRR : pendingReceiveReplyWellFormed st) (hUnique : donationOwnerUnique st)
    (hNBR : notificationBindingReciprocal st) :
    ipcInvariantFullExceptReplyLinkage st woken :=
  ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2.1, hCore.2.2.2.2.2.1,
   hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2, hLink, hPRR, hUnique, hNBR⟩

-- ============================================================================
-- AN3-B (IPC-M01 / Theme 4.2): Named-projection refactor for ipcInvariantFull.
--
-- The legacy tuple form above is preserved as the primary definition so
-- every existing consumer that destructures `ipcInvariantFull` via tuple
-- projections continues to typecheck.  The block below layers a named
-- `structure IpcInvariantFull` over the same conjuncts (twenty since
-- v0.36.203: 13 structural — `uniqueWaiters`, `passiveServerIdle` and
-- `blockedOnReplyHasTarget` retired — plus
-- the reply-linkage/stash/hardening quintet added through the SM6.D
-- reply-object audits, plus notification binding reciprocity and the endpoint-queue link
-- discipline), a
-- bidirectional `ipcInvariantFull_iff_IpcInvariantFull` bridge, and
-- per-field projection theorems (installed as `@[simp]`) so callers
-- can write `hInv.donationOwnerValid` (or any other conjunct name) in
-- place of the fragile `hInv.2.2.2.2.2.2.2.2.2.2.2.1` chain.
--
-- The projection theorems live in the `SeLe4n.Kernel.ipcInvariantFull`
-- namespace so that Lean 4 dot notation (`h.foo` elaborates to
-- `SeLe4n.Kernel.ipcInvariantFull.foo h` when `h : ipcInvariantFull st`)
-- dispatches through the named accessor without any caller-visible type
-- change. AN3-B.3 (swap primary type to `IpcInvariantFull`) and AN3-B.6
-- (delete the tuple form) are separate follow-up commits; landing the
-- named-projection layer first keeps the cascade shallow.
-- ============================================================================

/-- AN3-B.1: Named-field counterpart of `ipcInvariantFull`.

All 20 fields mirror the conjuncts of the tuple form, one-for-one in
declaration order (`uniqueWaiters` was retired in the WS-RC R4.C.7
close-out, and `passiveServerIdle` at `v0.36.136`). The bidirectional bridge
`ipcInvariantFull_iff_IpcInvariantFull` establishes that the two Prop-level
forms are interchangeable; new theorems should prefer this structure because
adding or removing a conjunct (a frequent audit-remediation operation) only
requires editing the field list here rather than every `.2.2...2.1`
projection site across the codebase. -/
structure IpcInvariantFull (st : SystemState) : Prop where
  ipcInvariant : ipcInvariant st
  allPendingMessagesBounded : allPendingMessagesBounded st
  badgeWellFormed : badgeWellFormed st
  blockedThreadsPendingMessageConsistent : blockedThreadsPendingMessageConsistent st
  blockedThreadTimeoutConsistent : blockedThreadTimeoutConsistent st
  donationChainAcyclic : donationChainAcyclic st
  donationOwnerValid : donationOwnerValid st
  donationBudgetTransfer : donationBudgetTransfer st
  replyCallerLinkage : replyCallerLinkage st
  pendingReceiveReplyWellFormed : pendingReceiveReplyWellFormed st
  donationOwnerUnique : donationOwnerUnique st
  notificationBindingReciprocal : notificationBindingReciprocal st

namespace ipcInvariantFull

/-! ### AN3-B.2: `@[simp]` projection abbrevs for the tuple form.

Each theorem projects one conjunct from a proof of `ipcInvariantFull st`.
The `@[simp]` attribute lets `simp_all` collapse long projection chains to
the named form automatically.  Dot notation on a hypothesis `hInv :
ipcInvariantFull st` resolves to these via `SeLe4n.Kernel.ipcInvariantFull`
namespace lookup, so `hInv.donationOwnerValid` is accepted by the
elaborator. -/

@[simp] theorem ipcInvariant {st : SystemState}
    (h : ipcInvariantFull st) : _root_.SeLe4n.Kernel.ipcInvariant st :=
  h.1

@[simp] theorem allPendingMessagesBounded {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.allPendingMessagesBounded st :=
  h.2.1

@[simp] theorem badgeWellFormed {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.badgeWellFormed st :=
  h.2.2.1

@[simp] theorem blockedThreadsPendingMessageConsistent {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.blockedThreadsPendingMessageConsistent st :=
  h.2.2.2.1

@[simp] theorem blockedThreadTimeoutConsistent {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.blockedThreadTimeoutConsistent st :=
  h.2.2.2.2.1

@[simp] theorem donationChainAcyclic {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.donationChainAcyclic st :=
  h.2.2.2.2.2.1

@[simp] theorem donationOwnerValid {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.donationOwnerValid st :=
  h.2.2.2.2.2.2.1

@[simp] theorem donationBudgetTransfer {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.donationBudgetTransfer st :=
  h.2.2.2.2.2.2.2.1

@[simp] theorem replyCallerLinkage {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.replyCallerLinkage st :=
  h.2.2.2.2.2.2.2.2.1

@[simp] theorem pendingReceiveReplyWellFormed {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.pendingReceiveReplyWellFormed st :=
  h.2.2.2.2.2.2.2.2.2.1

@[simp] theorem donationOwnerUnique {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.donationOwnerUnique st :=
  h.2.2.2.2.2.2.2.2.2.2.1

@[simp] theorem notificationBindingReciprocal {st : SystemState}
    (h : ipcInvariantFull st) :
    _root_.SeLe4n.Kernel.notificationBindingReciprocal st :=
  h.2.2.2.2.2.2.2.2.2.2.2

end ipcInvariantFull

/- WS-SM SM6.D (PR #822 review): named projections for the structural core
(`ipcInvariantCore` = the first 13 conjuncts of `ipcInvariantFull`), so the
reply-store building blocks can read `hInv.ipcInvariant` etc. on a core hypothesis. -/
namespace ipcInvariantCore

theorem ipcInvariant {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.ipcInvariant st := h.1
theorem allPendingMessagesBounded {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.allPendingMessagesBounded st := h.2.1
theorem badgeWellFormed {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.badgeWellFormed st := h.2.2.1
theorem blockedThreadsPendingMessageConsistent {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.blockedThreadsPendingMessageConsistent st := h.2.2.2.1
theorem blockedThreadTimeoutConsistent {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.blockedThreadTimeoutConsistent st := h.2.2.2.2.1
theorem donationChainAcyclic {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.donationChainAcyclic st := h.2.2.2.2.2.1
theorem donationOwnerValid {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.donationOwnerValid st := h.2.2.2.2.2.2.1
theorem donationBudgetTransfer {st : SystemState} (h : ipcInvariantCore st) :
    _root_.SeLe4n.Kernel.donationBudgetTransfer st := h.2.2.2.2.2.2.2

end ipcInvariantCore

/-- WS-RR RR3.12: `ipcInvariantCore` **minus the three donation conjuncts** —
exactly what `ipcInvariantCore_of_nonBindingAgreements` reads of its pre-state.

That transport carries the eleven binding-free conjuncts across a
donation-read agreement and takes the three donation ones (`donationChainAcyclic`,
`donationOwnerValid`, `donationBudgetTransfer`) at the
**post**-state, so it never touches their pre-state versions.  Naming the eleven
it does read lets the donation return run from a pre-state whose
`donationOwnerValid` is relaxed — which is the state a reply leaves behind, and
therefore the state the reply chain's composite bundles have to start from. -/
def ipcInvariantCoreNonDonation (st : SystemState) : Prop :=
  ipcInvariant st ∧ allPendingMessagesBounded st ∧
  badgeWellFormed st ∧ blockedThreadsPendingMessageConsistent st ∧
  blockedThreadTimeoutConsistent st

namespace ipcInvariantCoreNonDonation

theorem ipcInvariant {st : SystemState} (h : ipcInvariantCoreNonDonation st) :
    _root_.SeLe4n.Kernel.ipcInvariant st := h.1
theorem allPendingMessagesBounded {st : SystemState} (h : ipcInvariantCoreNonDonation st) :
    _root_.SeLe4n.Kernel.allPendingMessagesBounded st := h.2.1
theorem badgeWellFormed {st : SystemState} (h : ipcInvariantCoreNonDonation st) :
    _root_.SeLe4n.Kernel.badgeWellFormed st := h.2.2.1
theorem blockedThreadsPendingMessageConsistent {st : SystemState}
    (h : ipcInvariantCoreNonDonation st) :
    _root_.SeLe4n.Kernel.blockedThreadsPendingMessageConsistent st := h.2.2.2.1
theorem blockedThreadTimeoutConsistent {st : SystemState} (h : ipcInvariantCoreNonDonation st) :
    _root_.SeLe4n.Kernel.blockedThreadTimeoutConsistent st := h.2.2.2.2

end ipcInvariantCoreNonDonation

/-- WS-RR RR3.12: the structural core drops its donation conjuncts. -/
theorem ipcInvariantCoreNonDonation_of_core {st : SystemState} (h : ipcInvariantCore st) :
    ipcInvariantCoreNonDonation st :=
  ⟨h.ipcInvariant, h.allPendingMessagesBounded, h.badgeWellFormed,
   h.blockedThreadsPendingMessageConsistent, h.blockedThreadTimeoutConsistent⟩

/-- WS-RR RR3.12: the relaxed bundle contains the eleven binding-free conjuncts
outright — the relaxation touches only `donationOwnerValid`. -/
theorem ipcInvariantCoreNonDonation_of_exceptDonationOwner {st : SystemState}
    {woken : SeLe4n.ThreadId} (h : ipcInvariantFullExceptDonationOwner st woken) :
    ipcInvariantCoreNonDonation st :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- AN3-B.1 bridge: `ipcInvariantFull` (tuple form) and `IpcInvariantFull`
(named-field form) are logically equivalent.  Proven by constructor-then-
cases so adding or removing a conjunct in both forms keeps the bridge
mechanical. -/
theorem ipcInvariantFull_iff_IpcInvariantFull (st : SystemState) :
    ipcInvariantFull st ↔ IpcInvariantFull st := by
  constructor
  · intro h
    exact ⟨h.ipcInvariant, h.allPendingMessagesBounded, h.badgeWellFormed,
           h.blockedThreadsPendingMessageConsistent, h.blockedThreadTimeoutConsistent,
           h.donationChainAcyclic, h.donationOwnerValid, h.donationBudgetTransfer,
           h.replyCallerLinkage, h.pendingReceiveReplyWellFormed, h.donationOwnerUnique,
           h.notificationBindingReciprocal⟩
  · intro h
    exact ⟨h.ipcInvariant, h.allPendingMessagesBounded, h.badgeWellFormed,
           h.blockedThreadsPendingMessageConsistent, h.blockedThreadTimeoutConsistent,
           h.donationChainAcyclic, h.donationOwnerValid, h.donationBudgetTransfer,
           h.replyCallerLinkage, h.pendingReceiveReplyWellFormed, h.donationOwnerUnique,
           h.notificationBindingReciprocal⟩

/-- AN3-B.1: forward direction of the bridge, as a convenience coercion.
Used by callers that prefer the named-field form. -/
theorem ipcInvariantFull.toStruct {st : SystemState}
    (h : ipcInvariantFull st) : IpcInvariantFull st :=
  (ipcInvariantFull_iff_IpcInvariantFull st).mp h

/-- AN3-B.1: backward direction of the bridge. -/
theorem IpcInvariantFull.toTuple {st : SystemState}
    (h : IpcInvariantFull st) : ipcInvariantFull st :=
  (ipcInvariantFull_iff_IpcInvariantFull st).mpr h

-- ============================================================================
-- AI4-A (M-01): Frame lemmas for cleanupPreReceiveDonation
--
-- cleanupPreReceiveDonation only modifies schedContextBinding on TCBs and
-- boundThread on a SchedContext, via returnDonatedSchedContext. In 3 of 4
-- branches it returns st unchanged. These frame lemmas establish that the
-- cleanup is transparent to all IPC and scheduler invariants.
-- ============================================================================

/-- AI4-A: cleanupPreReceiveDonation preserves scheduler state. -/
theorem cleanupPreReceiveDonation_scheduler_eq
    (st : SystemState) (receiver : SeLe4n.ThreadId) :
    (cleanupPreReceiveDonation st receiver).scheduler =
      { st.scheduler with reschedulePending :=
          (cleanupPreReceiveDonation st receiver).scheduler.reschedulePending } :=
  cleanupPreReceiveDonation_elimPops
    (P := fun s => s.scheduler = { st.scheduler with reschedulePending := s.scheduler.reschedulePending })
    rfl
    (fun scId o n s h => returnDonatedSchedContext_scheduler_eq st s receiver scId o n h)
    (fun _ _ _ h => by dsimp only; rw [keepDonatedSchedContext_scheduler_eq h])

/-- **WS-RR RR8.12**: and so does the `Checked` variant the live receive path
runs.

A corollary through `cleanupPreReceiveDonationChecked_ok_eq_cleanup`, not a second
case analysis: the two variants are pointwise equal on `.ok` (AK1-A), so the
defensive twin's frame *is* this one.  Re-deriving it from the checked body would
be a second answer to a question the bridge already settles, and the two could
then disagree about a branch. -/
theorem cleanupPreReceiveDonationChecked_scheduler_eq
    (st st' : SystemState) (receiver : SeLe4n.ThreadId)
    (h : cleanupPreReceiveDonationChecked st receiver = .ok st') :
    st'.scheduler = { st.scheduler with reschedulePending := st'.scheduler.reschedulePending } :=
  (cleanupPreReceiveDonationChecked_ok_eq_cleanup st st' receiver h) ▸
    cleanupPreReceiveDonation_scheduler_eq st receiver

/-- AI4-A: cleanupPreReceiveDonation preserves objects.invExt. -/
theorem cleanupPreReceiveDonation_preserves_objects_invExt
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt) :
    (cleanupPreReceiveDonation st receiver).objects.invExt :=
  cleanupPreReceiveDonation_elimPops (P := fun s => s.objects.invExt) hObjInv
    (fun scId o n s h => returnDonatedSchedContext_preserves_objects_invExt' st s receiver scId
      o n hObjInv h)
    (fun _ _ _ h => keepDonatedSchedContext_objects_invExt hObjInv h)

-- Helper: returnDonatedSchedContext only stores TCB/SchedContext objects.
-- For any invariant quantified over non-TCB/non-SchedContext objects (endpoints,
-- notifications), the invariant is trivially preserved because those objects
-- are unchanged by storeObject on different-typed ObjIds.
-- This is proven via storeObject's insert semantics on the object store.

/-- AI4-A: returnDonatedSchedContext preserves objects.invExt.
(WS-SM SM6.E: promoted from `private`; the reply path's return consumes
it.) -/
theorem returnDonatedSchedContext_preserves_objects_invExt
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    st'.objects.invExt :=
  -- WS-OD OD3.2: the pop's fourth store made a fifth copy of the operation's
  -- case analysis non-compiling; this is the shared derivation instead.
  returnDonatedSchedContext_preserves_objects_invExt'
    st st' serverTid scId originalOwner newOwner? hObjInv h

/-- AI4-A: Backward transport — notifications are unchanged by returnDonatedSchedContext.
returnDonatedSchedContext stores 1 SchedContext + 2 TCBs. A notification in the
post-state must have been in the pre-state because storeObject on non-notification
ObjIds cannot create notification objects. -/
theorem returnDonatedSchedContext_notification_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (oid : SeLe4n.ObjId) (ntfn : Notification)
    (hNtfn : st'.objects[oid]? = some (.notification ntfn)) :
    st.objects[oid]? = some (.notification ntfn) :=
  -- WS-OD OD3.2: an instance of the shared kind frame — the donation return
  -- writes a SchedContext, a Reply and two TCBs, so a notification in the
  -- post-state was never one of its targets.
  returnDonatedSchedContext_objects_backward_of_kind st st' serverTid scId originalOwner
    newOwner? hObjInv h oid _ (donationReturnWritesKind_notification ntfn) hNtfn

/-- AI4-A: TCB forward transport through cleanupPreReceiveDonation.
If a TCB exists at `tid.toObjId` in `st`, some TCB still exists there after cleanup.
The cleanup stores TCBs at receiver/owner ObjIds (preserving TCB-ness) and a
SchedContext at scId.toObjId. For any `tid` whose ObjId is distinct from all three
(or equals a TCB-stored target), a TCB still exists. -/
theorem cleanupPreReceiveDonation_tcb_forward
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (tid : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hTcb : ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb)) :
    ∃ tcb', (cleanupPreReceiveDonation st receiver).objects[tid.toObjId]? = some (.tcb tcb') := by
  obtain ⟨tcb, hPre⟩ := hTcb
  exact cleanupPreReceiveDonation_elimPops (P := fun s => ∃ tcb', s.objects[tid.toObjId]? = some (.tcb tcb'))
    ⟨tcb, hPre⟩
    (fun scId o n s h => by
      obtain ⟨tcb', hPost, _⟩ :=
        returnDonatedSchedContext_tcb_rewrite st s receiver scId o hObjInv n h tid.toObjId tcb hPre
      exact ⟨tcb', hPost⟩)
    (fun _ _ _ h => by
      obtain ⟨tcb', hPost, _⟩ := (keepDonatedSchedContext_tcb_bindingRewrite hObjInv h).1 _ _ hPre
      exact ⟨tcb', hPost⟩)

/-- AI4-A: TCB ipcState backward transport through cleanupPreReceiveDonation.
If a TCB exists in the cleaned state, there's a TCB in the original state with
the same ipcState. This holds because cleanupPreReceiveDonation only modifies
schedContextBinding, not ipcState. -/
theorem cleanupPreReceiveDonation_tcb_ipcState_backward
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (tid : SeLe4n.ThreadId) (tcb' : TCB)
    (hTcb' : (cleanupPreReceiveDonation st receiver).objects[tid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState := by
  revert hTcb'
  refine cleanupPreReceiveDonation_elimPops
    (P := fun s => s.objects[tid.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧ tcb.ipcState = tcb'.ipcState)
    (fun h => ⟨tcb', h, rfl⟩) (fun scId o n s h hT => ?_) (fun _ _ _ h hT => ?_)
  · obtain ⟨tcb, hPre, _, _, rfl⟩ :=
      returnDonatedSchedContext_tcb_rewrite_backward st s receiver scId o n hObjInv h tid.toObjId tcb' hT
    exact ⟨tcb, hPre, rfl⟩
  · exact keepDonatedSchedContext_tcb_ipcState_backward hObjInv h _ _ hT

/-- AI4-A: Backward transport — endpoints are unchanged by returnDonatedSchedContext.
returnDonatedSchedContext stores 1 SchedContext + 2 TCBs. An endpoint in the
post-state must have been in the pre-state because storeObject on non-endpoint
ObjIds cannot create endpoint objects. -/
theorem returnDonatedSchedContext_endpoint_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hEp : st'.objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) :=
  -- WS-OD OD3.2: an instance of the shared kind frame.
  returnDonatedSchedContext_objects_backward_of_kind st st' serverTid scId originalOwner
    newOwner? hObjInv h oid _ (donationReturnWritesKind_endpoint ep) hEp

/-- AI4-A: Endpoint backward transport through cleanupPreReceiveDonation.
If an endpoint exists at oid in the cleaned state, it existed identically in
the original state. This holds because cleanupPreReceiveDonation only stores
TCB and SchedContext objects. -/
theorem cleanupPreReceiveDonation_endpoint_backward
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hEp : (cleanupPreReceiveDonation st receiver).objects[oid]? = some (.endpoint ep)) :
    st.objects[oid]? = some (.endpoint ep) :=
  (cleanupPreReceiveDonation_objects_iff_of_kind st receiver hObjInv oid _
    (donationReturnWritesKind_endpoint ep)).mp hEp

/-- AI4-A: Backward transport — CNodes are unchanged by returnDonatedSchedContext.
returnDonatedSchedContext stores 1 SchedContext + 2 TCBs. A CNode in the
post-state must have been in the pre-state. -/
theorem returnDonatedSchedContext_cnode_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (oid : SeLe4n.ObjId) (cn : CNode)
    (hCn : st'.objects[oid]? = some (.cnode cn)) :
    st.objects[oid]? = some (.cnode cn) :=
  -- WS-OD OD3.2: an instance of the shared kind frame.
  returnDonatedSchedContext_objects_backward_of_kind st st' serverTid scId originalOwner
    newOwner? hObjInv h oid _ (donationReturnWritesKind_cnode cn) hCn

/-- AI4-A: Forward transport — endpoints in pre-state exist identically in post-state
of returnDonatedSchedContext. Since the function only stores TCB/SchedContext objects,
endpoint objects at any ObjId are unchanged. -/
theorem returnDonatedSchedContext_endpoint_forward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hEp : st.objects[oid]? = some (.endpoint ep)) :
    st'.objects[oid]? = some (.endpoint ep) :=
  -- WS-OD OD3.2: the forward half of the same shared kind frame.
  returnDonatedSchedContext_objects_forward_of_kind st st' serverTid scId originalOwner
    newOwner? hObjInv h oid _ (donationReturnWritesKind_endpoint ep) hEp

/-- AI4-A: Forward transport — endpoints in pre-state exist identically in the
cleaned state after cleanupPreReceiveDonation. -/
theorem cleanupPreReceiveDonation_endpoint_forward
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (oid : SeLe4n.ObjId) (ep : Endpoint)
    (hEp : st.objects[oid]? = some (.endpoint ep)) :
    (cleanupPreReceiveDonation st receiver).objects[oid]? = some (.endpoint ep) :=
  (cleanupPreReceiveDonation_objects_iff_of_kind st receiver hObjInv oid _
    (donationReturnWritesKind_endpoint ep)).mpr hEp

/-- AI4-A: TCB backward transport through returnDonatedSchedContext for queue fields.
If a TCB exists in the post-state, there's a TCB in the pre-state with the same
wait-queue links, ipcState, and pendingMessage. Only schedContextBinding may differ. -/
theorem returnDonatedSchedContext_tcb_queue_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (tid : SeLe4n.ObjId) (tcb' : TCB)
    (hTcb' : st'.objects[tid]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[tid]? = some (.tcb tcb) ∧
      tcb.waitNextCode = tcb'.waitNextCode ∧ tcb.waitPrevCode = tcb'.waitPrevCode ∧
      tcb.ipcState = tcb'.ipcState ∧ tcb.pendingMessage = tcb'.pendingMessage := by
  -- WS-OD OD3.2: an instance of the shared TCB binding rewrite — the donation
  -- return moves one field, so every other field agrees by `rfl` on the record
  -- update rather than by a copy of the operation's case analysis.
  obtain ⟨tcb, hPre, _, _, rfl⟩ :=
    returnDonatedSchedContext_tcb_rewrite_backward st st' serverTid scId originalOwner
      newOwner? hObjInv h tid tcb' hTcb'
  exact ⟨tcb, hPre, rfl, rfl, rfl, rfl⟩

/-- IPC de-threading D2: `returnDonatedSchedContext` preserves each TCB's
`(ipcState, replyObject)` pair backward — its three stores rewrite only a
`SchedContext`'s `boundThread` and two TCBs' `schedContextBinding`, never `ipcState`
or `replyObject`, so each store frames the pair (`rfl`).  Mirrors
`returnDonatedSchedContext_tcb_queue_backward`; feeds the
`blockedOnReplyHasReplyObject` frame for the receive-block path. -/
theorem returnDonatedSchedContext_tcb_ipcState_replyObject_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (tid : SeLe4n.ObjId) (tcb' : TCB)
    (hTcb' : st'.objects[tid]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[tid]? = some (.tcb tcb) ∧
      tcb.ipcState = tcb'.ipcState ∧ tcb.replyObject = tcb'.replyObject := by
  -- WS-OD OD3.2: an instance of the shared TCB binding rewrite.
  obtain ⟨tcb, hPre, _, _, rfl⟩ :=
    returnDonatedSchedContext_tcb_rewrite_backward st st' serverTid scId originalOwner
      newOwner? hObjInv h tid tcb' hTcb'
  exact ⟨tcb, hPre, rfl, rfl⟩

/-- IPC de-threading D5: `returnDonatedSchedContext` preserves each TCB's `timeoutBudget` backward —
its three stores rewrite only a `SchedContext`'s `boundThread` and two TCBs' `schedContextBinding`,
never `timeoutBudget`, so each store frames the field (`rfl`).  Mirrors
`returnDonatedSchedContext_tcb_ipcState_replyObject_backward`; feeds the donation-return leg of the
receive family's `timeoutBudgetFrame`. -/
theorem returnDonatedSchedContext_tcb_timeoutBudget_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (tid : SeLe4n.ObjId) (tcb' : TCB)
    (hTcb' : st'.objects[tid]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[tid]? = some (.tcb tcb) ∧
      tcb.timeoutBudget = tcb'.timeoutBudget := by
  -- WS-OD OD3.2: an instance of the shared TCB binding rewrite.
  obtain ⟨tcb, hPre, _, _, rfl⟩ :=
    returnDonatedSchedContext_tcb_rewrite_backward st st' serverTid scId originalOwner
      newOwner? hObjInv h tid tcb' hTcb'
  exact ⟨tcb, hPre, rfl⟩

/-- IPC de-threading D6: characterise each TCB's `schedContextBinding` after
`returnDonatedSchedContext`.  Unlike `ipcState`/`replyObject` (preserved), the binding *changes*
at the two written TCB slots: the thread the context goes back to gets
`donationReturnBinding scId newOwner?` and the server becomes `.unbound`; every other slot frames
from the pre-state.

WS-OD OD3.2: the middle clause reads `donationReturnBinding scId newOwner?` rather than
`.bound scId`, which is the same statement at `newOwner? = none` — every call site in the tree
today — and the widening the reply stack needs one level up, where the target is itself a donor
and must come back `.donated scId outer`. -/
theorem returnDonatedSchedContext_tcb_schedContextBinding_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (tid : SeLe4n.ObjId) (tcb' : TCB)
    (hTcb' : st'.objects[tid]? = some (.tcb tcb')) :
    (tid = serverTid.toObjId → tcb'.schedContextBinding = .unbound) ∧
    (tid ≠ serverTid.toObjId → tid = originalOwner.toObjId →
      tcb'.schedContextBinding = if scId.word = 0 then .unbound
        else donationReturnBinding scId (SeLe4n.ThreadId.linkNorm newOwner?)) ∧
    (tid ≠ serverTid.toObjId → tid ≠ originalOwner.toObjId →
      ∃ tcb, st.objects[tid]? = some (.tcb tcb) ∧
        tcb.schedContextBinding = tcb'.schedContextBinding) :=
  -- WS-OD OD3.2: **the binding trichotomy, widened at the target.**  The thread
  -- the context goes back to now carries `donationReturnBinding scId newOwner?`
  -- — `.bound scId` at the bottom of the stack, `.donated scId outer` one level
  -- up — which is the statement change the chain needs and the reason this row
  -- re-bases rather than re-proves.
  returnDonatedSchedContext_tcb_binding_cases st st' serverTid scId originalOwner
    newOwner? hObjInv h tid tcb' hTcb'

/-- IPC de-threading D6: `returnDonatedSchedContext` preserves `donationBudgetTransfer`.  Given
the server held the SchedContext in the pre-state (`hServerScId`), the return moves it from the
server (now `.unbound`) to the owner (`.bound scId`).  A post-state pair sharing some `scId''`
must therefore both pull back into the pre-state (the server cannot be one of them — it is now
`.unbound`), where `donationBudgetTransfer st` rules the share out — using the server's pre-state
`scId` reference for the owner-vs-framed case. -/
theorem returnDonatedSchedContext_preserves_donationBudgetTransfer
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (stcb : TCB)
    (hServerObj : st.objects[serverTid.toObjId]? = some (.tcb stcb))
    (hServerScId : stcb.schedContextBinding.scId? = some scId)
    (hInv : donationBudgetTransfer st)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    donationBudgetTransfer st' := by
  intro tid1 tid2 tcb1 tcb2 scId'' h1 h2 hNe hB1 hB2
  -- The server's post-binding is `.unbound`, so neither witness is the server.
  have hNS : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB), st'.objects[tid.toObjId]? = some (.tcb tcb) →
      tcb.schedContextBinding.scId? = some scId'' → tid.toObjId ≠ serverTid.toObjId := by
    intro tid tcb hObj hB hEq
    rw [(returnDonatedSchedContext_tcb_schedContextBinding_backward st st' serverTid scId originalOwner
      hObjInv newOwner? h tid.toObjId tcb hObj).1 hEq] at hB
    simp [SchedContextBinding.scId?] at hB
  have hNS1 := hNS tid1 tcb1 h1 hB1
  have hNS2 := hNS tid2 tcb2 h2 hB2
  -- A non-server, non-owner slot frames to a pre-state TCB carrying the same `scId''`.
  have hPre : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB), st'.objects[tid.toObjId]? = some (.tcb tcb) →
      tid.toObjId ≠ serverTid.toObjId → tid.toObjId ≠ originalOwner.toObjId →
      tcb.schedContextBinding.scId? = some scId'' →
      ∃ ptcb, st.objects[tid.toObjId]? = some (.tcb ptcb) ∧
        ptcb.schedContextBinding.scId? = some scId'' := by
    intro tid tcb hObj hNeS hNeO hB
    obtain ⟨ptcb, hPreObj, hPbind⟩ := (returnDonatedSchedContext_tcb_schedContextBinding_backward
      st st' serverTid scId originalOwner hObjInv newOwner? h tid.toObjId tcb hObj).2.2 hNeS hNeO
    exact ⟨ptcb, hPreObj, by rw [hPbind]; exact hB⟩
  -- WS-OD OD3.2: the target's post-binding names `scId` on **both** arms of
  -- `donationReturnBinding`, so this step is insensitive to the stack depth.
  have hOwnerScId : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB), st'.objects[tid.toObjId]? = some (.tcb tcb) →
      tid.toObjId ≠ serverTid.toObjId → tid.toObjId = originalOwner.toObjId →
      tcb.schedContextBinding.scId? = some scId'' → scId'' = scId := by
    intro tid tcb hObj hNeS hEqO hB
    rw [(returnDonatedSchedContext_tcb_schedContextBinding_backward st st' serverTid scId originalOwner
      hObjInv newOwner? h tid.toObjId tcb hObj).2.1 hNeS hEqO,
      ite_eq_right (SchedContextBinding.scId?_ofCodes_word_ne_zero hServerScId),
      donationReturnBinding_scId?] at hB
    exact (Option.some.inj hB).symm
  by_cases hO1 : tid1.toObjId = originalOwner.toObjId
  · have hEqScId := hOwnerScId tid1 tcb1 h1 hNS1 hO1 hB1
    have hO2 : tid2.toObjId ≠ originalOwner.toObjId := fun hEq =>
      hNe (ThreadId.toObjId_injective tid1 tid2 (hO1.trans hEq.symm))
    obtain ⟨ptcb2, hPre2, hPbind2⟩ := hPre tid2 tcb2 h2 hNS2 hO2 hB2
    refine hInv tid2 serverTid ptcb2 stcb scId hPre2 hServerObj (fun hEq => hNS2 (by rw [hEq])) ?_ hServerScId
    rw [← hEqScId]; exact hPbind2
  · by_cases hO2 : tid2.toObjId = originalOwner.toObjId
    · have hEqScId := hOwnerScId tid2 tcb2 h2 hNS2 hO2 hB2
      obtain ⟨ptcb1, hPre1, hPbind1⟩ := hPre tid1 tcb1 h1 hNS1 hO1 hB1
      refine hInv tid1 serverTid ptcb1 stcb scId hPre1 hServerObj (fun hEq => hNS1 (by rw [hEq])) ?_ hServerScId
      rw [← hEqScId]; exact hPbind1
    · obtain ⟨ptcb1, hPre1, hPbind1⟩ := hPre tid1 tcb1 h1 hNS1 hO1 hB1
      obtain ⟨ptcb2, hPre2, hPbind2⟩ := hPre tid2 tcb2 h2 hNS2 hO2 hB2
      exact hInv tid1 tid2 ptcb1 ptcb2 scId'' hPre1 hPre2 hNe hPbind1 hPbind2

/-- IPC de-threading D6: `returnDonatedSchedContext` preserves the object map at every key other
than the three it writes (`scId` SchedContext, `originalOwner` TCB, `serverTid` TCB). -/
theorem returnDonatedSchedContext_objects_ne
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (oid : SeLe4n.ObjId)
    (hNeSc : oid ≠ scId.toObjId) (hNeO : oid ≠ originalOwner.toObjId)
    (hNeS : oid ≠ serverTid.toObjId)
    (hNotReply : ∀ r : Reply, st.objects[oid]? ≠ some (.reply r)) :
    st'.objects[oid]? = st.objects[oid]? :=
  -- WS-OD OD3.2: the pop also clears the context's stack head, which is a
  -- **Reply** — so "not one of the three keys" is no longer enough and the
  -- caller states what it knows about the key's contents.  Every consumer in the
  -- tree reads a key it has already resolved to a SchedContext or a TCB, so the
  -- new hypothesis is discharged by the witness it already holds.
  returnDonatedSchedContext_objects_ne_of_not_reply st st' serverTid scId originalOwner
    newOwner? hObjInv h oid hNeSc hNeO hNeS hNotReply

section HeldPopDonationFacts

variable {st st' : SystemState} {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
  {newOwner? : Option SeLe4n.ThreadId}

/-- **The held pop's threads**: the holder with the binding the frame below owes,
and every other thread as it was. -/
theorem keepDonatedSchedContext_tcb_split (hObjInv : st.objects.invExt)
    (h : keepDonatedSchedContext st holder scId newOwner? = .ok st')
    (X : SeLe4n.ThreadId) (t : TCB) (hX : st'.objects[X.toObjId]? = some (.tcb t)) :
    (X = holder ∧ ∃ ht : TCB, st.objects[holder.toObjId]? = some (.tcb ht) ∧
        t.schedContextBinding =
          donationReturnBinding scId (SeLe4n.ThreadId.linkNorm (heldPopOwner? ht.schedContextBinding newOwner?))) ∨
      (X ≠ holder ∧ st.objects[X.toObjId]? = some (.tcb t)) := by
  obtain ⟨_, _, ht, _, _, _, _, hO, _, _, hHt', tBwd, _, _, _⟩ :=
    keepDonatedSchedContext_objects hObjInv h
  by_cases e : X.toObjId = holder.toObjId
  · have eX := SeLe4n.ThreadId.toObjId_injective _ _ e
    subst eX
    rw [hHt'] at hX; cases hX
    exact Or.inl ⟨rfl, ht, hO,
      ofCodes_donationReturnBinding _ _ (keepDonatedSchedContext_ok_scId_ne_zero h)⟩
  · exact Or.inr ⟨fun h => e (h ▸ rfl), tBwd _ _ e hX⟩

/-- The binding the held pop writes names the context it keeps. -/
theorem donationReturnBinding_scId?_eq {scId s : SeLe4n.SchedContextId}
    {n : Option SeLe4n.ThreadId} (h : (donationReturnBinding scId n).scId? = some s) : s = scId := by
  cases n <;> simpa [SchedContextBinding.scId?] using h.symm

/-- **The held pop keeps `donationBudgetTransfer`**: the holder keeps the context
its binding named (the pop's guard), and no other thread moves. -/
theorem keepDonatedSchedContext_preserves_donationBudgetTransfer (hObjInv : st.objects.invExt)
    (hInv : donationBudgetTransfer st)
    (h : keepDonatedSchedContext st holder scId newOwner? = .ok st') :
    donationBudgetTransfer st' := by
  obtain ⟨ht, hO, hG, -⟩ := keepDonatedSchedContext_holder hObjInv h
  intro t1 t2 tcb1 tcb2 s h1 h2 hNe hS1 hS2
  rcases keepDonatedSchedContext_tcb_split hObjInv h t1 tcb1 h1 with ⟨e1, hb1⟩ | ⟨_, hPre1⟩ <;>
    rcases keepDonatedSchedContext_tcb_split hObjInv h t2 tcb2 h2 with ⟨e2, hb2⟩ | ⟨_, hPre2⟩
  · exact hNe (e1.trans e2.symm)
  · subst e1; obtain ⟨_, _, hb1⟩ := hb1
    rw [hb1] at hS1; obtain rfl := donationReturnBinding_scId?_eq hS1
    exact hInv _ t2 ht tcb2 _ hO hPre2 hNe hG hS2
  · subst e2; obtain ⟨_, _, hb2⟩ := hb2
    rw [hb2] at hS2; obtain rfl := donationReturnBinding_scId?_eq hS2
    exact hInv t1 _ tcb1 ht _ hPre1 hO hNe hS1 hG
  · exact hInv t1 t2 tcb1 tcb2 s hPre1 hPre2 hNe hS1 hS2

/-- **The held pop keeps `donationOwnerUnique`**, given that no loan already names
the outer caller the holder comes to owe (`donationOuterUnowned`). -/
theorem keepDonatedSchedContext_preserves_donationOwnerUnique (hObjInv : st.objects.invExt)
    (hInv : donationOwnerUnique st) (hOuterFree : donationOuterUnowned st newOwner?)
    (h : keepDonatedSchedContext st holder scId newOwner? = .ok st') :
    donationOwnerUnique st' := by
  intro t1 t2 tcb1 tcb2 s1 s2 o h1 h2 hB1 hB2
  rcases keepDonatedSchedContext_tcb_split hObjInv h t1 tcb1 h1 with ⟨e1, hb1⟩ | ⟨_, hPre1⟩ <;>
    rcases keepDonatedSchedContext_tcb_split hObjInv h t2 tcb2 h2 with ⟨e2, hb2⟩ | ⟨_, hPre2⟩
  · exact e1.trans e2.symm
  · obtain ⟨_, _, hb1⟩ := hb1
    rw [hb1] at hB1
    cases hN : SeLe4n.ThreadId.linkNorm (heldPopOwner? _ newOwner?) with
    | none => rw [hN] at hB1; cases hB1
    | some outer =>
      rw [hN] at hB1
      replace hN := SeLe4n.ThreadId.of_linkNorm_eq_some hN
      simp only [donationReturnBinding_some, SchedContextBinding.donated.injEq] at hB1
      obtain ⟨-, rfl⟩ := hB1
      exact absurd hB2 (hOuterFree outer (heldPopOwner?_some hN).2 t2 tcb2 s2 hPre2)
  · obtain ⟨_, _, hb2⟩ := hb2
    rw [hb2] at hB2
    cases hN : SeLe4n.ThreadId.linkNorm (heldPopOwner? _ newOwner?) with
    | none => rw [hN] at hB2; cases hB2
    | some outer =>
      rw [hN] at hB2
      replace hN := SeLe4n.ThreadId.of_linkNorm_eq_some hN
      simp only [donationReturnBinding_some, SchedContextBinding.donated.injEq] at hB2
      obtain ⟨-, rfl⟩ := hB2
      exact absurd hB1 (hOuterFree outer (heldPopOwner?_some hN).2 t1 tcb1 s1 hPre1)
  · exact hInv t1 t2 tcb1 tcb2 s1 s2 o hPre1 hPre2 hB1 hB2

/-- **The held pop keeps `donationOwnerValid`**: a holder on loan comes to owe an
outer caller the pop accepted (`outerCallerAcceptable`: a stored, reply-blocked
thread holding no loan), and every other loan and its context are as they were;
an owner that is the holder held the context as its own, which the pop keeps
(`heldPopOwner?`: a `.bound` holder stays `.bound`). -/
theorem keepDonatedSchedContext_preserves_donationOwnerValid (hObjInv : st.objects.invExt)
    (hInv : donationOwnerValid st)
    (h : keepDonatedSchedContext st holder scId newOwner? = .ok st') :
    donationOwnerValid st' := by
  obtain ⟨sc, head?, ht, hSc, hB0, hOut, _, hHt, _, hSc', hHtPost, _, tFwd, _, cFwd⟩ :=
    keepDonatedSchedContext_objects hObjInv h
  obtain ⟨ht2, hO2, hG, -⟩ := keepDonatedSchedContext_holder hObjInv h
  rw [hHt] at hO2
  obtain rfl : ht = ht2 := by injection hO2 with e; injection e
  intro tid tcb s o hT hBdT
  rcases keepDonatedSchedContext_tcb_split hObjInv h tid tcb hT with ⟨rfl, hb⟩ | ⟨hNe, hT0⟩
  · obtain ⟨ht', hHt'', hb⟩ := hb
    rw [hHt] at hHt''
    obtain rfl : ht = ht' := by injection hHt'' with e; injection e
    rw [hb] at hBdT
    cases hN : SeLe4n.ThreadId.linkNorm (heldPopOwner? ht.schedContextBinding newOwner?) with
    | none => rw [hN] at hBdT; cases hBdT
    | some outer =>
      rw [hN] at hBdT
      replace hN := SeLe4n.ThreadId.of_linkNorm_eq_some hN
      simp only [donationReturnBinding_some, SchedContextBinding.donated.injEq] at hBdT
      obtain ⟨rfl, rfl⟩ := hBdT
      rw [heldPopOuter?_of_getTcb ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hHt), hN] at hOut
      obtain ⟨hNeO, -, oT, hOt, hU, hR⟩ := outerCallerAcceptable_some_char st tid tid _ hOut
      exact ⟨⟨_, hSc', hB0⟩, oT,
        tFwd _ _ (fun e => hNeO (SeLe4n.ThreadId.toObjId_injective _ _ e))
          ((SystemState.getTcb?_eq_some_iff _ _ _).mp hOt), hU, hR⟩
  · obtain ⟨⟨x, hx, hxB⟩, oT, hoT, hoU, hoR⟩ := hInv tid tcb s o hT0 hBdT
    have hsNe : s.toObjId ≠ scId.toObjId := by
      intro e
      rw [e, hSc] at hx
      cases hx
      rw [hB0] at hxB
      exact hNe (Option.some.inj hxB).symm
    by_cases hoE : o.toObjId = holder.toObjId
    · -- The owner is the holder: it owned the context it holds (a loan's owner is
      -- not itself on loan), so the pop keeps it `.bound` (seL4 writes nothing
      -- to it), and its reply wait is untouched.
      rw [hoE, hHt] at hoT
      have e : ht = oT := by injection hoT with e; injection e
      subst e
      have hb : heldPopOwner? ht.schedContextBinding newOwner? = none := by
        unfold heldPopOwner?; rw [hoU]; rfl
      rw [hoE]
      refine ⟨⟨x, cFwd _ _ hsNe hx, hxB⟩, _, hHtPost, ?_, hoR⟩
      show (SchedContextBinding.ofCodes
        (SchedContextBinding.scCode (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)))
        (SchedContextBinding.ownerCode
          (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)))).isDonated = false
      rw [ofCodes_donationReturnBinding _ _ (keepDonatedSchedContext_ok_scId_ne_zero h), hb]; rfl
    · exact ⟨⟨x, cFwd _ _ hsNe hx, hxB⟩, oT, tFwd _ _ hoE hoT, hoU, hoR⟩

end HeldPopDonationFacts

/-- IPC de-threading D6: `cleanupPreReceiveDonation` preserves `donationBudgetTransfer` — it is
either a no-op (no donated binding) or a single `returnDonatedSchedContext` of the receiver's own
donation (`scId? = some scId`), which preserves the conjunct. -/
theorem cleanupPreReceiveDonation_preserves_donationBudgetTransfer
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : donationBudgetTransfer st) :
    donationBudgetTransfer (cleanupPreReceiveDonation st receiver) := by
  unfold cleanupPreReceiveDonation
  cases hL : lookupTcb st receiver with
  | none => exact hInv
  | some recvTcb =>
    simp only
    cases hBind : recvTcb.schedContextBinding with
    | unbound => exact hInv
    | bound scId => exact hInv
    | donated scId originalOwner =>
      simp only
      cases hRet : popHeldReplyHead st receiver scId originalOwner with
      | error _ => exact hInv
      | ok st' =>
        simp only
        exact popHeldReplyHead_liftPops hRet
          (fun n s hPop => returnDonatedSchedContext_preserves_donationBudgetTransfer st s receiver
            scId originalOwner hObjInv recvTcb (lookupTcb_some_objects st receiver recvTcb hL)
            (by rw [hBind]; rfl) hInv n hPop)
          (fun _ _ hK => keepDonatedSchedContext_preserves_donationBudgetTransfer hObjInv hInv hK)

/-- WS-OD OD3.2: **`donationOwnerValid` at the thread the pop hands the context
back to, when that thread is itself a donor.**

The depth-≥ 2 half of `returnDonatedSchedContext_establishes_donationOwnerValid_of_except`,
split out because it is the one case that is *not* a pull-back to the pre-state:
the donation it must justify did not exist before the step.  Both clauses come
from what the pop itself writes and from `donationReturnOuterValid`:

* the context's `boundThread` is the rebound thread, which is
  `returnDonatedSchedContext_post_schedContext`; and
* the outer caller is `.unbound` and `.blockedOnReply`, which is the obligation's
  own first clause, carried across the step because the pop writes neither the
  outer caller's TCB (its two distinctness clauses) nor a Reply at that key.

At `newOwner? = none` the hypothesis `hTarget` is `.bound scId`, which is not a
`.donated`, so the lemma is vacuously discharged and the tree's behaviour today
never reaches it. -/
theorem returnDonatedSchedContext_donationOwnerValid_at_target
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (hOuter : donationReturnOuterValid st serverTid originalOwner newOwner?)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (tid : SeLe4n.ThreadId) (tcb : TCB)
    (scId' : SeLe4n.SchedContextId) (owner' : SeLe4n.ThreadId)
    (_hTcb : st'.objects[tid.toObjId]? = some (.tcb tcb))
    (hTarget : tcb.schedContextBinding =
      donationReturnBinding scId (SeLe4n.ThreadId.linkNorm newOwner?))
    (hBinding : tcb.schedContextBinding = .donated scId' owner')
    (hTidO : tid.toObjId = originalOwner.toObjId) :
    (∃ sc, st'.objects[scId'.toObjId]? = some (.schedContext sc) ∧
      sc.boundThread = some tid) ∧
    (∃ ownerTcb, st'.objects[owner'.toObjId]? = some (.tcb ownerTcb) ∧
      ownerTcb.schedContextBinding.isDonated = false ∧
      ∃ epId, ownerTcb.ipcState = .blockedOnReply epId) := by
  have hTidEq : tid = originalOwner := SeLe4n.ThreadId.toObjId_injective tid originalOwner hTidO
  -- The written binding is a donation, so the return is one level up the stack.
  obtain ⟨outer, hL⟩ : ∃ outer, SeLe4n.ThreadId.linkNorm newOwner? = some outer := by
    cases hN : SeLe4n.ThreadId.linkNorm newOwner? with
    | none => rw [hN] at hTarget; rw [hTarget] at hBinding; cases hBinding
    | some outer => exact ⟨outer, rfl⟩
  have hOuterEq : newOwner? = some outer := SeLe4n.ThreadId.of_linkNorm_eq_some hL
  have hDon : SchedContextBinding.donated scId outer = .donated scId' owner' := by
    rw [← hBinding, hTarget, hL]; rfl
  have hScEq : scId' = scId := (SchedContextBinding.donated.inj hDon).1.symm
  have hOwnerEq2 : owner' = outer := (SchedContextBinding.donated.inj hDon).2.symm
  subst hScEq; subst hOwnerEq2; subst hTidEq
  -- Clause 1: the pop points the context at the thread it rebound.
  obtain ⟨sc0, head?, hPre, hPost⟩ :=
    returnDonatedSchedContext_post_schedContext st st' serverTid scId' tid hObjInv newOwner? h
  -- Clause 2: the outer caller's own TCB, carried across the pop's writes.
  obtain ⟨outerTcb, hOuterObj, hOuterUnbound, ep, hOuterBlocked⟩ :=
    hOuter.outerIsDonor owner' hOuterEq
  have hNeTarget : owner'.toObjId ≠ tid.toObjId := fun hEq =>
    hOuter.outerNeTarget owner' hOuterEq (SeLe4n.ThreadId.toObjId_injective _ _ hEq)
  have hNeServer : owner'.toObjId ≠ serverTid.toObjId := fun hEq =>
    hOuter.outerNeServer owner' hOuterEq (SeLe4n.ThreadId.toObjId_injective _ _ hEq)
  have hNeSc : owner'.toObjId ≠ scId'.toObjId := by
    intro hEq; rw [hEq, hPre] at hOuterObj; cases hOuterObj
  have hR := returnDonatedSchedContext_ok_recipient_not_reserved st st' serverTid scId' tid
    newOwner? h
  refine ⟨⟨_, hPost, ?_⟩, ⟨outerTcb, ?_, hOuterUnbound, ep, hOuterBlocked⟩⟩
  · show SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode (some tid)) = some tid
    exact SeLe4n.ThreadId.ofLinkCode_linkCode _ fun e => hR (by cases Option.some.inj e; rfl)
  rw [returnDonatedSchedContext_objects_ne st st' serverTid scId' tid hObjInv newOwner? h
    owner'.toObjId hNeSc hNeTarget hNeServer
    (fun r hr => by rw [hOuterObj] at hr; cases hr)]
  exact hOuterObj

/-- IPC de-threading D6 / WS-RR RR3.12: `returnDonatedSchedContext` **establishes**
`donationOwnerValid` from the form relaxed at the owner it is handing the SchedContext back to.
The return hands `scId` back to `originalOwner` (server `.donated scId originalOwner` → server
`.unbound`, owner `.unbound` → `.bound scId`, `sc.boundThread := originalOwner`).  For every
*remaining* donation `tid ↦ .donated scId' owner'` (`tid` is neither the server — now `.unbound`
— nor the owner — now `.bound`): its SchedContext clause survives because `scId' ≠ scId` (else
`tid` and the server would both bind `scId`, forcing `tid = serverTid`); and its owner clause
survives because `owner' ≠ originalOwner` — **the one place donation-owner uniqueness is
needed**: were `owner'` the just-rebound `originalOwner`, both `tid` and the server would name
it, forcing `tid = serverTid` again.

That last step is also what makes the *relaxed* hypothesis enough, and hence what closes the
reply chain: the relaxation is exactly at `originalOwner`, and the remaining donations provably
do not name it.  The pre-state here is the one `endpointReply` leaves behind — the answered
caller already woken `.ready` while the server still holds the donation — where the unrelaxed
`donationOwnerValid` is false. -/
theorem returnDonatedSchedContext_establishes_donationOwnerValid_of_except
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (stcb : TCB)
    (hServerObj : st.objects[serverTid.toObjId]? = some (.tcb stcb))
    (hServerBind : stcb.schedContextBinding = .donated scId originalOwner)
    (hUnique : donationOwnerUnique st)
    (hInv : donationOwnerValidExcept st originalOwner)
    (newOwner? : Option SeLe4n.ThreadId)
    (hOuter : donationReturnOuterValid st serverTid originalOwner newOwner?)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    donationOwnerValid st' := by
  intro tid tcb scId' owner' hTcb hBinding
  have hBack := returnDonatedSchedContext_tcb_schedContextBinding_backward st st' serverTid scId
    originalOwner hObjInv newOwner? h tid.toObjId tcb hTcb
  have hTidNS : tid.toObjId ≠ serverTid.toObjId := by
    intro hEq; rw [hBack.1 hEq] at hBinding; cases hBinding
  -- WS-OD OD3.2: at the bottom of the reply stack the rebound thread carries
  -- `.bound scId` and cannot be a donation at all; one level up it carries
  -- `.donated scId outer`, and the conjunct is discharged there from the
  -- outer-caller obligation rather than being excluded.
  by_cases hTidO : tid.toObjId = originalOwner.toObjId
  · exact returnDonatedSchedContext_donationOwnerValid_at_target st st' serverTid scId
      originalOwner hObjInv newOwner? hOuter h tid tcb scId' owner' hTcb
      (by
        have e := hBack.2.1 hTidNS hTidO
        split at e
        · rw [e] at hBinding; cases hBinding
        · exact e) hBinding hTidO
  have hTidNO : tid.toObjId ≠ originalOwner.toObjId := hTidO
  obtain ⟨tcb0, hTcb0, hBind0⟩ := hBack.2.2 hTidNS hTidNO
  have hBind0' : tcb0.schedContextBinding = .donated scId' owner' := hBind0.trans hBinding
  -- Pre-state witnesses for `tid`'s donation and for the server's donation.
  obtain ⟨⟨sc', hSc', hBound'⟩, ⟨ownerTcb, hOwner0, hUnbound0, hCase0⟩⟩ :=
    hInv tid tcb0 scId' owner' hTcb0 hBind0'
  obtain ⟨⟨scS, hScS, hBoundS⟩, ⟨oOwnerTcb, hOOwner, _, _⟩⟩ :=
    hInv serverTid stcb scId originalOwner hServerObj hServerBind
  -- `scId' ≠ scId`: else `sc' = scS` ⇒ `boundThread` is both `tid` and `serverTid`.
  have hScIdNe : scId'.toObjId ≠ scId.toObjId := by
    intro hEq; rw [hEq, hScS] at hSc'
    obtain rfl := KernelObject.schedContext.inj (Option.some.inj hSc')
    rw [hBoundS] at hBound'
    exact hTidNS (by rw [(Option.some.inj hBound').symm])
  -- `tid`'s SchedContext slot is not a TCB slot the return rewrote.
  have hScNeO : scId'.toObjId ≠ originalOwner.toObjId := by
    intro hEq; rw [hEq, hOOwner] at hSc'; cases hSc'
  have hScNeS : scId'.toObjId ≠ serverTid.toObjId := by
    intro hEq; rw [hEq, hServerObj] at hSc'; cases hSc'
  -- `owner' ≠ serverTid` (server is `.donated`, owner is `.unbound`) and `owner' ≠ originalOwner`
  -- (uniqueness).
  have hOwnerNS : owner'.toObjId ≠ serverTid.toObjId := by
    intro hEq; rw [hEq, hServerObj] at hOwner0
    obtain rfl := KernelObject.tcb.inj (Option.some.inj hOwner0)
    rw [hServerBind] at hUnbound0; cases hUnbound0
  have hOwnerNO : owner'.toObjId ≠ originalOwner.toObjId := by
    intro hEq
    have hOwnerEq : owner' = originalOwner := ThreadId.toObjId_injective owner' originalOwner hEq
    have := hUnique tid serverTid tcb0 stcb scId' scId originalOwner hTcb0 hServerObj
      (hOwnerEq ▸ hBind0') hServerBind
    exact hTidNS (by rw [this])
  have hOwnerNSc : owner'.toObjId ≠ scId.toObjId := by
    intro hEq; rw [hEq, hScS] at hOwner0; cases hOwner0
  -- WS-RR RR3.12: the relaxed disjunct is `owner' = originalOwner`, which `hOwnerNO`
  -- has just excluded -- so the relaxed hypothesis yields the full `.blockedOnReply`
  -- clause for every donation that survives the return.
  obtain ⟨ep, hReply0⟩ : ∃ epId,
      ownerTcb.ipcState = .blockedOnReply epId :=
    hCase0.resolve_left (fun hEq => hOwnerNO (by rw [hEq]))
  refine ⟨⟨sc', ?_, hBound'⟩, ⟨ownerTcb, ?_, hUnbound0, ep, hReply0⟩⟩
  · rw [returnDonatedSchedContext_objects_ne st st' serverTid scId originalOwner hObjInv newOwner? h
      scId'.toObjId hScIdNe hScNeO hScNeS
      (fun r hr => by rw [hSc'] at hr; cases hr)]; exact hSc'
  · rw [returnDonatedSchedContext_objects_ne st st' serverTid scId originalOwner hObjInv newOwner? h
      owner'.toObjId hOwnerNSc hOwnerNO hOwnerNS
      (fun r hr => by rw [hOwner0] at hr; cases hr)]; exact hOwner0

/-- IPC de-threading D6: `returnDonatedSchedContext` preserves `donationOwnerValid` — the
unrelaxed instance of the establisher above (the full invariant implies the relaxed one at
every thread). -/
theorem returnDonatedSchedContext_preserves_donationOwnerValid
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (stcb : TCB)
    (hServerObj : st.objects[serverTid.toObjId]? = some (.tcb stcb))
    (hServerBind : stcb.schedContextBinding = .donated scId originalOwner)
    (hUnique : donationOwnerUnique st)
    (hInv : donationOwnerValid st)
    (newOwner? : Option SeLe4n.ThreadId)
    (hOuter : donationReturnOuterValid st serverTid originalOwner newOwner?)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    donationOwnerValid st' :=
  returnDonatedSchedContext_establishes_donationOwnerValid_of_except st st' serverTid scId
    originalOwner hObjInv stcb hServerObj hServerBind hUnique
    (donationOwnerValidExcept_of_donationOwnerValid originalOwner hInv) newOwner? hOuter h

/-- IPC de-threading D6: `cleanupPreReceiveDonation` preserves `donationOwnerValid` — a no-op
unless the receiver holds a donated SchedContext, in which case the single
`returnDonatedSchedContext` preserves the invariant (donation-owner uniqueness in hand). -/
theorem cleanupPreReceiveDonation_preserves_donationOwnerValid
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hUnique : donationOwnerUnique st)
    (hUnowned : cleanupDonationStackValid st receiver)
    (hInv : donationOwnerValid st) :
    donationOwnerValid (cleanupPreReceiveDonation st receiver) := by
  unfold cleanupPreReceiveDonation
  cases hL : lookupTcb st receiver with
  | none => exact hInv
  | some recvTcb =>
    simp only
    cases hBind : recvTcb.schedContextBinding with
    | unbound => exact hInv
    | bound scId => exact hInv
    | donated scId originalOwner =>
      simp only
      cases hRet : popHeldReplyHead st receiver scId originalOwner with
      | error _ => exact hInv
      | ok st' =>
        simp only
        refine popHeldReplyHead_lift hRet (fun s _ hR => ?_) (fun s _ hK => ?_)
        · obtain ⟨n, hRes, hPop⟩ := returnDonatedSchedContextResolved_ok_decompose hR
          exact returnDonatedSchedContext_preserves_donationOwnerValid st s receiver scId
            originalOwner hObjInv recvTcb (lookupTcb_some_objects st receiver recvTcb hL) hBind
            hUnique hInv n
            (donationReturnOuterValid_of_ok hPop ((hUnowned recvTcb scId originalOwner hL hBind) n hRes).2)
            hPop
        · obtain ⟨n, -, hPop⟩ := keepDonatedSchedContextResolved_ok_decompose hK
          exact keepDonatedSchedContext_preserves_donationOwnerValid hObjInv hInv hPop

/-- IPC de-threading D6: `returnDonatedSchedContext` preserves `donationOwnerUnique`.  The return
only *removes* a donation (the server's `.donated`), so every post-state donation injects backward
to a pre-state donation at the same `tid` with the same `owner` — uniqueness is inherited. -/
theorem returnDonatedSchedContext_preserves_donationOwnerUnique
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : donationOwnerUnique st)
    (newOwner? : Option SeLe4n.ThreadId)
    (hOuter : donationReturnOuterValid st serverTid originalOwner newOwner?)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    donationOwnerUnique st' := by
  -- WS-OD OD3.2: a post-state donation is either a pre-state one at the same key
  -- (`.inl`) or the one the pop **creates** at the rebound thread (`.inr`), which
  -- at the bottom of the stack does not exist.
  have hPull : ∀ (tid : SeLe4n.ThreadId) (tcb : TCB) (scIdx : SeLe4n.SchedContextId)
      (owner : SeLe4n.ThreadId),
      st'.objects[tid.toObjId]? = some (.tcb tcb) → tcb.schedContextBinding = .donated scIdx owner →
      (∃ tcb0, st.objects[tid.toObjId]? = some (.tcb tcb0) ∧
        tcb0.schedContextBinding = .donated scIdx owner) ∨
      (tid = originalOwner ∧ newOwner? = some owner) := by
    intro tid tcb scIdx owner hTcb hB
    have hBack := returnDonatedSchedContext_tcb_schedContextBinding_backward st st' serverTid scId
      originalOwner hObjInv newOwner? h tid.toObjId tcb hTcb
    have hNS : tid.toObjId ≠ serverTid.toObjId := by intro hEq; rw [hBack.1 hEq] at hB; cases hB
    by_cases hO : tid.toObjId = originalOwner.toObjId
    · refine Or.inr ⟨SeLe4n.ThreadId.toObjId_injective tid originalOwner hO, ?_⟩
      have hT := hBack.2.1 hNS hO
      split at hT
      · rw [hT] at hB; cases hB
      cases hN : SeLe4n.ThreadId.linkNorm newOwner? with
      | none => rw [hN, donationReturnBinding_none] at hT; rw [hT] at hB; cases hB
      | some outer =>
        rw [hN, donationReturnBinding_some] at hT
        rw [hT] at hB
        rw [SeLe4n.ThreadId.of_linkNorm_eq_some hN, (SchedContextBinding.donated.inj hB).2]
    · obtain ⟨tcb0, hTcb0, hBind0⟩ := hBack.2.2 hNS hO
      exact Or.inl ⟨tcb0, hTcb0, hBind0.trans hB⟩
  intro tid1 tid2 tcb1 tcb2 scId1 scId2 owner h1 h2 hB1 hB2
  rcases hPull tid1 tcb1 scId1 owner h1 hB1 with ⟨tc1, hP1, hPB1⟩ | ⟨hT1, hN1⟩
  · rcases hPull tid2 tcb2 scId2 owner h2 hB2 with ⟨tc2, hP2, hPB2⟩ | ⟨hT2, hN2⟩
    · exact hInv tid1 tid2 tc1 tc2 scId1 scId2 owner hP1 hP2 hPB1 hPB2
    · exact absurd hPB1 (hOuter.outerUnowned owner hN2 tid1 tc1 scId1 hP1)
  · rcases hPull tid2 tcb2 scId2 owner h2 hB2 with ⟨tc2, hP2, hPB2⟩ | ⟨hT2, _⟩
    · exact absurd hPB2 (hOuter.outerUnowned owner hN1 tid2 tc2 scId2 hP2)
    · rw [hT1, hT2]

/-- IPC de-threading D6: `cleanupPreReceiveDonation` preserves `donationOwnerUnique`. -/
theorem cleanupPreReceiveDonation_preserves_donationOwnerUnique
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hUnowned : cleanupDonationStackValid st receiver)
    (hInv : donationOwnerUnique st) :
    donationOwnerUnique (cleanupPreReceiveDonation st receiver) := by
  unfold cleanupPreReceiveDonation
  cases hL : lookupTcb st receiver with
  | none => exact hInv
  | some recvTcb =>
    simp only
    cases hBind : recvTcb.schedContextBinding with
    | unbound => exact hInv
    | bound scId => exact hInv
    | donated scId originalOwner =>
      simp only
      cases hRet : popHeldReplyHead st receiver scId originalOwner with
      | error _ => exact hInv
      | ok st' =>
        simp only
        refine popHeldReplyHead_lift hRet (fun s _ hR => ?_) (fun s _ hK => ?_)
        · obtain ⟨n, hRes, hPop⟩ := returnDonatedSchedContextResolved_ok_decompose hR
          exact returnDonatedSchedContext_preserves_donationOwnerUnique st s receiver scId
            originalOwner hObjInv hInv n
            (donationReturnOuterValid_of_ok hPop
              ((hUnowned recvTcb scId originalOwner hL hBind) n hRes).2) hPop
        · obtain ⟨n, hRes, hPop⟩ := keepDonatedSchedContextResolved_ok_decompose hK
          exact keepDonatedSchedContext_preserves_donationOwnerUnique hObjInv hInv
            ((hUnowned recvTcb scId originalOwner hL hBind) n hRes).2 hPop

/-- IPC de-threading D2: `cleanupPreReceiveDonation` preserves each TCB's
`(ipcState, replyObject)` pair backward — it is either a no-op (no donated binding) or a
single `returnDonatedSchedContext`, which frames the pair.  Lift of
`returnDonatedSchedContext_tcb_ipcState_replyObject_backward`. -/
theorem cleanupPreReceiveDonation_tcb_ipcState_replyObject_backward
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (tid : SeLe4n.ThreadId) (tcb' : TCB)
    (hTcb' : (cleanupPreReceiveDonation st receiver).objects[tid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧
      tcb.ipcState = tcb'.ipcState ∧ tcb.replyObject = tcb'.replyObject := by
  revert hTcb'
  refine cleanupPreReceiveDonation_elimPops
    (P := fun s => s.objects[tid.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧
        tcb.ipcState = tcb'.ipcState ∧ tcb.replyObject = tcb'.replyObject)
    (fun h => ⟨tcb', h, rfl, rfl⟩) (fun scId o n s h hT => ?_) (fun _ _ _ h hT => ?_)
  · exact returnDonatedSchedContext_tcb_ipcState_replyObject_backward st s receiver scId
      o hObjInv n h tid.toObjId tcb' hT
  · obtain ⟨t, hPre, c, o, rfl⟩ := keepDonatedSchedContext_tcb_rewrite hObjInv h _ tcb' hT
    exact ⟨t, hPre, rfl, rfl⟩

/-- IPC de-threading D3: `returnDonatedSchedContext` preserves each TCB's
`pendingReceiveReply` backward — its three stores rewrite only a `SchedContext`'s
`boundThread` and two TCBs' `schedContextBinding`, never the stash, so each store
frames it (`rfl`).  Mirrors `returnDonatedSchedContext_tcb_ipcState_replyObject_backward`;
feeds the `pendingReceiveReplyWellFormed` freshness transport for the receive-block
path. -/
theorem returnDonatedSchedContext_tcb_pendingReceiveReply_backward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (tid : SeLe4n.ObjId) (tcb' : TCB)
    (hTcb' : st'.objects[tid]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[tid]? = some (.tcb tcb) ∧
      tcb.pendingReceiveReply = tcb'.pendingReceiveReply := by
  -- WS-OD OD3.2: an instance of the shared TCB binding rewrite.
  obtain ⟨tcb, hPre, _, _, rfl⟩ :=
    returnDonatedSchedContext_tcb_rewrite_backward st st' serverTid scId originalOwner
      newOwner? hObjInv h tid tcb' hTcb'
  exact ⟨tcb, hPre, rfl⟩

/-- WS-OD OD3.2 (was IPC de-threading D3): **`returnDonatedSchedContext`'s Reply
frame.**

Before the pop existed this asserted exact preservation, on the reasoning that
the return's three stores wrote a SchedContext and two TCBs and never a Reply.
The pop clears the context's stack head, which *is* a Reply, so the honest
statement is the frame: every Reply survives with at most its stack links reset,
and every other field — `caller` included, which is what the reply-freshness and
stash invariants read — agrees exactly.  Forward direction. -/
theorem returnDonatedSchedContext_reply_frame
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (oid : SeLe4n.ObjId) (r : SeLe4n.Kernel.Reply)
    (hReply : st.objects[oid]? = some (.reply r))
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    ∃ r', st'.objects[oid]? = some (.reply r') ∧ replyStackRewrite r' r :=
  returnDonatedSchedContext_reply_rewrite st st' serverTid scId originalOwner newOwner?
    hObjInv h oid r hReply

/-- IPC de-threading D3: `cleanupPreReceiveDonation` preserves `pendingReceiveReply`
backward (no-op or a single `returnDonatedSchedContext`).  Lift of
`returnDonatedSchedContext_tcb_pendingReceiveReply_backward`. -/
theorem cleanupPreReceiveDonation_tcb_pendingReceiveReply_backward
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (tid : SeLe4n.ThreadId) (tcb' : TCB)
    (hTcb' : (cleanupPreReceiveDonation st receiver).objects[tid.toObjId]? = some (.tcb tcb')) :
    ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧
      tcb.pendingReceiveReply = tcb'.pendingReceiveReply := by
  revert hTcb'
  refine cleanupPreReceiveDonation_elimPops
    (P := fun s => s.objects[tid.toObjId]? = some (.tcb tcb') →
      ∃ tcb, st.objects[tid.toObjId]? = some (.tcb tcb) ∧
        tcb.pendingReceiveReply = tcb'.pendingReceiveReply)
    (fun h => ⟨tcb', h, rfl⟩) (fun scId o n s h hT => ?_) (fun _ _ _ h hT => ?_)
  · exact returnDonatedSchedContext_tcb_pendingReceiveReply_backward st s receiver scId
      o hObjInv n h tid.toObjId tcb' hT
  · obtain ⟨t, hPre, c, o, rfl⟩ := keepDonatedSchedContext_tcb_rewrite hObjInv h _ tcb' hT
    exact ⟨t, hPre, rfl⟩

/-- WS-OD OD3.2 (was IPC de-threading D3): `cleanupPreReceiveDonation`'s Reply
frame — a no-op, or a single `returnDonatedSchedContext`.  Lift of
`returnDonatedSchedContext_reply_frame`. -/
theorem cleanupPreReceiveDonation_reply_frame
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (oid : SeLe4n.ObjId) (r : SeLe4n.Kernel.Reply)
    (hReply : st.objects[oid]? = some (.reply r))
    (hObjInv : st.objects.invExt) :
    ∃ r', (cleanupPreReceiveDonation st receiver).objects[oid]? = some (.reply r') ∧
      replyStackRewrite r' r := by
  refine cleanupPreReceiveDonation_elimPops
    (P := fun s => ∃ r', s.objects[oid]? = some (.reply r') ∧ replyStackRewrite r' r)
    ⟨r, hReply, replyStackRewrite.refl r⟩
    (fun scId o n s h => returnDonatedSchedContext_reply_frame st s receiver scId o
      oid r hReply hObjInv n h) (fun _ _ _ h => ?_)
  exact keepDonatedSchedContext_reply_frame hObjInv h oid r hReply

/-- IPC de-threading D2: `cleanupPreReceiveDonation` **preserves** the third clause of
`replyCallerLinkage`.  Cleanup never alters any TCB's `ipcState` or `replyObject`
(`cleanupPreReceiveDonation_tcb_ipcState_replyObject_backward`), so a `.blockedOnReply`
TCB in the cleaned state maps back to one already carrying a reply.  Frames the receive
no-sender (block) path. -/
theorem cleanupPreReceiveDonation_preserves_blockedOnReplyHasReplyObject
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : blockedOnReplyHasReplyObject st) :
    blockedOnReplyHasReplyObject (cleanupPreReceiveDonation st receiver) := by
  intro tid tcb ep hTcb hBlk
  obtain ⟨tcb0, hTcb0, hIpc, hRepl⟩ :=
    cleanupPreReceiveDonation_tcb_ipcState_replyObject_backward st receiver hObjInv tid tcb hTcb
  obtain ⟨rid, hRid⟩ := hInv tid tcb0 ep hTcb0 (by rw [hIpc]; exact hBlk)
  exact ⟨rid, hRepl ▸ hRid⟩

/-- AI4-A: TCB forward transport through returnDonatedSchedContext for queue fields.
If a TCB exists in the pre-state, there's a TCB in the post-state with the same
wait-queue links, ipcState, and pendingMessage. -/
theorem returnDonatedSchedContext_tcb_queue_forward
    (st st' : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (newOwner? : Option SeLe4n.ThreadId)
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st')
    (tid : SeLe4n.ObjId) (tcb : TCB)
    (hTcb : st.objects[tid]? = some (.tcb tcb)) :
    ∃ tcb', st'.objects[tid]? = some (.tcb tcb') ∧
      tcb'.waitNextCode = tcb.waitNextCode ∧ tcb'.waitPrevCode = tcb.waitPrevCode ∧
      tcb'.ipcState = tcb.ipcState ∧ tcb'.pendingMessage = tcb.pendingMessage := by
  -- WS-OD OD3.2: the forward half of the same shared rewrite.
  obtain ⟨tcb', hPost, _, _, rfl⟩ :=
    returnDonatedSchedContext_tcb_rewrite st st' serverTid scId originalOwner
      hObjInv newOwner? h tid tcb hTcb
  exact ⟨_, hPost, rfl, rfl, rfl, rfl⟩

/-- AI4-A (WS-RR RR3.11, generic in the message property): cleanupPreReceiveDonation
preserves `pendingMessagesSatisfy`.  The family quantifies over TCBs and their
`pendingMessage` field, which is unchanged by returnDonatedSchedContext (only
schedContextBinding is modified) — so the transport never reads the message and
holds for every `P`. -/
theorem cleanupPreReceiveDonation_preserves_pendingMessagesSatisfy
    {P : IpcMessage → Prop}
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : pendingMessagesSatisfy P st) :
    pendingMessagesSatisfy P (cleanupPreReceiveDonation st receiver) := by
  exact cleanupPreReceiveDonation_elimFrame hObjInv hInv
    fun st' hF => by
      intro tid tcb' msg hTcb' hMsg'
      obtain ⟨tcb, hTcb, _, _, _, hMsgEq⟩ :=
        hF.tcb_queue_backward
          tid.toObjId tcb' hTcb'
      rw [← hMsgEq] at hMsg'
      exact hInv tid tcb msg hTcb hMsg'

/-- AI4-A: cleanupPreReceiveDonation preserves allPendingMessagesBounded — the
boundedness instance of the generic in-flight transport above. -/
theorem cleanupPreReceiveDonation_preserves_allPendingMessagesBounded
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : allPendingMessagesBounded st) :
    allPendingMessagesBounded (cleanupPreReceiveDonation st receiver) :=
  cleanupPreReceiveDonation_preserves_pendingMessagesSatisfy st receiver hObjInv hInv

/-- AI4-A: cleanupPreReceiveDonation preserves badgeWellFormed.
The invariant quantifies over notifications and CNodes, neither of which is
modified by returnDonatedSchedContext. -/
theorem cleanupPreReceiveDonation_preserves_badgeWellFormed
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : badgeWellFormed st) :
    badgeWellFormed (cleanupPreReceiveDonation st receiver) := by
  exact cleanupPreReceiveDonation_elimFrame hObjInv hInv
    fun st' hF => by
      constructor
      · -- notificationBadgesWellFormed: notifications are unchanged
        intro oid ntfn badge hNtfn hBadge
        have hNtfnPre := hF.notification_backward oid ntfn hNtfn
        exact hInv.1 oid ntfn badge hNtfnPre hBadge
      · -- capabilityBadgesWellFormed: the step writes TCBs and SchedContexts of
        -- their own kinds, keeping every slot (`kindPreservingWrite.slotCap_back`)
        exact capabilityBadgesWellFormed_of_slotCap_back hInv.2 fun _ _ hO =>
          hF.kpw.slotCap_back hO

/-- AI4-A: cleanupPreReceiveDonation preserves blockedThreadsPendingMessageConsistent.
The invariant quantifies over TCBs checking ipcState and pendingMessage, both
unchanged by returnDonatedSchedContext (only schedContextBinding is modified). -/
theorem cleanupPreReceiveDonation_preserves_blockedThreadsPendingMessageConsistent
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadsPendingMessageConsistent st) :
    blockedThreadsPendingMessageConsistent (cleanupPreReceiveDonation st receiver) := by
  exact cleanupPreReceiveDonation_elimFrame hObjInv hInv
    fun st' hF => by
      intro tid tcb' hTcb'
      obtain ⟨tcb, hTcb, _, _, hIpcEq, hMsgEq⟩ :=
        hF.tcb_queue_backward
          tid.toObjId tcb' hTcb'
      have hPre := hInv tid tcb hTcb
      rw [← hIpcEq, ← hMsgEq]; exact hPre

/-- AI4-A: cleanupPreReceiveDonation preserves ipcStateQueueConsistent.
The invariant quantifies over TCBs (checking ipcState) and requires endpoint
existence. Both TCB ipcState and endpoint objects are unchanged. -/
theorem cleanupPreReceiveDonation_preserves_ipcStateQueueConsistent
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : ipcStateQueueConsistent st) :
    ipcStateQueueConsistent (cleanupPreReceiveDonation st receiver) := by
  exact cleanupPreReceiveDonation_elimFrame hObjInv hInv
    fun st' hF => by
      intro tid tcb' hTcb'
      obtain ⟨tcb, hTcb, _, _, hIpcEq, _⟩ :=
        hF.tcb_queue_backward
          tid.toObjId tcb' hTcb'
      have hPre := hInv tid tcb hTcb
      rw [← hIpcEq]
      -- For each blocking ipcState case, transport the endpoint existence forward
      cases hIpc : tcb.ipcState with
      | blockedOnSend epId =>
        simp only [hIpc] at hPre
        obtain ⟨ep, hEp⟩ := hPre
        exact ⟨ep, hF.endpoint_forward epId ep hEp⟩
      | blockedOnReceive epId =>
        simp only [hIpc] at hPre
        obtain ⟨ep, hEp⟩ := hPre
        exact ⟨ep, hF.endpoint_forward epId ep hEp⟩
      | blockedOnCall epId =>
        simp only [hIpc] at hPre
        obtain ⟨ep, hEp⟩ := hPre
        exact ⟨ep, hF.endpoint_forward epId ep hEp⟩
      | _ => trivial

-- ============================================================================
-- AK1-A (I-H01): Unreachability of the error branch — non-donated path
-- ============================================================================
--
-- The `Checked` variant's `.error` arm is unreachable when the receiver is
-- not currently holding a donated SchedContext. This is the common case:
-- the cleanup path only does real work if the receiver has a stale donated
-- binding from an unanswered call, which is an abnormal flow. For the
-- `.unbound` / `.bound _` paths, the Checked variant returns `.ok st`
-- unconditionally and so never errors.
--
-- The full unreachability proof on the donated path requires threading
-- `donationOwnerValid` (which guarantees SchedContext + owner TCB presence)
-- together with typed-ID disjointness + reserved-ID absence invariants. This
-- is a separate proof obligation tracked in the AK1-J batch and discharged
-- incrementally as the donation invariant suite evolves. For this phase, the
-- code-level error propagation is the primary deliverable; the donated-path
-- unreachability is a proof-engineering refinement that does not affect
-- operational correctness (the fail-closed behavior is preserved in either
-- case).

/-- AK1-A (I-H01): `cleanupPreReceiveDonationChecked` never errors when the
    receiver's binding is `.unbound` or `.bound _` (the common paths). The
    donated-path case is handled by the broader invariant chain. -/
theorem cleanupPreReceiveDonationChecked_ok_of_non_donated
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hNonDonated : ∀ recvTcb, lookupTcb st receiver = some recvTcb →
      ∀ scId owner, recvTcb.schedContextBinding ≠ .donated scId owner) :
    ∃ st', cleanupPreReceiveDonationChecked st receiver = .ok st' := by
  unfold cleanupPreReceiveDonationChecked
  cases hLk : lookupTcb st receiver with
  | none => exact ⟨st, rfl⟩
  | some recvTcb =>
    show ∃ st', (match recvTcb.schedContextBinding with
      | .donated scId owner => popHeldReplyHead st receiver scId owner
      | _ => .ok st) = .ok st'
    cases hBind : recvTcb.schedContextBinding with
    | unbound => exact ⟨st, rfl⟩
    | bound _ => exact ⟨st, rfl⟩
    | donated scId owner =>
      exact absurd hBind (hNonDonated recvTcb hLk scId owner)

/-- AK1-A (I-H01): Self-donation is precluded by `donationOwnerValid`.
    A receiver with `.donated scId owner` binding cannot have `owner = receiver`
    because `donationOwnerValid` requires the owner's TCB to hold no
    loan, which is incompatible with `.donated`. -/
theorem donationOwnerValid_excludes_self_donation
    (st : SystemState) (receiver : SeLe4n.ThreadId) (recvTcb : TCB)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (hDOV : donationOwnerValid st)
    (hRecvObj : st.objects[receiver.toObjId]? = some (.tcb recvTcb))
    (hBind : recvTcb.schedContextBinding = .donated scId owner) :
    owner ≠ receiver := by
  intro hEq
  -- Apply donationOwnerValid at the (receiver, recvTcb, scId, owner) witness.
  obtain ⟨_, ownerTcb, hOwnerObj, hOwnerBind, _⟩ :=
    hDOV receiver recvTcb scId owner hRecvObj hBind
  -- Rewrite owner = receiver so owner.toObjId = receiver.toObjId.
  rw [hEq] at hOwnerObj
  -- Both lookups at receiver.toObjId give some TCB; they must coincide.
  have hSameObj : some (KernelObject.tcb recvTcb) = some (KernelObject.tcb ownerTcb) :=
    hRecvObj.symm.trans hOwnerObj
  have hTcbEq : recvTcb = ownerTcb := by
    have := Option.some.inj hSameObj
    exact KernelObject.tcb.inj this
  -- recvTcb's binding is `.donated scId owner`, ownerTcb's is `.bound scId`.
  rw [hTcbEq] at hBind
  rw [hBind] at hOwnerBind
  cases hOwnerBind

/-- AK1-A (I-H01): Type-disjointness — `SchedContext` at scId cannot alias
    any TCB object. If `donationOwnerValid` yields a SchedContext at scId
    and a TCB at tid, then `scId.toObjId ≠ tid.toObjId` (different
    `KernelObject` constructors at the same ObjId would contradict
    `Option.some.inj`). Used by `returnDonatedSchedContext_ok_under_invariants`
    to thread TCB lookups through the SchedContext store. -/
theorem schedContext_ne_tcb_at_objId
    (st : SystemState) (scId : SeLe4n.SchedContextId) (tid : SeLe4n.ThreadId)
    (sc : SchedContext) (tcb : TCB)
    (hSc : st.objects[scId.toObjId]? = some (.schedContext sc))
    (hTcb : st.objects[tid.toObjId]? = some (.tcb tcb)) :
    scId.toObjId ≠ tid.toObjId := by
  intro heq
  rw [heq] at hSc
  rw [hSc] at hTcb
  cases hTcb

-- ============================================================================
-- WS-HP HP2.3 — why the policy flip may not precede the trigger flip
-- ============================================================================
--
-- `severAtCut_pop_leaves_no_head` lived here from `v0.35.36` to `v0.35.44`.  It
-- said that at a **severed** cut the pop leaves the context heading nothing --
-- the frames below the cut having left the stack -- which is what let this
-- kernel decide the pop from the recorded server's `.donated` binding: a frame
-- headed a context exactly while that server still held the donation.  Its first
-- conjunct was `cancelledMiddleCallerPolicy = .severAtCut`, so **HP6.8 deleted
-- it rather than restating it**: a theorem whose conclusion has become false can
-- only be retired, and restating it at the new policy would have been a
-- different proposition wearing the same name.
--
-- The ordering it enforced was respected.  HP4 (`v0.35.38`) and HP5
-- (`v0.35.39`) moved the reply and cancellation triggers onto the answered
-- frame's own `.head` link, and only then did HP6.8 (`v0.35.45`) write
-- `cancelledMiddleCallerPolicy := .spliceOutTheCut`.  What survives, and is now
-- reachable rather than hypothetical, is the pair that names the state the
-- splice creates and the old trigger could not serve:
-- the orphan-head pair in `IPC/CrossCore/EndpointReplyDispatchInvariant.lean`.
-- Those are what let **HP7** (`v0.35.46`) delete the coherence predicate, and HP7
-- then deleted them too: the first negated the predicate and so could not outlive
-- it, and the second named the binding-driven resolver no footprint reads any
-- more.  Their content is an executed witness now —
-- `tests/SmpCrossCoreReplySuite.lean` builds the orphan head and computes both
-- readings on it.  This comment stays rather than the deletions being silent: a
-- reader arriving at a citation of a retired name needs to find out what replaced
-- it.

/-- AK1-A (I-H01): `returnDonatedSchedContext` succeeds under
    `donationOwnerValid` combined with non-reservation of the participant
    thread IDs and the pop's head validation.  This is the structural
    unreachability proof for the internal error branches in
    `returnDonatedSchedContext`:

    (1) Missing SchedContext at `scId.toObjId` — excluded by
        `donationOwnerValid`'s SchedContext witness.
    (2) The `boundThread` guard — excluded by the same witness's
        "the donated SchedContext is bound to the server" clause.
    (3) WS-OD OD3.2: the **head validation** — excluded by
        `donationHeadResolves`, which `donationChainWellFormed` establishes
        (`donationHeadResolves_of_chainWellFormed`) and which any step writing no
        chain object carries (`donationHeadResolves_of_frame`).  This arm has no
        pre-OD3 counterpart: it is the guard the pop added, and it is a
        hypothesis rather than a derived fact because a scheduling context whose
        stack head dangles is exactly what the chain invariant forbids and
        nothing weaker rules out.
    (4) The **head clear** — excluded by the same hypothesis, since the head the
        guard resolved is still a Reply after the SchedContext store, which
        lands on a different key.
    (5) Missing owner TCB (`lookupTcb`) — excluded by the owner TCB witness +
        SchedContext/TCB type-disjointness + owner non-reservation.
    (6) Missing server TCB (`lookupTcb`) — excluded by the receiver TCB witness
        + the chain of stores preserving TCB existence at distinct ObjIds +
        receiver non-reservation.

    All four `storeObject` calls are unconditional `.ok` (see
    `Model/State.lean`). -/
theorem returnDonatedSchedContext_ok_of_boundAndRecipient
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (recvTcb : TCB) (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (sc : SeLe4n.Kernel.SchedContext) (ownerTcb : TCB)
    (hObjInv : st.objects.invExt)
    (hHeadRes : donationHeadResolves st scId)
    (hLk : lookupTcb st receiver = some recvTcb)
    -- The context this pop hands back, and the thread it is bound to.  Under the
    -- HEAD-driven trigger both fall straight out of `replyFrameHeadHolder?`; under
    -- the binding-driven one they come from `donationOwnerValid`.
    (hScObj : st.objects[scId.toObjId]? = some (.schedContext sc))
    (hScBound : sc.boundThread = some receiver)
    -- The recipient, and the fact HP4.6's guard asks of it.
    (hOwnerObj : st.objects[owner.toObjId]? = some (.tcb ownerTcb))
    (hOwnerUnbound : ownerTcb.schedContextBinding = .unbound)
    (hOwnerNeRecv : owner ≠ receiver)
    (hRecvNotRes : ¬receiver.isReserved = true)
    (hOwnerNotRes : ¬owner.isReserved = true)
    (newOwner? : Option SeLe4n.ThreadId)
    -- WS-OD OD4.4: the pop refuses an outer caller it cannot validate, so a claim
    -- that it *succeeds* has to say the outer caller is acceptable.  At the bottom
    -- of the reply stack this is `rfl` (`outerCallerAcceptable_none`), which is
    -- every call site in the tree today; one level up it is a decidable check on
    -- the pre-state rather than the four-clause obligation consumers used to carry.
    (hOuterOk : outerCallerAcceptable st receiver owner newOwner? = true) :
    ∃ st', returnDonatedSchedContext st receiver scId owner newOwner? = .ok st' := by
  have hRecvObj : st.objects[receiver.toObjId]? = some (.tcb recvTcb) :=
    lookupTcb_some_objects st receiver recvTcb hLk
  -- Type-disjointness of SchedContext vs TCB objIds.
  have hScNeOwner : scId.toObjId ≠ owner.toObjId :=
    schedContext_ne_tcb_at_objId st scId owner sc ownerTcb hScObj hOwnerObj
  have hScNeRecv : scId.toObjId ≠ receiver.toObjId :=
    schedContext_ne_tcb_at_objId st scId receiver sc recvTcb hScObj hRecvObj
  have hOwnerObjIdNeRecv : owner.toObjId ≠ receiver.toObjId := by
    intro heq; exact hOwnerNeRecv (SeLe4n.ThreadId.toObjId_injective _ _ heq)
  -- WS-OD OD3.2: the pop's head validation, and the Reply it resolved.
  obtain ⟨head?, hHead, hBelow⟩ := hHeadRes sc hScObj
  unfold returnDonatedSchedContext SystemState.getSchedContext?
  rw [hScObj]
  simp only
  -- WS-RR RR2.8: the `sc.boundThread = some serverTid` guard is a
  -- structurally-unreachable error arm, discharged by the same
  -- `donationOwnerValid` witness that discharges the others — it is exactly
  -- that invariant's "the donated SchedContext is bound to the server" clause.
  rw [ite_eq_right (by simp [hScBound])]
  -- WS-OD OD4.4: ...and then the outer-caller guard, discharged from the
  -- hypothesis — the pop refuses an outer caller it cannot validate, so a claim
  -- that it succeeds owes that fact.  The order is the operation's own.
  rw [ite_eq_right (by simp [hOuterOk])]
  -- **WS-HP HP4.6**: ...and then the recipient guard, discharged from the same
  -- `donationOwnerValid` witness: a donation's owner is `.unbound`, which is
  -- exactly what the guard asks.  That is why the guard costs nothing on any
  -- path that resolves its recipient from a binding.
  rw [ite_eq_right (by
    have hLkOwner : lookupTcb st owner = some ownerTcb := by
      unfold lookupTcb SystemState.getTcb?
      rw [Bool.eq_false_iff.mpr hOwnerNotRes]
      simp only [Bool.false_eq_true, ite_false]
      rw [hOwnerObj]
    simp [donationRecipientAcceptable_eq_of_some st owner ownerTcb hLkOwner, hOwnerUnbound])]
  rw [hHead]
  simp only
  -- **WS-RR RR8**: the record the store receives is `donationReturnSchedContext`
  -- -- the priority mirror included, since it is one definition rather than a literal this proof has to reproduce.
  generalize hS1 : storeObject scId.toObjId
      (.schedContext (donationReturnSchedContext sc owner
        (head?.bind (fun p => p.2.prev)))) st = result1
  match result1, hS1 with
  | .ok pair1, hS1 =>
    have hInv1 : pair1.2.objects.invExt :=
      storeObject_preserves_objects_invExt st pair1.2 scId.toObjId _ hObjInv hS1
    -- WS-OD OD3.2 / `v0.35.4`: the head pop.  The head Reply the guard resolved
    -- and the frame below it are both at keys the SchedContext store did not
    -- touch, so they are still Replies here — the two objects the pop writes.
    obtain ⟨s2, hClear⟩ : ∃ s2, storeDonationHeadPop scId head? pair1.2 = .ok s2 := by
      refine storeDonationHeadPop_ok_of_reply scId pair1.2 head? hInv1 ?_ ?_
      · intro rid r hPr
        obtain ⟨hObjR, _⟩ := donationHeadOf?_ok_resolves st scId sc rid r (by rw [hHead, hPr])
        have hNeSc : rid.toObjId ≠ scId.toObjId := by
          intro hEq; rw [hEq, hScObj] at hObjR; cases hObjR
        rw [storeObject_objects_ne st pair1.2 scId.toObjId rid.toObjId _ hNeSc hObjInv hS1]
        exact hObjR
      · intro rid r below hPr hPrev
        obtain ⟨b, hB⟩ := hBelow rid r below hPr hPrev
        have hNeSc : below.toObjId ≠ scId.toObjId := by
          intro hEq; rw [hEq, hScObj] at hB; cases hB
        refine ⟨b, ?_⟩
        rw [storeObject_objects_ne st pair1.2 scId.toObjId below.toObjId _ hNeSc hObjInv hS1]
        exact hB
    simp only
    rw [hClear]
    simp only
    have hInv2 : s2.objects.invExt := storeDonationHeadPop_preserves_objects_invExt hInv1 hClear
    have hOwnerObj2 : s2.objects[owner.toObjId]? = some (.tcb ownerTcb) :=
      storeDonationHeadPop_tcb_eq hInv1 hClear owner.toObjId ownerTcb (by
        rw [storeObject_objects_ne st pair1.2 scId.toObjId owner.toObjId _ hScNeOwner.symm
          hObjInv hS1]
        exact hOwnerObj)
    have hRecvObj2 : s2.objects[receiver.toObjId]? = some (.tcb recvTcb) :=
      storeDonationHeadPop_tcb_eq hInv1 hClear receiver.toObjId recvTcb (by
        rw [storeObject_objects_ne st pair1.2 scId.toObjId receiver.toObjId _ hScNeRecv.symm
          hObjInv hS1]
        exact hRecvObj)
    have hOwnerNotResEq : owner.isReserved = false := Bool.eq_false_iff.mpr hOwnerNotRes
    have hLkOwner2 : lookupTcb s2 owner = some ownerTcb := by
      unfold lookupTcb SystemState.getTcb?
      rw [hOwnerNotResEq]
      simp only [Bool.false_eq_true, ite_false]
      rw [hOwnerObj2]
    simp only [hLkOwner2]
    generalize hS3 : storeObject owner.toObjId
        (.tcb { ownerTcb with scBindingScCode := SeLe4n.Kernel.SchedContextBinding.scCode (donationReturnBinding scId newOwner?), scBindingOwnerCode := SeLe4n.Kernel.SchedContextBinding.ownerCode (donationReturnBinding scId newOwner?) }) s2
          = result3
    match result3, hS3 with
    | .ok pair3, hS3 =>
      have hInv3 : pair3.2.objects.invExt :=
        storeObject_preserves_objects_invExt s2 pair3.2 owner.toObjId _ hInv2 hS3
      have hRecvObj3 : pair3.2.objects[receiver.toObjId]? = some (.tcb recvTcb) := by
        rw [storeObject_objects_ne s2 pair3.2 owner.toObjId receiver.toObjId _
          hOwnerObjIdNeRecv.symm hInv2 hS3]
        exact hRecvObj2
      have hRecvNotResEq : receiver.isReserved = false := Bool.eq_false_iff.mpr hRecvNotRes
      have hLkRecv3 : lookupTcb pair3.2 receiver = some recvTcb := by
        unfold lookupTcb SystemState.getTcb?
        rw [hRecvNotResEq]
        simp only [Bool.false_eq_true, ite_false]
        rw [hRecvObj3]
      simp only [hLkRecv3]
      generalize hS4 : storeObject receiver.toObjId
          (.tcb { recvTcb with scBindingScCode := 0, scBindingOwnerCode := 0 }) pair3.2 = result4
      match result4, hS4 with
      | .ok pair4, hS4 =>
        simp only
        exact ⟨_, rfl⟩

/-- **The held pop succeeds** where the context is bound to the holder, the
holder's own binding names it, its head resolves and the outer caller passes:
its two stores write no thread, so the holder it reads after them is the one it
read before, and every check it makes passes. -/
theorem keepDonatedSchedContext_ok_of_holderBinding {st : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {sc : SchedContext} {ht : TCB}
    {newOwner? : Option SeLe4n.ThreadId}
    (hObjInv : st.objects.invExt) (hHeadRes : donationHeadResolves st scId)
    (hLk : lookupTcb st holder = some ht)
    (hG : ht.schedContextBinding.scId? = some scId)
    (hScObj : st.objects[scId.toObjId]? = some (.schedContext sc))
    (hB : sc.boundThread = some holder)
    (hOut : outerCallerAcceptable st holder holder (heldPopOuter? st holder newOwner?) = true) :
    ∃ st', keepDonatedSchedContext st holder scId newOwner? = .ok st' := by
  obtain ⟨head?, hHead, hBelow⟩ := hHeadRes sc hScObj
  obtain ⟨s1, hS1⟩ := storeObject_isOk st scId.toObjId
    (.schedContext (donationSeverSchedContext sc (head?.bind (fun p => p.2.prev))))
  have hInv1 : s1.objects.invExt := storeObject_preserves_objects_invExt st s1 _ _ hObjInv hS1
  obtain ⟨s2, hS2⟩ : ∃ s2, storeDonationHeadPop scId head? s1 = .ok s2 := by
    refine storeDonationHeadPop_ok_of_reply scId s1 head? hInv1 ?_ ?_
    · intro rid r hPr
      obtain ⟨hObjR, _⟩ := donationHeadOf?_ok_resolves st scId sc rid r (by rw [hHead, hPr])
      have hNeSc : rid.toObjId ≠ scId.toObjId := by
        intro hEq; rw [hEq, hScObj] at hObjR; cases hObjR
      rw [storeObject_objects_ne st s1 scId.toObjId rid.toObjId _ hNeSc hObjInv hS1]
      exact hObjR
    · intro rid r below hPr hPrev
      obtain ⟨b, hBl⟩ := hBelow rid r below hPr hPrev
      have hNeSc : below.toObjId ≠ scId.toObjId := by
        intro hEq; rw [hEq, hScObj] at hBl; cases hBl
      refine ⟨b, ?_⟩
      rw [storeObject_objects_ne st s1 scId.toObjId below.toObjId _ hNeSc hObjInv hS1]
      exact hBl
  have hHtObj := lookupTcb_some_objects st holder ht hLk
  have hScNe : scId.toObjId ≠ holder.toObjId :=
    schedContext_ne_tcb_at_objId st scId holder sc ht hScObj hHtObj
  have hHt2 : s2.objects[holder.toObjId]? = some (.tcb ht) :=
    storeDonationHeadPop_tcb_eq hInv1 hS2 holder.toObjId ht (by
      rw [storeObject_objects_ne st s1 scId.toObjId holder.toObjId _ hScNe.symm hObjInv hS1]
      exact hHtObj)
  have hL2 : lookupTcb s2 holder = some ht := by
    unfold lookupTcb SystemState.getTcb?
    rw [Bool.eq_false_iff.mpr (lookupTcb_some_not_reserved st holder ht hLk)]
    simp only [Bool.false_eq_true, ite_false]
    rw [hHt2]
  obtain ⟨st', hS3⟩ := storeObject_isOk s2 holder.toObjId (.tcb { ht with
    scBindingScCode := SchedContextBinding.scCode
      (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)),
    scBindingOwnerCode := SchedContextBinding.ownerCode
      (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)) })
  have hSc' : st.getSchedContext? scId = some sc :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hScObj
  refine ⟨st', ?_⟩
  unfold keepDonatedSchedContext
  simp only [hSc', hB, hOut, hHead, hS1, hS2, hL2, hG, bne_self_eq_false, Bool.not_true,
    Bool.false_eq_true, ite_false]
  rw [hS3]

/-- **A held pop that commits succeeds**: `keptPopCommits` answered every check
the resolved held pop makes, on the state it runs on — the resolver's success
gives the head, and the holder read after the two stores is the pre-state's
(`keepDonatedSchedContext_ok_of_holderBinding`). -/
theorem keepDonatedSchedContextResolved_ok_of_commits {st : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} (hObjInv : st.objects.invExt)
    (h : keptPopCommits st holder scId = true) :
    ∃ st', keepDonatedSchedContextResolved st holder scId = .ok st' := by
  unfold keptPopCommits at h
  cases hRes : replyStackOuterCaller? st scId with
  | error e => rw [hRes] at h; cases h
  | ok n =>
    rw [hRes] at h
    simp only at h
    cases hSc : st.getSchedContext? scId with
    | none => rw [hSc] at h; cases h
    | some sc =>
      rw [hSc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hB, hOut⟩, hHt⟩ := h
      cases hLk : lookupTcb st holder with
      | none => rw [hLk] at hHt; cases hHt
      | some ht =>
        rw [hLk] at hHt
        have hScObj := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
        have hHeadRes : donationHeadResolves st scId :=
          donationHeadResolves_of_outerCallerResolves st scId (fun _ _ => ⟨n, hRes⟩)
        obtain ⟨st', hOk⟩ := keepDonatedSchedContext_ok_of_holderBinding hObjInv hHeadRes hLk
          hHt hScObj hB hOut
        exact ⟨st', by rw [keepDonatedSchedContextResolved_of_resolved hRes]; exact hOk⟩

/-- **A held-head pop that commits succeeds**, on either arm
(`returnDonatedSchedContextResolved_ok_of_commits`,
`keepDonatedSchedContextResolved_ok_of_commits`). -/
theorem popHeldReplyHead_ok_of_commits {st : SystemState} {holder : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {recipient : SeLe4n.ThreadId} (hObjInv : st.objects.invExt)
    (h : heldPopCommits st holder scId recipient = true) :
    ∃ st', popHeldReplyHead st holder scId recipient = .ok st' := by
  cases hA : donationRecipientAcceptable st recipient with
  | true =>
    rw [heldPopCommits_of_acceptable hA] at h
    rw [popHeldReplyHead_of_acceptable hA]
    exact returnDonatedSchedContextResolved_ok_of_commits hObjInv h
  | false =>
    rw [heldPopCommits_of_not_acceptable hA] at h
    rw [popHeldReplyHead_of_not_acceptable hA]
    exact keepDonatedSchedContextResolved_ok_of_commits hObjInv h

/-- **The pop succeeds, from a `.donated` binding** — the instance of
`returnDonatedSchedContext_ok_of_boundAndRecipient` at the BINDING-driven reading.

Every fact the general form takes is a consequence of `donationOwnerValid` applied
to the binding: the context is bound to the thread holding the donation, the
recorded owner is a stored `.unbound` TCB, and the two are distinct because a
thread cannot donate to itself
(`donationOwnerValid_excludes_self_donation`).

**WS-HP HP5.2 split this from the general form rather than adding a second proof.**
The cancellation reclaim's trigger is head-driven since HP5.1, so it holds
`sc.boundThread = some holder` directly and no binding at all — and the binding is
what this shape derives the same four facts *from*.  Deriving them twice would be
one question with two answers; deriving them once and instantiating twice is what
lets the head-driven caller supply the two facts it has from the trigger and the
recipient's `.unbound` from wherever it can — which for
`returnDonationToCancelledCaller_no_donation_to_victim` is the residual binding the
refused branch puts in its hands, so no hypothesis beyond the re-keyed coherence fact
is needed at all. -/
theorem returnDonatedSchedContext_ok_under_invariants
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (recvTcb : TCB) (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hDOV : donationOwnerValid st)
    (hHeadRes : donationHeadResolves st scId)
    (hLk : lookupTcb st receiver = some recvTcb)
    (hBind : recvTcb.schedContextBinding = .donated scId owner)
    (hRecvNotRes : ¬receiver.isReserved = true)
    (hOwnerNotRes : ¬owner.isReserved = true)
    (hAcc : donationRecipientAcceptable st owner = true)
    (newOwner? : Option SeLe4n.ThreadId)
    (hOuterOk : outerCallerAcceptable st receiver owner newOwner? = true) :
    ∃ st', returnDonatedSchedContext st receiver scId owner newOwner? = .ok st' := by
  have hRecvObj : st.objects[receiver.toObjId]? = some (.tcb recvTcb) :=
    lookupTcb_some_objects st receiver recvTcb hLk
  obtain ⟨⟨sc, hScObj, hScBound⟩, ownerTcb, hOwnerObj, -, _⟩ :=
    hDOV receiver recvTcb scId owner hRecvObj hBind
  -- The owner holds no loan (`donationOwnerValid`); that it holds no context at
  -- all is the router's own test (`donationRecipientAcceptable`).
  have hOwnerUnbound : ownerTcb.schedContextBinding = .unbound := by
    have hL : lookupTcb st owner = some ownerTcb := by
      unfold lookupTcb; rw [ite_eq_right (by simpa using hOwnerNotRes)]
      exact (SystemState.getTcb?_eq_some_iff _ _ _).mpr hOwnerObj
    rw [donationRecipientAcceptable_eq_of_some st owner ownerTcb hL] at hAcc
    revert hAcc; cases ownerTcb.schedContextBinding <;> simp [BEq.beq]
  exact returnDonatedSchedContext_ok_of_boundAndRecipient st receiver recvTcb scId owner
    sc ownerTcb hObjInv hHeadRes hLk hScObj hScBound hOwnerObj hOwnerUnbound
    (donationOwnerValid_excludes_self_donation st receiver recvTcb scId owner
      hDOV hRecvObj hBind)
    hRecvNotRes hOwnerNotRes newOwner? hOuterOk

/-- AK1-A (I-H01): `cleanupPreReceiveDonationChecked` never errors under
    `ipcInvariantFull` combined with non-reservation of the participant
    thread IDs.

    This is the formal discharge of the "unreachable under invariants" claim
    cited at the `cleanupPreReceiveDonationChecked` call site in
    `endpointReceiveDual` (`IPC/DualQueue/Transport.lean`). The lemma
    dispatches by receiver binding:

    - `none` / `.unbound` / `.bound _`: structurally `.ok st` (discharged
      by unfolding the Checked function).
    - `.donated scId owner`: the operation invokes seL4-MCS's `reply_pop`
      (`popHeldReplyHead`): the held pop where the owner holds a context of
      its own (`keepDonatedSchedContext_ok_of_holderBinding`), and otherwise
      `returnDonatedSchedContext`, which under `donationOwnerValid` +
      non-reservation is fully machine-verified by
      `returnDonatedSchedContext_ok_under_invariants` above (four sequential
      object writes + two `lookupTcb` steps threaded via SchedContext/TCB
      type-disjointness — `schedContext_ne_tcb_at_objId` — and
      `donationOwnerValid_excludes_self_donation`; WS-OD OD3.2 added the
      reply-stack head clear and the head validation it needs).

    The only remaining hypotheses are `hObjInv` (witness that
    `st.objects.invExt` holds — already a cross-subsystem invariant),
    `hInv` (the full IPC invariant from which `donationOwnerValid` is
    extracted via `.2.2.2.2.2.2.2.2.2.2.2.1`), and non-reservation of the
    participant thread IDs, which is enforced kernel-wide by the retype
    pipeline (the carve, `untypedRetypeObject`, rejects
    sentinel/reserved IDs). All production call paths satisfy these
    preconditions. -/
theorem cleanupPreReceiveDonationChecked_never_errors_under_ipcInvariantFull
    (st : SystemState) (receiver : SeLe4n.ThreadId)
    (hObjInv : st.objects.invExt)
    (hInv : ipcInvariantFull st)
    (hChain : donationChainWellFormed st)
    (hStack : cleanupDonationStackValid st receiver)
    (hRecvNotRes : ¬receiver.isReserved = true)
    (hOwnerNotRes : ∀ recvTcb scId owner,
      lookupTcb st receiver = some recvTcb →
      recvTcb.schedContextBinding = .donated scId owner →
      ¬owner.isReserved = true) :
    ∃ st', cleanupPreReceiveDonationChecked st receiver = .ok st' := by
  -- AN3-B.2: Named projection replaces the legacy `.2.2.2.2.2.2.2.2.2.2.2.1`
  -- deep tuple chain.  `hInv.donationOwnerValid` dispatches through the
  -- `ipcInvariantFull.donationOwnerValid` simp projection.  The arity of
  -- `ipcInvariantFull` has grown over time (AG1-C added `uniqueWaiters` as
  -- the 15th conjunct; AJ1-B added `blockedOnReplyHasTarget` as the 16th),
  -- so this migration insulates the theorem from any further arity changes.
  have hDOV : donationOwnerValid st := hInv.donationOwnerValid
  unfold cleanupPreReceiveDonationChecked
  cases hLk : lookupTcb st receiver with
  | none => exact ⟨st, rfl⟩
  | some recvTcb =>
    show ∃ st', (match recvTcb.schedContextBinding with
      | .donated scId owner => popHeldReplyHead st receiver scId owner
      | _ => .ok st) = .ok st'
    cases hBind : recvTcb.schedContextBinding with
    | unbound => exact ⟨st, rfl⟩
    | bound _ => exact ⟨st, rfl⟩
    | donated scId owner =>
      -- Derive donated-path success from donationOwnerValid + non-reservation.
      -- WS-OD OD3.2: the pop's head validation comes from the chain invariant,
      -- which is what says a context's stack head resolves to a Reply donating
      -- that context.  It is a conjunct of `ipcReachable` rather than of
      -- `ipcInvariantFull`, so it is stated here rather than projected.
      -- WS-OD OD4.4: the resolved return succeeds when *both* halves do — the
      -- resolver, which the chain invariant makes total
      -- (`replyStackOuterCallerResolves_of_chainWellFormed`), and the pop at the
      -- answer it gives, whose outer-caller guard is the first clause of the
      -- stack obligation.  Reading the resolver's `.error` as an empty stack
      -- here would be the conflation `replyStackOuterCaller?`'s docstring
      -- forbids, so it is ruled out rather than absorbed.
      obtain ⟨scObj, hScObj⟩ : ∃ sc, st.getSchedContext? scId = some sc := by
        obtain ⟨⟨sc, hSc, _⟩, _⟩ := hDOV receiver recvTcb scId owner
          (lookupTcb_some_objects st receiver recvTcb hLk) hBind
        exact ⟨sc, (SystemState.getSchedContext?_eq_some_iff st scId sc).mpr hSc⟩
      obtain ⟨newOwner?, hRes⟩ :=
        replyStackOuterCallerResolves_of_chainWellFormed st scId hChain scObj
          ((SystemState.getSchedContext?_eq_some_iff st scId scObj).mp hScObj)
      -- seL4-MCS `reply_pop`: the context goes back to the owner where it holds
      -- none (the donation return), and stays with the receiver, its head popped,
      -- where the owner holds one of its own (the held pop).
      have hOuter := (hStack recvTcb scId owner hLk hBind) newOwner? hRes
      show ∃ st', popHeldReplyHead st receiver scId owner = .ok st'
      cases hAcc : donationRecipientAcceptable st owner with
      | true =>
        rw [popHeldReplyHead_of_acceptable hAcc, returnDonatedSchedContextResolved_of_resolved hRes]
        exact returnDonatedSchedContext_ok_under_invariants
          st receiver recvTcb scId owner hObjInv hDOV
          (donationHeadResolves_of_chainWellFormed st scId hChain) hLk hBind hRecvNotRes
          (hOwnerNotRes recvTcb scId owner hLk hBind) hAcc newOwner? hOuter.1
      | false =>
        rw [popHeldReplyHead_of_not_acceptable hAcc, keepDonatedSchedContextResolved_of_resolved hRes]
        obtain ⟨⟨sc, hSc, hScB⟩, _⟩ := hDOV receiver recvTcb scId owner
          (lookupTcb_some_objects st receiver recvTcb hLk) hBind
        exact keepDonatedSchedContext_ok_of_holderBinding hObjInv
          (donationHeadResolves_of_chainWellFormed st scId hChain) hLk
          (by rw [hBind]; rfl) hSc hScB
          (by rw [heldPopOuter?_of_donated (lookupTcb_some_objects st receiver recvTcb hLk) hBind]
              exact outerCallerAcceptable_self_of hOuter.1)

/-- Local helper: `getTcb?` is `none` for every thread on the default
state (the object store is empty). -/
theorem default_getTcb?_none (tid : SeLe4n.ThreadId) :
    (default : SystemState).getTcb? tid = none := by
  unfold SystemState.getTcb?
  rw [SystemState.default_objects_getElem?]

end SeLe4n.Kernel
