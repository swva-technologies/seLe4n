-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.API
import SeLe4n.Kernel.Scheduler.Operations.PerCoreScheduleFrames
import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace
import SeLe4n.Kernel.IPC.CrossCore.SignalBoundInPlace
import SeLe4n.Kernel.IPC.Operations.DonationRefusal
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallHandoff

/-!
# The checked syscall entry, refusing in the state it was refused in

WS-ZA ZA1.3.  `Platform.FFI.syscallDispatchFromAbi` answers a refused syscall
from the state the syscall was handed (the cap-fault delivery and the refusal
record).  Against `Kernel`, which drops the state on `.error`, that means
keeping the state alive across the whole dispatch, so every table the syscall
writes is shared and copied whole.  This module gives the signal, the wait and
the yield dispatches a `RefusalCarrying` form proven equal to
`RefusalCarrying.ofKernel` of the specification: their refusals carry exactly
the state they were handed, so the caller reads that state off the refusal.
`RefusalCarryingEndpoint` does the same for the endpoint syscalls, and
`RefusalCarryingEntry` routes the entry to them (`syscallEntryCheckedR_agrees`).

A path refuses in the state it was handed without keeping it only when it
checks everything before its first write.  The notification signal does, on
a call with no overflow words: its refusals all come before the store, and the
cross-core signal itself answers a refusal with the state it was handed
(`notificationSignalBoundOnCore_error_state`).  A syscall that does not takes
`RefusalCarrying.ofKernel` of the specification, which keeps the state as
before.
-/

namespace SeLe4n.Model

variable {α : Type}

/-- WS-SX SX4: `k` with the state `report` makes of the state it was handed
attached to each refusal: `ofKernel` when `report` is the identity
(`ofKernelReporting_id`).  The receive commits its busy reply's cancel before
the refusals that follow it, and those report the cancelled state. -/
def RefusalCarrying.ofKernelReporting (report : SystemState → SystemState) (k : Kernel α) :
    RefusalCarrying α :=
  fun st =>
    match k st with
    | .error e => .error (e, report st)
    | .ok r => .ok r

@[simp] theorem RefusalCarrying.ofKernelReporting_id (k : Kernel α) :
    RefusalCarrying.ofKernelReporting id k = RefusalCarrying.ofKernel k := rfl

/-- WS-SX SX53.3 part 2 (D94): **a refusal-carrying result agrees with its
`Kernel` specification**: it is the specification's result with each refusal
reporting `rep`, or it is an internal code (`KernelError.isInternal`) carrying
the state the specification commits.  A delete arm stopped at a preemption point
answers `preempted` where the specification answers its committed state, so the
arm tells the seam its stop bit and the specification keeps no flag. -/
def RefusalCarrying.Agrees (rep : SystemState)
    (r : Except (KernelError × SystemState) (Unit × SystemState))
    (k : Except KernelError (Unit × SystemState)) : Prop :=
  r = (match k with
       | .error e => .error (e, rep)
       | .ok v => .ok v) ∨
    ∃ c s, c.isInternal = true ∧ r = .error (c, s) ∧ k = .ok ((), s)

/-- An equality with the reporting form is an agreement. -/
theorem RefusalCarrying.agrees_of_eq_reporting {report : SystemState → SystemState}
    {r : RefusalCarrying Unit} {k : Kernel Unit} {st : SystemState}
    (h : r st = RefusalCarrying.ofKernelReporting report k st) :
    RefusalCarrying.Agrees (report st) (r st) (k st) := by
  left; rw [h]; unfold RefusalCarrying.ofKernelReporting; cases k st <;> rfl

/-- An equality with `ofKernel` is an agreement reporting the state handed. -/
theorem RefusalCarrying.agrees_of_eq {r : RefusalCarrying Unit} {k : Kernel Unit}
    {st : SystemState} (h : r st = RefusalCarrying.ofKernel k st) :
    RefusalCarrying.Agrees st (r st) (k st) := by
  left; rw [h]; unfold RefusalCarrying.ofKernel; cases k st <;> rfl

/-- A refusal that is not internal agrees only as the specification's refusal. -/
theorem RefusalCarrying.Agrees.error_of_not_internal {rep : SystemState}
    {r : Except (KernelError × SystemState) (Unit × SystemState)}
    {k : Except KernelError (Unit × SystemState)} (h : RefusalCarrying.Agrees rep r k)
    {e : KernelError} {s : SystemState} (hr : r = .error (e, s)) (he : e.isInternal = false) :
    k = .error e ∧ s = rep := by
  rcases h with h | ⟨c, s', hc, h, -⟩
  · rw [hr] at h
    cases k with
    | error e' => cases h; exact ⟨rfl, rfl⟩
    | ok v => cases h
  · rw [hr] at h; cases h; rw [hc] at he; cases he

/-- A committed result agrees only with the specification's commit. -/
theorem RefusalCarrying.Agrees.ok_of_ok {rep : SystemState}
    {r : Except (KernelError × SystemState) (Unit × SystemState)}
    {k : Except KernelError (Unit × SystemState)} (h : RefusalCarrying.Agrees rep r k)
    {s : SystemState} (hr : r = .ok ((), s)) : k = .ok ((), s) := by
  rcases h with h | ⟨c, s', -, h, -⟩
  · rw [hr] at h
    cases k with
    | error e' => cases h
    | ok v => cases h; rfl
  · rw [hr] at h; cases h

/-- WS-SX SX53.3 parts 2 and 3.7.2: **a delete arm's checks, its run, and its
refusal read from the state**: the checks read before any write; when they
pass, `run`, whose result is the committed state or an internal code with the
committed state (a delete arm's preemption point); otherwise the refusal
`refusal` reads from the state, answered on the state the call was made in, so
no operation runs (`ofCheckedRefusing`'s form for a delete arm, whose checks
are exact). -/
@[inline] def RefusalCarrying.ofCheckedRunRefusing (admitted : Bool)
    (run : SystemState → Except (KernelError × SystemState) (Unit × SystemState))
    (refusal : SystemState → KernelError) : RefusalCarrying Unit :=
  fun st => if admitted then run st else .error (refusal st, st)

/-- `ofCheckedRunRefusing` agrees with `k` when an admitted `run` does and a
refused `k` refuses with `refusal`. -/
theorem RefusalCarrying.ofCheckedRunRefusing_agrees (admitted : Bool)
    (run : SystemState → Except (KernelError × SystemState) (Unit × SystemState))
    (refusal : SystemState → KernelError) (k : Kernel Unit) (st : SystemState)
    (h : admitted = true → RefusalCarrying.Agrees st (run st) (k st))
    (hR : admitted = false → k st = .error (refusal st)) :
    RefusalCarrying.Agrees st (RefusalCarrying.ofCheckedRunRefusing admitted run refusal st)
      (k st) := by
  unfold RefusalCarrying.ofCheckedRunRefusing
  cases admitted with
  | true => exact h rfl
  | false =>
    left
    simp only [Bool.false_eq_true, ↓reduceIte, hR rfl]

/-- At a state `report` leaves as it is, the reporting form is `ofKernel`. -/
theorem RefusalCarrying.ofKernelReporting_of_fixed {report : SystemState → SystemState}
    (k : Kernel α) {st : SystemState} (h : report st = st) :
    RefusalCarrying.ofKernelReporting report k st = RefusalCarrying.ofKernel k st := by
  unfold RefusalCarrying.ofKernelReporting RefusalCarrying.ofKernel
  rw [h]
  rfl

end SeLe4n.Model

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- `clearWokenReceiverStash` as the pure update it is: its one write is a
store, which cannot fail.  A specification: no compiled arm reaches it. -/
noncomputable def clearWokenReceiverStashPure (receiver? : Option SeLe4n.ThreadId) (st : SystemState) :
    SystemState :=
  match receiver? with
  | none => st
  | some receiver =>
      match st.getTcb? receiver with
      | some rTcb =>
          match rTcb.pendingReceiveReply with
          | some _ =>
              st.withObjectStored receiver.toObjId (.tcb { rTcb with pendingReceiveReplyCode := 0 })
          | none => st
      | none => st

theorem clearWokenReceiverStash_eq_pure (receiver? : Option SeLe4n.ThreadId)
    (st : SystemState) :
    clearWokenReceiverStash receiver? st = .ok ((), clearWokenReceiverStashPure receiver? st) := by
  cases receiver? with
  | none => rfl
  | some receiver =>
    simp only [clearWokenReceiverStash, clearWokenReceiverStashPure]
    rcases st.getTcb? receiver with _ | rTcb
    · rfl
    · simp only
      rcases rTcb.pendingReceiveReply with _ | _
      · rfl
      · exact SystemState.storeObject_eq_withObjectStored _ _ _

/-- Dropping the stash of a thread whose last write left none drops nothing. -/
theorem clearWokenReceiverStashPure_mapTcbInPlace (Y : SystemState) (r : SeLe4n.ThreadId)
    (g : TCB → TCB) (h : ∀ t, (g t).pendingReceiveReply = none) :
    clearWokenReceiverStashPure (some r) (Y.mapTcbInPlace r g) = Y.mapTcbInPlace r g := by
  unfold clearWokenReceiverStashPure
  simp only [SystemState.getTcb?_mapTcbInPlace, ↓reduceIte]
  cases Y.getTcb? r with
  | none => rfl
  | some t => simp only [Option.map_some, h]

/-- **A signal's bound delivery** (seL4's `sendSignal`, a bound TCB blocked on
receive): the bound thread `t` taken off the receive queue of the endpoint
`epId` it is blocked on, made ready with the badge in its badge register
(`TCB.signalBoundWoken`), and woken.  The wake drops its reply stash itself
(seL4's `cancelIPC` unlinks the receiver's reply). -/
@[inline] def signalBoundWrites (c : Concurrency.CoreId) (t : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (ep : Endpoint) (tcb : TCB) (badge : SeLe4n.Badge)
    (st : SystemState) : SystemState :=
  (wakeThread ((storeQueueRemove st epId true t ep tcb).updateTcb t
    (TCB.signalBoundWoken badge)) t c).1

/-- **An admitted bound signal's writes** (`signalBoundWrites`). -/
noncomputable def performSignalBoundDelivered (c : Concurrency.CoreId) (t : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (ep : Endpoint) (tcb : TCB) (badge : SeLe4n.Badge)
    (st : SystemState) : SystemState :=
  signalBoundWrites c t epId ep tcb badge st

/-- `performSignalBoundDelivered` on the words the removal reads
(`storeQueueRemoveWords`), out of line, so a caller keeps neither the endpoint's
nor the thread's record across the writes. -/
@[noinline] def performSignalBoundDeliveredWords (c : Concurrency.CoreId) (t : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (headCode tailCode : UInt64) (tag : QueuePPrevTag)
    (pprev next prev : UInt64) (badge : SeLe4n.Badge) (st : SystemState) : SystemState :=
  (wakeThread ((storeQueueRemoveWords st epId true t headCode tailCode tag pprev next prev
    ).updateTcb t (TCB.signalBoundWoken badge)) t c).1

/-- `performSignalBoundDelivered` as compiled. -/
@[inline] def performSignalBoundDeliveredImpl (c : Concurrency.CoreId) (t : SeLe4n.ThreadId)
    (epId : SeLe4n.ObjId) (ep : Endpoint) (tcb : TCB) (badge : SeLe4n.Badge)
    (st : SystemState) : SystemState :=
  performSignalBoundDeliveredWords c t epId
    (removedEndCode (ep.headCodeOf true) t tcb.queueNextCode)
    (removedEndCode (ep.tailCodeOf true) t tcb.queuePrevCode)
    tcb.queuePPrevTag tcb.queuePPrevThread tcb.queueNextCode tcb.queuePrevCode badge st

@[csimp] theorem performSignalBoundDelivered_eq_impl :
    @performSignalBoundDelivered = @performSignalBoundDeliveredImpl := by
  funext c t epId ep tcb badge st
  unfold performSignalBoundDelivered performSignalBoundDeliveredImpl
    performSignalBoundDeliveredWords signalBoundWrites
  rw [storeQueueRemove_eq_words]

/-- A notification no thread waits on, whose bound thread is blocked receiving
on the endpoint its state names, delivers to that thread. -/
theorem boundDeliveryTarget?_of_codes (st : SystemState) (nid : SeLe4n.ObjId) (ntfn : Notification)
    (k : UInt64) (tcb : TCB) (hN : st.getNotification? nid = some ntfn) (hK0 : ntfn.waitHeadCode = 0)
    (hB : ntfn.boundTCBCode = k) (hk : k ≠ 0)
    (hTT : st.objects[(⟨k⟩ : SeLe4n.ThreadId).toObjId]? = some (.tcb tcb))
    (hSt : tcb.ipcStateCode = 1) :
    boundDeliveryTarget? st nid = some (⟨k⟩, ⟨tcb.ipcObjectCode⟩) := by
  have hBl := (blockedOnQueueSide_ipcState
    (isReceiveQ := true) (endpointId := ⟨tcb.ipcObjectCode⟩) (t := tcb)
    (by simp only [blockedOnQueueSide, ↓reduceIte, hSt, beq_self_eq_true,
      Bool.and_self])).1 rfl
  have hTg : st.getTcb? ⟨k⟩ = some tcb := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hTT
  simp only [boundDeliveryTarget?, hN, hK0, ↓reduceIte, Notification.boundTCB, hB,
    SeLe4n.ThreadId.ofLinkCode, hk, hTg, hBl]

/-- A signal that the wake refuses returns its own state and error. -/
theorem sendSignalOnCore_error_state (n : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (c : Concurrency.CoreId) (st : SystemState) (e : KernelError)
    (h : (sendSignalOnCore n badge c st).2 = .error e) :
    (sendSignalOnCore n badge c st).1 = st := by
  rw [sendSignalOnCore_snd] at h
  rw [sendSignalOnCore_fst_of_error h]
  exact notificationSignalBoundOnCore_error_state _ _ _ st e h

/-- The checked cross-core signal answers a refusal with the state it was
handed: the flow gates refuse before anything is written, and the signal
itself returns its pre-state on every error. -/
theorem notificationSignalBoundCrossCoreDispatchChecked_error_state (ctx : LabelingContext)
    (notificationId : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId) (badge : SeLe4n.Badge)
    (executingCore : Concurrency.CoreId) (st : SystemState) (e : KernelError)
    (h : (notificationSignalBoundCrossCoreDispatchChecked ctx notificationId signaler badge
      executingCore st).2 = .error e) :
    (notificationSignalBoundCrossCoreDispatchChecked ctx notificationId signaler badge
      executingCore st).1 = st := by
  unfold notificationSignalBoundCrossCoreDispatchChecked at h ⊢
  by_cases hFlow : securityFlowsTo (ctx.threadLabelOf signaler) (ctx.objectLabelOf notificationId)
  · simp only [hFlow, ↓reduceIte] at h ⊢
    cases hTarget : boundDeliveryTarget? st notificationId with
    | none =>
      simp only [hTarget] at h ⊢
      exact sendSignalOnCore_error_state _ _ _ st e h
    | some target =>
      obtain ⟨receiver, _⟩ := target
      simp only [hTarget] at h ⊢
      by_cases hRecv : notificationFlowGate ctx notificationId receiver
      · simp only [hRecv, ↓reduceIte] at h ⊢
        exact sendSignalOnCore_error_state _ _ _ st e h
      · simp only [hRecv, Bool.false_eq_true, ↓reduceIte]
  · simp only [hFlow, Bool.false_eq_true, ↓reduceIte]

/-- The checked signal arm (`dispatchWithCapChecked`'s `.notificationSignal`
case), refusing in the state it was handed.  Its refusals all precede its
writes, so the state on a refusal is the one the arm was handed
(`notificationSignalCheckedArmR_eq`).  It takes the decode's signal arguments
rather than the decode, and its badge is the capability's
(`Capability.signalBadge`), so it reads no message register and builds no
message array. -/
@[inline] def notificationSignalCheckedArmGeneralR (ctx : LabelingContext)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object notifId =>
        match notificationSignalBoundCrossCoreDispatchChecked ctx notifId tid cap.signalBadge
            executingCore st with
        | (st', .ok _) => .ok ((), st')
        | (st', .error e) => .error (e, st')
    | _ => .error (.invalidCapability 0, st)

/-- **The compiled unbound signal, as a refusal-carrying step**: the
specification's `notificationSignalOnCore` with each success handed to `k`
and its answer word (the SGI the wake would name, which the seam derives from
the reschedule flags instead) never built.  Built as the result pair, the
answer was carried across every join of the arm only to be dropped. -/
@[inline] def signalOnCoreK (k : SystemState → SystemState) (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
    match st.getNotification? notificationId with
    | some ntfn =>
        match ntfn.waitHead with
        | some waiter =>
            if signalWakesInPlace st notificationId waiter then
              .ok ((), k (performSignalWoken st notificationId waiter (ntfnSuccessorCode st waiter) badge
                executingCore))
            else .error (.objectNotFound, st)
        | none => .ok ((), k (storeSignalPending st notificationId badge))
    | none =>
        if (st.getObject? notificationId).isSome then .error (.invalidCapability 0, st)
        else .error (.objectNotFound, st)

theorem signalOnCoreK_eq (k : SystemState → SystemState) (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (executingCore : Concurrency.CoreId) (st : SystemState) :
    signalOnCoreK k notificationId badge executingCore st =
      match notificationSignalOnCore notificationId badge executingCore st with
      | (st', .ok _) => .ok ((), k st')
      | (st', .error e) => .error (e, st') := by
  rw [notificationSignalOnCore_eq_impl]
  unfold signalOnCoreK notificationSignalOnCoreImpl
  cases st.getNotification? notificationId with
  | none => dsimp only; split <;> rfl
  | some ntfn =>
      dsimp only
      cases ntfn.waitHead with
      | none => rfl
      | some waiter =>
          dsimp only; simp only [performSignalWoken_successorCode]; split <;> rfl

/-- **The compiled bound signal, as a refusal-carrying step** (see
`signalOnCoreK`).  A delivery to the bound thread takes it off the endpoint's
receive queue by the written removal (`storeQueueRemove`), refused as
`queueRemoveRefusal` reads off the entry state, for every shape of the queue
(`notificationSignalBoundOnCore_bound_written`): no shape takes the
specification's removal. -/
@[inline] def signalBoundK (k : SystemState → SystemState) (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
    match boundDeliveryTarget? st notificationId with
    | some (t, epId) =>
        match st.getObject? epId with
        | some (.endpoint ep) =>
            match st.getTcb? t with
            | some tcb =>
                let r := queueRemoveRefusal st true t ep tcb
                if r = 0 then
                  .ok ((), k (performSignalBoundDelivered executingCore t epId ep tcb badge st))
                else .error (queueRemoveRefusalError r, st)
            | none => .error (.objectNotFound, st)
        | some _ => .error (.invalidCapability 0, st)
        | none => .error (.objectNotFound, st)
    | none => signalOnCoreK k notificationId badge executingCore st

theorem signalBoundK_eq (k : SystemState → SystemState) (notificationId : SeLe4n.ObjId)
    (badge : SeLe4n.Badge) (executingCore : Concurrency.CoreId) (st : SystemState) :
    signalBoundK k notificationId badge executingCore st =
      match notificationSignalBoundOnCore notificationId badge executingCore st with
      | (st', .ok _) => .ok ((), k st')
      | (st', .error e) => .error (e, st') := by
  unfold signalBoundK
  cases hB : boundDeliveryTarget? st notificationId with
  | none =>
      rw [notificationSignalBoundOnCore_fallthrough_eq _ _ _ _ hB]
      exact signalOnCoreK_eq k notificationId badge executingCore st
  | some p =>
      obtain ⟨t, epId⟩ := p
      obtain ⟨tcb, hT, -⟩ := boundDeliveryTarget?_some _ _ _ _ hB
      dsimp only
      cases hE : st.objects[epId]? with
      | none =>
          simp only [SystemState.getObject?, hE]
          unfold notificationSignalBoundOnCore
          simp only [hB, endpointQueueRemoveDual, SystemState.getObject?, hE]
      | some o =>
          cases o with
          | endpoint ep =>
              simp only [SystemState.getObject?, hE, hT]
              rw [notificationSignalBoundOnCore_bound_written _ _ _ _ _ _ ep tcb hB hE hT]
              split <;> rfl
          | _ =>
              simp only [SystemState.getObject?, hE]
              unfold notificationSignalBoundOnCore
              simp only [hB, endpointQueueRemoveDual, SystemState.getObject?, hE]

/-- **The compiled checked signal's general arm**: the flow gates, then the
bound or unbound signal with the woken thread's donation handed in as the
success continuation (`signalBoundK`), so no answer pair is built. -/
@[inline] def notificationSignalCheckedArmGeneralRImpl (ctx : LabelingContext)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object notifId =>
        if securityFlowsTo (ctx.threadLabelOf tid) (ctx.objectLabelOf notifId) then
          if (match boundDeliveryTarget? st notifId with
              | some (receiver, _) => notificationFlowGate ctx notifId receiver
              | none => true) then
            match signalWokenThread? st notifId with
            | none => signalBoundK id notifId cap.signalBadge executingCore st
            | some t =>
                signalBoundK (fun st' => maybeDonateSchedContextFast st' notifId.word t.word)
                  notifId cap.signalBadge executingCore st
          else .error (.flowDenied, st)
        else .error (.flowDenied, st)
    | _ => .error (.invalidCapability 0, st)

@[csimp] theorem notificationSignalCheckedArmGeneralR_eq_impl :
    @notificationSignalCheckedArmGeneralR = @notificationSignalCheckedArmGeneralRImpl := by
  funext ctx tid executingCore cap st
  unfold notificationSignalCheckedArmGeneralR notificationSignalCheckedArmGeneralRImpl
  generalize cap.target = tgt
  cases tgt with
  | object notifId =>
      dsimp only
      unfold notificationSignalBoundCrossCoreDispatchChecked
      have hSend : ∀ st0 : SystemState,
          (match sendSignalOnCore notifId cap.signalBadge executingCore st0 with
            | (st', .ok _) => (Except.ok ((), st') : Except (KernelError × SystemState) _)
            | (st', .error e) => .error (e, st')) =
          (match signalWokenThread? st0 notifId with
            | none => signalBoundK id notifId cap.signalBadge executingCore st0
            | some t =>
                signalBoundK (fun st' => maybeDonateSchedContextFast st' notifId.word t.word)
                  notifId cap.signalBadge executingCore st0) := by
        intro st0
        rw [sendSignalOnCore_eq_impl]
        unfold sendSignalOnCoreImpl
        cases signalWokenThread? st0 notifId with
        | none =>
            dsimp only; rw [signalBoundK_eq]
            rcases notificationSignalBoundOnCore notifId cap.signalBadge executingCore st0
              with ⟨s, r⟩
            cases r <;> rfl
        | some t =>
            dsimp only; rw [signalBoundK_eq]
            rcases notificationSignalBoundOnCore notifId cap.signalBadge executingCore st0
              with ⟨s, r⟩
            cases r <;> rfl
      by_cases hF : securityFlowsTo (ctx.threadLabelOf tid) (ctx.objectLabelOf notifId) = true
      · rw [if_pos hF, if_pos hF]
        cases hB : boundDeliveryTarget? st notifId with
        | none => dsimp only; rw [if_pos rfl]; exact hSend st
        | some p =>
            obtain ⟨receiver, epId⟩ := p
            dsimp only
            by_cases hG : notificationFlowGate ctx notifId receiver = true
            · rw [if_pos hG, if_pos hG]; exact hSend st
            · rw [if_neg hG, if_neg hG]
      · rw [if_neg hF, if_neg hF]
  | _ => rfl

/-- WS-ZA ZA4.7: the checked signal arm.  A signal that wakes its
notification's head waiter, with the flow gate passed, no bound receiver and
every write in its slot (`signalWakesInPlace`), makes the wake's writes in place
(`performSignalWoken`, `signalWoken_eq_perform`).  A signal with no waiter whose
bound thread is blocked receiving, both flow gates passed, wakes that thread
with the badge (`performSignalBoundDelivered`, `signalBoundWrites`, WS-ZA
ZA6.35) after the written removal, or answers the removal's refusal
(`queueRemoveRefusal`) or the receiver's flow gate; any other signal takes the
general arm, itself written for every shape (`signalBoundK`). -/
@[inline] def notificationSignalCheckedArmR (ctx : LabelingContext)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object notifId =>
        if securityFlowsTo (ctx.threadLabelOf tid) (ctx.objectLabelOf notifId) &&
            (boundDeliveryTarget? st notifId).isNone then
          match st.getNotification? notifId with
          | some ntfn =>
              let k := ntfn.waitHeadCode
              if k = 0 then notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
              else if signalWakesInPlace st notifId ⟨k⟩ then
                .ok ((), maybeDonateSchedContextFast (performSignalWoken st notifId ⟨k⟩
                  (ntfnSuccessorCode st ⟨k⟩) cap.signalBadge executingCore) notifId.word k)
              else notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
          | none => notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
        else if securityFlowsTo (ctx.threadLabelOf tid) (ctx.objectLabelOf notifId) then
          -- No waiter: a bound thread blocked receiving takes the badge.
          match st.getNotification? notifId with
          | some ntfn =>
              let k := ntfn.boundTCBCode
              if ntfn.waitHeadCode ≠ 0 ∨ k = 0 then
                notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
              else
                  match st.getTcb? ⟨k⟩ with
                  | some tcb =>
                      if tcb.ipcStateCode = 1 then
                        match st.getEndpoint? ⟨tcb.ipcObjectCode⟩ with
                        | some ep =>
                            if notificationFlowGate ctx notifId ⟨k⟩ then
                              let r := queueRemoveRefusal st true ⟨k⟩ ep tcb
                              if r = 0 then
                                .ok ((), maybeDonateSchedContextFast
                                  (performSignalBoundDelivered executingCore ⟨k⟩
                                    ⟨tcb.ipcObjectCode⟩ ep tcb cap.signalBadge st) notifId.word k)
                              else .error (queueRemoveRefusalError r, st)
                            else .error (.flowDenied, st)
                        | _ => notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
                      else notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
                  | _ => notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
          | none => notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
        else notificationSignalCheckedArmGeneralR ctx tid executingCore cap st
    | _ => notificationSignalCheckedArmGeneralR ctx tid executingCore cap st

theorem notificationSignalCheckedArmR_eq_general (ctx : LabelingContext)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (cap : Capability) :
    notificationSignalCheckedArmR ctx tid executingCore cap =
      notificationSignalCheckedArmGeneralR ctx tid executingCore cap := by
  funext st
  unfold notificationSignalCheckedArmR notificationSignalCheckedArmGeneralR
  generalize cap.target = tgt
  cases tgt with
  | object notifId =>
      dsimp only
      split
      · next hG =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hG
        obtain ⟨hFlow, hBound⟩ := hG
        split
        · next ntfn hN =>
          generalize hKw : ntfn.waitHeadCode = k
          split
          · rfl
          · next hK =>
            split
            · next hW =>
              have hHead : ntfn.waitHead = some ⟨k⟩ := by
                rw [← Notification.ofLinkCode_waitHeadCode, hKw]
                simp [SeLe4n.ThreadId.ofLinkCode, hK]
              have hWk : signalWokenThread? st notifId = some ⟨k⟩ := by
                simp only [signalWokenThread?, hBound, hN, Option.bind_some, hHead]
              simp only [notificationSignalBoundCrossCoreDispatchChecked, hFlow,
                ↓reduceIte, hBound, sendSignalOnCore, notificationSignalBoundOnCore,
                notificationSignalOnCore_eq_impl, notificationSignalOnCoreImpl, hN, hHead, hW,
                donateToSignalled, hWk]
              rw [← linkCode_ntfnSuccessor?, ← signalWoken_eq_perform _ _ _ _ _ _ (ntfnSuccessor?_ne_reserved _ _),
                maybeDonateSchedContextFast_eq]
            · rfl
        · rfl
      · split
        · next hFlow =>
          split
          · next ntfn hN =>
            generalize hB : ntfn.boundTCBCode = k
            split
            · rfl
            · next hKK =>
              have hK0 : ntfn.waitHeadCode = 0 := Classical.byContradiction fun h => hKK (Or.inl h)
              have hk : k ≠ 0 := fun h => hKK (Or.inr h)
              split
              · next tcb hTT0 =>
                have hTT := (SystemState.getTcb?_eq_some_iff _ _ _).mp hTT0
                split
                · next hSt =>
                  split
                  · next ep hE0 =>
                    have hE := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE0
                    have hBT := boundDeliveryTarget?_of_codes st notifId ntfn k tcb hN hK0 hB hk
                      hTT hSt
                    split
                    · next hFlow2 =>
                      have hS := notificationSignalBoundOnCore_bound_written notifId cap.signalBadge
                        executingCore st ⟨k⟩ ⟨tcb.ipcObjectCode⟩ ep tcb hBT hE hTT0
                      have hWk : signalWokenThread? st notifId = some ⟨k⟩ := by
                        simp only [signalWokenThread?, hBT]
                      simp only [notificationSignalBoundCrossCoreDispatchChecked, hFlow, hBT,
                        hFlow2, ↓reduceIte, sendSignalOnCore, hS, donateToSignalled,
                        hWk]
                      split
                      · rw [maybeDonateSchedContextFast_eq]; rfl
                      · rfl
                    · next hFlow2 =>
                      simp only [notificationSignalBoundCrossCoreDispatchChecked, hFlow, hBT,
                        hFlow2, ↓reduceIte, Bool.false_eq_true]
                  all_goals rfl
                · rfl
              all_goals rfl
          · rfl
        · rfl
  | _ => rfl

theorem notificationSignalCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (hSig : decoded.syscallId = .notificationSignal) :
    notificationSignalCheckedArmR ctx tid executingCore cap =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap) := by
  rw [notificationSignalCheckedArmR_eq_general]
  funext st
  simp only [notificationSignalCheckedArmGeneralR, RefusalCarrying.ofKernel, dispatchWithCapChecked,
    dispatchCapabilityOnly, hSig]
  cases cap.target with
  | object notifId =>
    simp only
    rcases hRun : notificationSignalBoundCrossCoreDispatchChecked ctx notifId tid cap.signalBadge
        executingCore st with ⟨st', _ | r⟩
    · have hst := notificationSignalBoundCrossCoreDispatchChecked_error_state ctx notifId tid
        cap.signalBadge executingCore st _ (by rw [hRun])
      rw [hRun] at hst
      simp only at hst
      rw [hst]
    · rfl
  | _ => rfl

/-- The signal's taint plan (`syscallTaintPlan`) from its operand, resolved
once by the caller instead of once per plan field
(`syscallTaintPlan_eq_signalTaintPlanOf`). -/
def signalTaintPlanOf (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (operand : Option Capability) : TaintPlan :=
  match operand with
  | some cap =>
      match cap.target with
      | .object nid =>
          { edges := signalTaintEdges st tid nid
            cleared := signalClearedNotification st nid
            bypassed := signalBypassedNotification st nid
            originates := syscallRecordsDeclassification decoded.syscallId }
      | _ => { originates := syscallRecordsDeclassification decoded.syscallId }
  | none => { originates := syscallRecordsDeclassification decoded.syscallId }

theorem syscallTaintPlan_eq_signalTaintPlanOf (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (hSig : decoded.syscallId = .notificationSignal) :
    syscallTaintPlan st tid decoded =
      signalTaintPlanOf st tid decoded (syscallOperandCap? st tid decoded.capAddr) := by
  simp only [syscallTaintPlan, contentFlowClass, hSig, contentFlowEdges, replyRecvOperandFreeEdges, reduceCtorEq, ↓reduceIte, contentFlowClears,
    contentFlowBypassed, signalTaintPlanOf]
  rcases syscallOperandCap? st tid decoded.capAddr with _ | cap
  · rfl
  · cases hTgt : cap.target <;> simp only [hTgt] <;> rfl

/-- WS-ZA ZA2.4: **the signal's taint step, without the plan.**  A signal
originates nothing, so `applySyscallTaintAfter` of its plan is its content
edges and its clear applied to the post-state's taint words
(`signalTaintStep_eq`); this applies them directly, building no edge list and no
plan record.  Its sources are the caller's words `wT` and the notification's
words `wN`, captured before the arm. -/
@[inline] def signalTaintStep (tc : SignalTaintCase) (nid : SeLe4n.ObjId)
    (wT wN : TaintWords) (post : SystemState) : SystemState :=
  match tc with
  | .noObject => post
  | .stored => joinTaintAt post nid wT
  | .toWaiter w => clearTaintAt (joinTaintAt (joinTaintAt post w.toObjId wT) w.toObjId wN) nid
  | .toBound t => joinTaintAt post t.toObjId wT

/-- The signal's taint step is the specification's, given source words that
decode to the pre-state's taint at the caller (`hT`) and at the notification
(`hN`). -/
theorem signalTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (operand : Option Capability)
    (hSig : decoded.syscallId = .notificationSignal) (preEpoch : Nat)
    (preLength : Nat) (wT wN : TaintWords)
    (hT : wT.decode = st.declassificationTaint tid.toObjId)
    (hN : wN.decode = st.declassificationTaint (operandObjectId operand))
    (post : SystemState) :
    applySyscallTaintAfter (signalTaintPlanOf st tid decoded operand) preEpoch preLength
        st.declassificationTaint post =
      signalTaintStep (signalTaintCaseOf st operand) (operandObjectId operand) wT wN
        post := by
  rcases operand with _ | cap
  · simp [signalTaintPlanOf, signalTaintCaseOf, signalTaintStep, applySyscallTaintAfter, hSig,
      syscallRecordsDeclassification, applyOrigination, applyTaintStep]
  · cases hTgt : cap.target with
    | object nid =>
      simp only [operandObjectId, capObjectId, hTgt] at hN
      simp only [signalTaintPlanOf, signalTaintCaseOf, operandObjectId, signalTaintCaseOfCap,
        capObjectId, hTgt, signalTaintEdges, signalClearedNotification,
        signalBypassedNotification]
      cases signalDelivery st nid <;>
        simp [signalTaintStep, applySyscallTaintAfter, hSig, syscallRecordsDeclassification,
          applyOrigination, applyTaintStep,
          joinTaintAt_toWords_of_decode _ _ hT, joinTaintAt_toWords_of_decode _ _ hN]
    | _ =>
      simp [signalTaintPlanOf, signalTaintCaseOf, signalTaintCaseOfCap, signalTaintStep, hTgt,
        applySyscallTaintAfter, hSig, syscallRecordsDeclassification, applyOrigination,
        applyTaintStep]

/-- The signal's gate and arm, from the capability its operand resolved to:
`syscallResolveCap`'s idle-object check, the rights gate, then the capture of
the caller's and the notification's taint words as scalars
(`withTaintWordsAt`), `notificationSignalCheckedArmR` and the taint step, every
refusal carrying the state it was handed (`signalOperandArmThenTaintR_eq`). -/
@[inline] def signalResolvedArmThenTaintR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (taintTag : UInt8) (taintThread : UInt64) (sink : SeLe4n.ObjId) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
    else if !syscallTargetAccepted .notificationSignal st cap then .error (.invalidCapability 0, st)
    else if cap.admitsRight requiredRight then
      withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
      withTaintWordsAt st sink fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
      match notificationSignalCheckedArmR ctx tid executingCore cap st with
      | .error refusal => .error refusal
      | .ok ((), stPost) =>
          .ok ((), signalTaintStep (SignalTaintCase.ofCode taintTag taintThread) sink
            ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
            stPost)
    else .error (syscallMissingRightError .notificationSignal, st)

/-- The signal's slot check, then `signalResolvedArmThenTaintR` on the
capability found.  Inlined, so the slot read builds no `some`. -/
@[inline] def signalOperandArmThenTaintR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        (signalTaintCaseOfCap st cap).withCode fun tag thread =>
          signalResolvedArmThenTaintR ctx tid executingCore requiredRight tag thread
            (capObjectId cap) cap st

theorem signalOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (hSig : decoded.syscallId = .notificationSignal)
    (hRef : gate.lookupSlot st = .ok ref) :
    signalOperandArmThenTaintR ctx tid executingCore gate.requiredRight
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (signalTaintPlanOf st tid decoded (SystemState.lookupSlotCap st ref))
        preEpoch preLength st.declassificationTaint) st := by
  have hNR : decoded.syscallId ≠ .replyRecv := by rw [hSig]; decide
  simp only [signalOperandArmThenTaintR, dispatchCheckedArmThenTaint, RefusalCarrying.ofKernel,
    dispatchSyscallArmChecked_of_ne hNR,
    hSig, syscallInvokeTyped, syscallResolveCap, hRef]
  generalize SystemState.lookupSlotCap st ref = operand
  simp only [signalTaintStep_eq st tid decoded operand hSig _ _ _ _
    (decode_taintWordsAt st tid.toObjId) (decode_taintWordsAt st (operandObjectId operand))]
  rcases operand with _ | cap
  · rfl
  · dsimp only
    refine (SignalTaintCase.withCode_ofCode _ (fun tc =>
      (if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
      else if !syscallTargetAccepted .notificationSignal st cap then .error (.invalidCapability 0, st)
      else if cap.admitsRight gate.requiredRight then
        withTaintWordsAt st tid.toObjId fun a0 a1 a2 a3 a4 a5 a6 a7 ac as =>
        withTaintWordsAt st (capObjectId cap) fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
        match notificationSignalCheckedArmR ctx tid executingCore cap st with
        | .error refusal => .error refusal
        | .ok ((), stPost) =>
            .ok ((), signalTaintStep tc (capObjectId cap)
              ⟨a0, a1, a2, a3, a4, a5, a6, a7, ac, as⟩ ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩
              stPost)
      else .error (syscallMissingRightError .notificationSignal, st) :
        Except (KernelError × SystemState) (Unit × SystemState)))).trans ?_
    simp only [signalTaintCaseOf, operandObjectId]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .notificationSignal st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .notificationSignal st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [notificationSignalCheckedArmR_eq ctx decoded tid executingCore gate cap hSig]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- `Option.isEqSome` decides `current = some tid` without building
`some tid`. -/
theorem threadId_isEqSome_iff (current : Option SeLe4n.ThreadId) (tid : SeLe4n.ThreadId) :
    current.isEqSome tid = true ↔ current = some tid := by
  cases current with
  | none => simp [Option.isEqSome]
  | some cur => simp [Option.isEqSome]

/-- The wait's consumed badge staged into the caller's badge register (seL4's
`receiveSignal`, `setRegister(thread, badgeRegister, ...)`):
`writeReturnFrameToTcb` of `badgeReturnFrame` (`stageBadgeReturn_eq`), with
`x0` written straight into the register file, so no frame record is built,
`x1`-`x5` keep what they hold, and an exclusively held TCB is rewritten in its
slot. -/
@[inline] def stageBadgeReturn (st : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge) : SystemState :=
  st.updateTcb tid (fun t => { t with registerContext :=
    { t.registerContext with x0 := badge.word } })

theorem stageBadgeReturn_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge) :
    stageBadgeReturn st tid badge =
      Architecture.writeReturnFrameToTcb st tid (Architecture.badgeReturnFrame st tid badge) := by
  unfold stageBadgeReturn Architecture.writeReturnFrameToTcb Architecture.badgeReturnFrame
    Architecture.readReturnFrame
  cases h : st.getTcb? tid with
  | none =>
    rw [SystemState.updateTcb_eq_self_of_none h, SystemState.updateTcb_eq_self_of_none h]
  | some t =>
    rw [SystemState.updateTcb_eq_of_some h, SystemState.updateTcb_eq_of_some h]
    rfl

/-- A waiter that is reserved or no thread is still no thread once a
notification is stored. -/
theorem lookupTcb_storedState_ntfn_none {st : SystemState} {nid : SeLe4n.ObjId}
    {waiter : SeLe4n.ThreadId} {n : Notification}
    (h : waiter.isReserved = true ∨ st.getTcb? waiter = none) :
    lookupTcb (storedState nid (.notification n) st) waiter = none := by
  unfold lookupTcb
  split
  · rfl
  · next hR =>
    rcases h with h | h
    · exact absurd h hR
    · unfold SystemState.getTcb? at h ⊢
      rw [storedState_getElem?]
      by_cases hk : (nid == waiter.toObjId) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact h

/-- **A wait that would consume a pending badge but cannot write in place
refuses on the entry state**: its waiter is reserved or no thread, and the
specification's store of the waiter's state finds no thread. -/
theorem notificationWaitOnCore_pending_refused (nid : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) (st : SystemState) (ntfn : Notification) (badge : SeLe4n.Badge)
    (hN : st.getNotification? nid = some ntfn) (hB : ntfn.pendingBadge = some badge)
    (hC : waitConsumesInPlace st nid waiter = false) :
    notificationWaitOnCore nid waiter core st = (st, .error .objectNotFound) := by
  have hO := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
  have hW : waiter.isReserved = true ∨ st.getTcb? waiter = none := by
    unfold waitConsumesInPlace at hC
    have hL : storeLeavesIndexAndTypes st nid .notification = true :=
      storeLeavesIndexAndTypes_of_getElem? (o := .notification ntfn) hO (by simp [KernelObject.objectType])
    rw [hL, ObjectStore.findsKey_of_getElem? hO] at hC
    cases hT : st.getTcb? waiter with
    | none => exact .inr rfl
    | some t =>
      rw [hT, storeLeavesIndexAndTypes_of_getTcb? hT] at hC
      left; simpa using hC
  rw [notificationWaitOnCore_eq_impl]
  unfold notificationWaitOnCoreImpl
  simp only [hN, hB, hC, Bool.false_eq_true, ↓reduceIte, storeObject_eq_storedState,
    storeTcbIpcState, modifyTcb, lookupTcb_storedState_ntfn_none hW]
/-- **A wait that would block but cannot link in place refuses on the entry
state**: the queue's old tail is reserved or no thread (the waiter is allowed as
its own tail, `waitBlocksInPlace`), and the specification's relink of that tail
finds no thread. -/
theorem notificationWaitOnCore_block_refused (nid : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId)
    (core : Concurrency.CoreId) (st : SystemState) (ntfn : Notification) (tcb : TCB)
    (hN : st.getNotification? nid = some ntfn) (hB : ntfn.pendingBadge = none)
    (hLk : lookupTcb st waiter = some tcb)
    (hNotW : ¬ tcb.ipcState = .blockedOnNotification nid)
    (hG : waitBlocksInPlace st nid waiter ntfn.waitTailCode = false) :
    notificationWaitOnCore nid waiter core st = (st, .error .objectNotFound) := by
  have hO := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
  have hRes : waiter.isReserved = false := by
    unfold lookupTcb at hLk; split at hLk
    · cases hLk
    · next h => simpa using h
  have hT : st.getTcb? waiter = some tcb := by
    unfold lookupTcb at hLk; simpa [hRes] using hLk
  have hL : storeLeavesIndexAndTypes st nid .notification = true :=
    storeLeavesIndexAndTypes_of_getElem? (o := .notification ntfn) hO (by simp [KernelObject.objectType])
  have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  have hG0 := hG
  unfold waitBlocksInPlace at hG
  rw [hRes, hL, ObjectStore.findsKey_of_getElem? hO, storeLeavesIndexAndTypes_of_getTcb? hT,
    ObjectStore.findsKey_of_getElem? hTo] at hG
  rw [notificationWaitOnCore_eq_impl]
  unfold notificationWaitOnCoreImpl
  simp only [hN, hB, hLk, hNotW, ↓reduceIte, hG0, Bool.false_eq_true]
  generalize hC : ntfn.waitTailCode = k at hG
  by_cases hk0 : k = 0
  · simp [hk0] at hG
  · have hTl : ntfn.waitTail = some ⟨k⟩ := by
      simp [Notification.waitTail, SeLe4n.ThreadId.ofLinkCode, hC, hk0]
    have hBad : (⟨k⟩ : SeLe4n.ThreadId).isReserved = true ∨ st.getTcb? ⟨k⟩ = none := by
      simp only [hk0, ↓reduceIte] at hG
      cases hTt : st.getTcb? ⟨k⟩ with
      | none => exact .inr rfl
      | some tt =>
        rw [hTt, storeLeavesIndexAndTypes_of_getTcb? hTt] at hG
        left; simpa using hG
    have hNW : nid ≠ waiter.toObjId := by intro h; rw [h, hTo] at hO; cases hO
    rcases hBad with hR | hNone
    · simp [storeObject_eq_storedState, storeTcbIpcStateAndMessage_fromTcb, linkNtfnWaiterCode, hk0,
        modifyTcb, lookupTcb, hRes, hR,
        SystemState.getTcb?, storedState_getElem?]
    · have hWT : waiter ≠ ⟨k⟩ := by intro h; rw [← h, hT] at hNone; cases hNone
      have hWT' : waiter.toObjId ≠ (⟨k⟩ : SeLe4n.ThreadId).toObjId := fun h =>
        hWT (SeLe4n.ThreadId.toObjId_injective _ _ h)
      by_cases hRk : (⟨k⟩ : SeLe4n.ThreadId).isReserved = true
      · simp [storeObject_eq_storedState, storeTcbIpcStateAndMessage_fromTcb, linkNtfnWaiterCode, hk0,
          modifyTcb, lookupTcb, hRes, hRk,
          SystemState.getTcb?, storedState_getElem?]
      · unfold SystemState.getTcb? at hNone
        by_cases hNK : nid = (⟨k⟩ : SeLe4n.ThreadId).toObjId
        · simp [storeObject_eq_storedState, storeTcbIpcStateAndMessage_fromTcb, linkNtfnWaiterCode, hk0,
            modifyTcb, lookupTcb, hRes, hRk,
            SystemState.getTcb?, storedState_getElem?, hWT', hNK]
        · simp [storeObject_eq_storedState, storeTcbIpcStateAndMessage_fromTcb, linkNtfnWaiterCode, hk0,
            modifyTcb, lookupTcb, hRes, hRk,
            SystemState.getTcb?, storedState_getElem?, hNK]
          split at hNone <;> simp_all
/-- **The checked wait past its non-blocking test** (`completeSignalArm`), refusing
in the state it was handed (`notificationWaitGatedR_eq`): a `Wait` on the
notification, and a receive that completes its bound notification, both run it.
A wait that consumes a pending badge in place (`waitConsumesInPlace`) writes the
notification, the waiter's state and its return registers each in its slot and
builds no result; a wait that blocks in place (`waitBlocksInPlace`) makes its
writes the same way; every other wait takes the specification's form. -/
@[inline] def notificationWaitGatedR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (notifId : SeLe4n.ObjId) (executingCore : Concurrency.CoreId) : RefusalCarrying Unit :=
  fun st =>
        if notificationFlowGate ctx notifId tid then
          if notificationBoundElsewhere st notifId tid then .error (.invalidCapability 0, st) else
          match st.getNotification? notifId with
          | some ntfn =>
              match ntfn.pendingBadge with
              | some badge =>
                  if waitConsumesInPlace st notifId tid then
                    .ok ((), maybeDonateSchedContextFast
                      (stageBadgeReturn (storeWaitConsumed st notifId tid) tid badge)
                      notifId.word tid.word)
                  else .error (.objectNotFound, st)
              | none =>
                  match lookupTcb st tid with
                  | some tcb =>
                      if tcb.ipcState = .blockedOnNotification notifId then
                        .error (.alreadyWaiting, st)
                      else if waitBlocksInPlace st notifId tid ntfn.waitTailCode then
                        .ok ((), maybeReturnSchedContextFast (removeRunnableOnCore
                          (storeWaitBlocked st notifId tid ntfn.waitTailCode) tid executingCore)
                          notifId.word tid.word)
                      else .error (.objectNotFound, st)
                  | none => .error (.objectNotFound, st)
          | none =>
              .error ((if (st.getObject? notifId).isSome then .invalidCapability 0
                else .objectNotFound), st)
        else .error (.flowDenied, st)

/-- The checked wait arm (`dispatchWithCapChecked`'s `.notificationWait` case),
refusing in the state it was handed (`notificationWaitCheckedArmR_eq`): `NBWait`'s
failure, else the gated wait (`notificationWaitGatedR`). -/
@[inline] def notificationWaitCheckedArmR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (cap : Capability) : RefusalCarrying Unit :=
  fun st =>
    match cap.target with
    | .object notifId =>
        if waitFindsNothing ctx (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st tid
            notifId then
          .ok ((), Architecture.nbRecvFailedTransfer st tid)
        else notificationWaitGatedR ctx tid notifId executingCore st
    | _ => .error (.invalidCapability 0, st)

theorem notificationWaitGatedR_eq (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (notifId : SeLe4n.ObjId) (executingCore : Concurrency.CoreId) :
    notificationWaitGatedR ctx tid notifId executingCore =
      RefusalCarrying.ofKernel (completeSignalArm ctx tid notifId executingCore) := by
  funext st
  simp only [notificationWaitGatedR, RefusalCarrying.ofKernel, completeSignalArm,
    notificationWaitCrossCoreDispatchChecked]
  by_cases hFlow : notificationFlowGate ctx notifId tid = true
  · simp only [hFlow, ↓reduceIte]
    by_cases hBound : notificationBoundElsewhere st notifId tid = true
    · simp only [hBound, ↓reduceIte]
    simp only [hBound, Bool.false_eq_true, ↓reduceIte]
    split
    · next ntfn hN =>
      split
      · next badge hB =>
        split
        · next hG =>
          rw [notificationWaitOnCore_eq_impl]
          simp only [notificationWaitOnCoreImpl, hN, hB, hG, ↓reduceIte,
            stageBadgeReturn_eq, maybeDonateSchedContextFast_eq]
        · next hG =>
          rw [notificationWaitOnCore_pending_refused notifId tid executingCore st ntfn badge hN hB
            (by simpa using hG)]
      · next hB =>
        split
        · next tcb hLk =>
          split
          · next hW =>
            rw [notificationWaitOnCore_eq_impl]
            simp only [notificationWaitOnCoreImpl, hN, hB, hLk, hW, ↓reduceIte]
          · next hNotW =>
            split
            · next hG =>
              rw [notificationWaitOnCore_eq_impl]
              simp only [notificationWaitOnCoreImpl, hN, hB, hLk, hNotW, hG, ↓reduceIte,
                maybeReturnSchedContextFast_eq]
            · next hG =>
              rw [notificationWaitOnCore_block_refused notifId tid executingCore st ntfn tcb hN hB
                hLk hNotW (by simpa using hG)]
        · next hLk =>
          rw [notificationWaitOnCore_eq_impl]
          simp only [notificationWaitOnCoreImpl, hN, hB, hLk]
    · next hN =>
      rw [notificationWaitOnCore_eq_impl]
      simp only [notificationWaitOnCoreImpl, hN]
      split <;> rfl
  · simp only [hFlow, Bool.false_eq_true, ↓reduceIte]

theorem notificationWaitCheckedArmR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate) (cap : Capability)
    (hWait : decoded.syscallId = .notificationWait) :
    notificationWaitCheckedArmR ctx tid executingCore cap =
      RefusalCarrying.ofKernel (dispatchWithCapChecked ctx decoded tid executingCore gate cap) := by
  funext st
  simp only [notificationWaitCheckedArmR, dispatchWithCapChecked, dispatchCapabilityOnly, hWait]
  cases cap.target with
  | object notifId =>
    by_cases hN : waitFindsNothing ctx (Syscall.wordReceiveBlocks (callerSyscallWord st tid)) st tid
        notifId = true
    · simp only [hN, ↓reduceIte, RefusalCarrying.ofKernel]
    simp only [Bool.not_eq_true] at hN
    dsimp only
    simp only [hN, Bool.false_eq_true, ↓reduceIte, notificationWaitGatedR_eq]
    simp only [RefusalCarrying.ofKernel, hN, Bool.false_eq_true, ↓reduceIte, completeSignalArm]
  | _ => rfl

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- The wait's taint step from the capability its operand resolved to: the
notification's taint — its words `wN`, captured before the arm — moves to the
waiter and the notification's is cleared (`syscallTaintPlan`'s
`.notificationWait` plan, `waitTaintStep_eq`). -/
@[inline] def waitTaintStepOfCap (cap : Capability) (tid : SeLe4n.ThreadId)
    (wN : TaintWords) (post : SystemState) : SystemState :=
  match cap.target with
  | .object nid => clearTaintAt (joinTaintAt post tid.toObjId wN) nid
  | _ => post

/-- The wait's taint step is the specification's, given source words that
decode to the pre-state's taint at the notification each capability names
(`hN`). -/
theorem waitTaintStep_eq (st : SystemState) (tid : SeLe4n.ThreadId)
    (decoded : SyscallDecodeResult) (hWait : decoded.syscallId = .notificationWait)
    (preEpoch : Nat) (preLength : Nat) (wN : Capability → TaintWords)
    (hN : ∀ cap, (wN cap).decode = st.declassificationTaint (capObjectId cap))
    (post : SystemState) :
    applySyscallTaintAfter (syscallTaintPlan st tid decoded) preEpoch preLength
        st.declassificationTaint post =
      (match syscallOperandCap? st tid decoded.capAddr with
        | some cap => waitTaintStepOfCap cap tid (wN cap) post
        | none => post) := by
  simp only [syscallTaintPlan, contentFlowClass, hWait, contentFlowEdges, replyRecvOperandFreeEdges, reduceCtorEq, ↓reduceIte, contentFlowClears,
    contentFlowBypassed]
  rcases syscallOperandCap? st tid decoded.capAddr with _ | cap
  · simp [applySyscallTaintAfter, syscallRecordsDeclassification,
      applyOrigination, applyTaintStep]
  · have h := hN cap
    cases hTgt : cap.target <;> simp only [capObjectId, hTgt] at h <;>
      simp [hTgt, waitTaintStepOfCap, waitTaintEdges, applySyscallTaintAfter,
        syscallRecordsDeclassification, applyOrigination, 
        applyTaintStep, joinTaintAt_toWords_of_decode _ _ h]

/-- The wait's slot check, gate, the capture of the notification's taint words
as scalars (`withTaintWordsAt`), arm and taint step on the capability its
operand resolved to, every refusal carrying the state it was handed
(`waitOperandArmThenTaintR_eq`). -/
@[inline] def waitOperandArmThenTaintR (ctx : LabelingContext) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (requiredRight : Option AccessRight)
    (operand : Option Capability) : RefusalCarrying Unit :=
  fun st =>
    match operand with
    | none => .error (.invalidCapability 0, st)
    | some cap =>
        if SeLe4n.Kernel.capTargetsReservedKernelObject cap then .error (.invalidCapability 0, st)
        else if !syscallTargetAccepted .notificationWait st cap then .error (.invalidCapability 0, st)
        else if cap.admitsRight requiredRight then
          withTaintWordsAt st (capObjectId cap) fun b0 b1 b2 b3 b4 b5 b6 b7 bc bs =>
          match notificationWaitCheckedArmR ctx tid executingCore cap st with
          | .error refusal => .error refusal
          | .ok ((), stPost) =>
              .ok ((), waitTaintStepOfCap cap tid ⟨b0, b1, b2, b3, b4, b5, b6, b7, bc, bs⟩ stPost)
        else .error (syscallMissingRightError .notificationWait, st)

theorem waitOperandArmThenTaintR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (gate : SyscallGate)
    (preEpoch : Nat) (preLength : Nat)
    (st : SystemState) (ref : CSpaceAddr)
    (hWait : decoded.syscallId = .notificationWait)
    (hRef : gate.lookupSlot st = .ok ref)
    (hOperand : syscallOperandCap? st tid decoded.capAddr = SystemState.lookupSlotCap st ref) :
    waitOperandArmThenTaintR ctx tid executingCore gate.requiredRight
        (SystemState.lookupSlotCap st ref) st =
      RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore gate none
        (syscallTaintPlan st tid decoded) preEpoch preLength st.declassificationTaint) st := by
  have hNR : decoded.syscallId ≠ .replyRecv := by rw [hWait]; decide
  simp only [dispatchCheckedArmThenTaint, RefusalCarrying.ofKernel,
    dispatchSyscallArmChecked_of_ne hNR,
    hWait, syscallInvokeTyped, syscallResolveCap, hRef]
  simp only [waitTaintStep_eq st tid decoded hWait _ _ (fun cap => st.taintWordsAt (capObjectId cap))
    (fun cap => decode_taintWordsAt st _), hOperand]
  generalize SystemState.lookupSlotCap st ref = operand
  rcases operand with _ | cap
  · rfl
  · simp only [waitOperandArmThenTaintR]
    by_cases hIdle : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true
    · simp only [hIdle, ↓reduceIte]
    · by_cases hType : syscallTargetAccepted .notificationWait st cap = false
      · simp only [hIdle, hType, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      replace hType : syscallTargetAccepted .notificationWait st cap = true := by simpa using hType
      by_cases hRight : cap.admitsRight gate.requiredRight = true
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true, withTaintWordsAt_eq,
          TaintWords.mk_fields]
        rw [notificationWaitCheckedArmR_eq ctx decoded tid executingCore gate cap hWait]
        simp only [RefusalCarrying.ofKernel]
        rcases dispatchWithCapChecked ctx decoded tid executingCore gate cap st with
          _ | ⟨⟨⟩, stPost⟩ <;> rfl
      · simp only [hIdle, hType, Bool.not_true, Bool.false_eq_true, hRight, ↓reduceIte, Bool.false_eq_true]

/-- Whether a resolved slot holds no capability user space may hold: an empty
slot, or a capability naming a reserved idle object.  The resolution
(`syscallResolveCap`) refuses either with `.invalidCapability`. -/
@[inline] def capHeldNone (c : Option Capability) : Bool :=
  match c with
  | none => true
  | some cap => SeLe4n.Kernel.capTargetsReservedKernelObject cap

/-- `dispatchSyscallChecked` for a syscall whose arm and taint step are given as
`arm`, refusing in the state it was handed.  It resolves the operand once, for
the gate and the taint step alike; then the caller's `xc` extra capabilities
are looked up (seL4's `lookupExtraCaps`, after `lookupCapAndSlot` and before
the arm's type and right checks), the first failure refused as
`.failedLookup false`; then a slot holding no capability user space may hold
is refused (`syscallResolveRefusal`: seL4's `lookupCapAndSlot` hands the null
capability on, and `decodeInvocation` refuses it); and `arm` is handed the
capability found.  The arm
captures the taint words its step reads from the state it is handed
(`withTaintWordsAt`, `dispatchOperandCheckedR_eq`).  It reads the decode only
through the operand address, the extra-capability count and the required
right, so the entry hands it all three straight from the register file and
builds no decode record. -/
@[inline] def dispatchOperandCheckedR (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat)
    (arm : Option Capability → RefusalCarrying Unit) : RefusalCarrying Unit :=
  fun st =>
    if !(st.scheduler.currentOnCore executingCore).isEqSome tid then .error (.illegalState, st)
    else
    match st.getObject? tid.toObjId with
    | some (.tcb tcb) =>
      lookupSlotK tcb capAddr st
        (fun t a b c => .error (.lookupRefused t a b c, st))
        (fun cnode slot =>
          let c := SystemState.lookupSlotCap st { cnode := cnode, slot := slot }
          match extraCapsLookupFault? st tcb xc with
          | some (_, f) => .error (.failedLookup false f, st)
          | none => if capHeldNone c then .error (.invalidCapability 0, st) else arm c st)
    | some _ => .error (.illegalState, st)
    | none   => .error (.objectNotFound, st)

/-- **The state a refusal of `dispatchOperandCheckedR` reports**, given the one
`armReport` names for each capability the operand resolves to: that, once the
caller is current, a thread, its operand resolves to a capability it may hold
and its extra capabilities resolve; the state it was handed otherwise, since
every refusal before the arm writes nothing. -/
noncomputable def operandReport (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat)
    (armReport : Option Capability → SystemState → SystemState) (st : SystemState) :
    SystemState :=
  if st.scheduler.currentOnCore executingCore ≠ some tid then st
  else
  match st.getObject? tid.toObjId with
  | some (.tcb tcb) =>
    match lookupSlot tcb capAddr st with
    | .ok ref =>
      if capHeldNone (SystemState.lookupSlotCap st ref) then st
      else
        match extraCapsLookupFault? st tcb xc with
        | some _ => st
        | none => armReport (SystemState.lookupSlotCap st ref) st
    | .error _ => st
  | _ => st

/-- An arm reporting the state it was handed leaves the operand's report there. -/
theorem operandReport_self (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) (st : SystemState) :
    operandReport capAddr tid executingCore xc (fun _ s => s) st = st := by
  unfold operandReport
  split
  · rfl
  · split
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl
    · rfl

/-- `dispatchOperandCheckedR` is `dispatchSyscallChecked`, at one state, its
refusals reporting `operandReport`, given an `arm` that is the specification's
arm and taint step at that state on every capability the operand resolves to,
its refusals reporting `armReport` (`hArm`).  An address that does not resolve
is refused by the gate's resolution, and the arm owns every check after it. -/
theorem dispatchOperandCheckedR_eq_reporting_at (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (arm : Option Capability → RefusalCarrying Unit)
    (armReport : Option Capability → SystemState → SystemState)
    (hNotYield : decoded.syscallId ≠ .yield)
    (st : SystemState)
    (hArm : ∀ (tcb : TCB) (ref : CSpaceAddr),
      st.getObject? tid.toObjId = some (.tcb tcb) →
      lookupSlot tcb decoded.capAddr st = .ok ref →
      arm (SystemState.lookupSlotCap st ref) st =
        RefusalCarrying.ofKernelReporting (armReport (SystemState.lookupSlotCap st ref))
          (dispatchCheckedArmThenTaint ctx decoded tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
          (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
          st.declassificationAudit.length st.declassificationTaint) st)
    (hOrder : ∀ (tcb : TCB), st.getObject? tid.toObjId = some (.tcb tcb) →
      decoded.syscallId ≠ .replyRecv ∨
      replyRecvAnsweringReply? ctx
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr,
          requiredRight := syscallRequiredRight decoded.syscallId } decoded tid st = none ∨
      ∃ epId, replyRecvReceiveEndpoint ctx
        { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr,
          requiredRight := syscallRequiredRight decoded.syscallId } tid st = .ok epId) :
    dispatchOperandCheckedR decoded.capAddr tid executingCore
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) arm st =
      RefusalCarrying.ofKernelReporting
        (operandReport decoded.capAddr tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) armReport)
        (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  rw [dispatchSyscallChecked_eq_impl]
  simp only [dispatchOperandCheckedR, RefusalCarrying.ofKernelReporting, dispatchSyscallCheckedImpl,
    operandReport]
  by_cases hCur : st.scheduler.currentOnCore executingCore = some tid
  · have hIs : (st.scheduler.currentOnCore executingCore).isEqSome tid = true :=
      (threadId_isEqSome_iff _ _).2 hCur
    have hNot : ¬ (st.scheduler.currentOnCore executingCore ≠ some tid) := fun h => h hCur
    rw [if_neg (by simp only [hIs, Bool.not_true, Bool.false_eq_true, not_false_eq_true]),
      if_neg hNot, if_neg hNot, if_neg hNotYield]
    split
    · next tcb hTcb =>
      simp only [hTcb]
      rw [dispatchCheckedImplArm_of_entryOrder (hOrder tcb hTcb), dispatchCheckedArmThenTaintFused_eq]
      rw [lookupSlotK_eq]
      have hXf : decodedExtraCapsFault? st tid decoded =
          extraCapsLookupFault? st tcb (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) :=
        callerExtraCapsFault?_of_tcb hTcb _
      have hXfR : decoded.syscallId = .replyRecv →
          extraCapsLookupFault? st tcb
            (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) = none := by
        intro hSid
        rw [← hXf]
        unfold decodedExtraCapsFault?
        exact callerExtraCapsFault?_receive st tid _ _ (by rw [hSid]; rfl)
      have hA := fun xf (hx : decoded.syscallId = .replyRecv → xf = none) =>
        dispatchSyscallArmChecked_of_entryOrder (executingCore := executingCore) (xf := xf)
          (hOrder tcb hTcb) hx
      rw [hXf]
      rcases hRef : lookupSlot tcb decoded.capAddr st with
        f | ⟨cn, sl⟩
      · simp only [dispatchCheckedArmThenTaint, hA _ hXfR, syscallInvokeTyped, syscallResolveCap,
          SyscallGate.lookupSlot_mk, hRef, KernelError.lookupRefused_word]
        cases extraCapsLookupFault? st tcb
          (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) <;> rfl
      · dsimp only
        cases hX : extraCapsLookupFault? st tcb (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) with
        | some p =>
          obtain ⟨a, f⟩ := p
          have hXs : decoded.syscallId = .replyRecv → some (a, f) = none := fun h =>
            hX ▸ hXfR h
          simp only [dispatchCheckedArmThenTaint, hA _ hXs, syscallInvokeTyped, syscallResolveCap,
            SyscallGate.lookupSlot_mk, hRef]
          cases SystemState.lookupSlotCap st { cnode := cn, slot := sl } with
          | none => simp [syscallResolveRefusal, capHeldNone]
          | some cap =>
            by_cases hRes : SeLe4n.Kernel.capTargetsReservedKernelObject cap = true <;>
              simp [hRes, syscallResolveRefusal, capHeldNone]
        | none =>
          dsimp only
          by_cases hN : capHeldNone (SystemState.lookupSlotCap st { cnode := cn, slot := sl }) = true
          · rw [if_pos hN, if_pos hN]
            simp only [dispatchCheckedArmThenTaint, hA none (fun _ => rfl), syscallInvokeTyped,
              syscallResolveCap, SyscallGate.lookupSlot_mk, hRef]
            revert hN
            cases SystemState.lookupSlotCap st { cnode := cn, slot := sl } with
            | none => intro _; rfl
            | some cap =>
              intro hN
              simp only [capHeldNone] at hN
              simp only [hN, ↓reduceIte]
          · rw [if_neg hN, if_neg hN]
            have h := hArm tcb ⟨cn, sl⟩ hTcb hRef
            simp only [RefusalCarrying.ofKernelReporting] at h
            exact h
    · next o hNo hTcb =>
      simp only [hTcb]
      cases o <;> first | rfl | exact absurd rfl (hNo _)
    · next hTcb => simp only [hTcb]
  · have hIs : (st.scheduler.currentOnCore executingCore).isEqSome tid = false := by
      cases h : (st.scheduler.currentOnCore executingCore).isEqSome tid
      · rfl
      · exact absurd ((threadId_isEqSome_iff _ _).1 h) hCur
    rw [if_pos (by simp only [hIs, Bool.not_false]), if_pos hCur, if_pos hCur]

/-- `dispatchOperandCheckedR` is `dispatchSyscallChecked`, at one state, given an
`arm` that is the specification's arm and taint step at that state on every
capability the operand resolves to (`hArm`): the reporting form, every arm
reporting the state it was handed (`dispatchOperandCheckedR_eq_reporting_at`,
`operandReport_self`). -/
theorem dispatchOperandCheckedR_eq_at (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (arm : Option Capability → RefusalCarrying Unit)
    (hNotYield : decoded.syscallId ≠ .yield)
    (st : SystemState)
    (hArm : ∀ (tcb : TCB) (ref : CSpaceAddr),
      st.getObject? tid.toObjId = some (.tcb tcb) →
      lookupSlot tcb decoded.capAddr st = .ok ref →
      arm (SystemState.lookupSlotCap st ref) st =
        RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
          (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
          st.declassificationAudit.length st.declassificationTaint) st)
    (hNR : decoded.syscallId ≠ .replyRecv) :
    dispatchOperandCheckedR decoded.capAddr tid executingCore
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) arm st =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) st := by
  rw [dispatchOperandCheckedR_eq_reporting_at ctx decoded tid executingCore arm (fun _ s => s)
    hNotYield st (fun tcb ref hT hR => hArm tcb ref hT hR) (fun _ _ => Or.inl hNR),
    RefusalCarrying.ofKernelReporting_of_fixed _ (operandReport_self _ _ _ _ st)]

/-- `dispatchOperandCheckedR` is `dispatchSyscallChecked`, given an `arm` that is
the specification's arm and taint step on every capability the operand resolves
to (`hArm`) (`dispatchOperandCheckedR_eq_at`). -/
theorem dispatchOperandCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (arm : Option Capability → RefusalCarrying Unit)
    (hNotYield : decoded.syscallId ≠ .yield)
    (hArm : ∀ (st : SystemState) (tcb : TCB) (ref : CSpaceAddr),
      st.getObject? tid.toObjId = some (.tcb tcb) →
      lookupSlot tcb decoded.capAddr st = .ok ref →
      arm (SystemState.lookupSlotCap st ref) st =
        RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
          (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
          st.declassificationAudit.length st.declassificationTaint) st)
    (hNR : decoded.syscallId ≠ .replyRecv) :
    dispatchOperandCheckedR decoded.capAddr tid executingCore
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) arm =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) := by
  funext st
  exact dispatchOperandCheckedR_eq_at ctx decoded tid executingCore arm hNotYield st
    (hArm st) hNR

/-- **Two arms behind one operand check**: the dispatch answers alike for both,
or it reaches the arm, on the capability the operand resolves to, for both. -/
theorem dispatchOperandCheckedR_arm_cases (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat)
    (arm arm' : Option Capability → RefusalCarrying Unit) (st : SystemState) :
    dispatchOperandCheckedR capAddr tid executingCore xc arm st =
        dispatchOperandCheckedR capAddr tid executingCore xc arm' st ∨
      ∃ tcb ref, st.getObject? tid.toObjId = some (.tcb tcb) ∧ lookupSlot tcb capAddr st = .ok ref ∧
        dispatchOperandCheckedR capAddr tid executingCore xc arm st =
          arm (SystemState.lookupSlotCap st ref) st ∧
        dispatchOperandCheckedR capAddr tid executingCore xc arm' st =
          arm' (SystemState.lookupSlotCap st ref) st := by
  simp only [dispatchOperandCheckedR, lookupSlotK_eq]
  split
  · exact .inl rfl
  split
  · next tcb hT =>
    cases hR : lookupSlot tcb capAddr st with
    | error f => exact .inl rfl
    | ok ref =>
      dsimp only
      split
      · exact .inl rfl
      split
      · exact .inl rfl
      · exact .inr ⟨tcb, ref, hT, hR, rfl, rfl⟩
  · exact .inl rfl
  · exact .inl rfl

/-- WS-SX SX53.3 part 2 (D94): **the operand check keeps an arm's agreement**:
`dispatchOperandCheckedR_eq_at` for an arm that agrees with the specification's
arm, so may answer an internal code with the state the specification commits;
the dispatch then agrees with `dispatchSyscallChecked`. -/
theorem dispatchOperandCheckedR_agrees_at (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (arm : Option Capability → RefusalCarrying Unit)
    (hNotYield : decoded.syscallId ≠ .yield)
    (st : SystemState)
    (hArm : ∀ (tcb : TCB) (ref : CSpaceAddr),
      st.getObject? tid.toObjId = some (.tcb tcb) →
      lookupSlot tcb decoded.capAddr st = .ok ref →
      RefusalCarrying.Agrees st (arm (SystemState.lookupSlotCap st ref) st)
        (dispatchCheckedArmThenTaint ctx decoded tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
          (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
          st.declassificationAudit.length st.declassificationTaint st))
    (hNR : decoded.syscallId ≠ .replyRecv) :
    RefusalCarrying.Agrees st
      (dispatchOperandCheckedR decoded.capAddr tid executingCore
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) arm st)
      (dispatchSyscallChecked ctx decoded tid executingCore st) := by
  by_cases hAll : ∀ (tcb : TCB) (ref : CSpaceAddr),
      st.getObject? tid.toObjId = some (.tcb tcb) →
      lookupSlot tcb decoded.capAddr st = .ok ref →
      arm (SystemState.lookupSlotCap st ref) st =
        RefusalCarrying.ofKernel (dispatchCheckedArmThenTaint ctx decoded tid executingCore
          { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId } none
          (syscallTaintPlan st tid decoded) st.declassificationAuditEpoch
          st.declassificationAudit.length st.declassificationTaint) st
  · exact RefusalCarrying.agrees_of_eq
      (dispatchOperandCheckedR_eq_at ctx decoded tid executingCore arm hNotYield st hAll hNR)
  · simp only [Classical.not_forall] at hAll
    obtain ⟨tcb, ref, hT, hR, hNe⟩ := hAll
    rcases hArm tcb ref hT hR with hL | ⟨c, s, hc, hArmR, hSpec⟩
    · exact absurd (by rw [hL]; unfold RefusalCarrying.ofKernel; split <;> simp_all) hNe
    -- the constant arm answering the committed state is the specification's arm here
    have hConst := dispatchOperandCheckedR_eq_at ctx decoded tid executingCore
      (fun _ _ => .ok ((), s)) hNotYield st (by
        intro tcb' ref' hT' hR'
        rw [hT] at hT'
        cases hT'
        rw [hR] at hR'
        cases hR'
        simp only [RefusalCarrying.ofKernel, hSpec]) hNR
    rcases dispatchOperandCheckedR_arm_cases decoded.capAddr tid executingCore
        (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) arm
        (fun _ _ => .ok ((), s)) st with hEq | ⟨tcb', ref', hT', hR', h1, h2⟩
    · exact RefusalCarrying.agrees_of_eq (hEq.trans hConst)
    · rw [hT] at hT'
      cases hT'
      rw [hR] at hR'
      cases hR'
      right
      refine ⟨c, s, hc, h1.trans hArmR, ?_⟩
      have h3 := h2.symm.trans hConst
      unfold RefusalCarrying.ofKernel at h3
      split at h3
      · cases h3
      · next v hv => cases h3; exact hv

/-- The operand a dispatch resolves is the one the taint plan reads. -/
theorem syscallOperandCap?_of_resolved (st : SystemState) (tid : SeLe4n.ThreadId)
    (capAddr : SeLe4n.CPtr) (tcb : TCB) (ref : CSpaceAddr)
    (hTcb : st.getObject? tid.toObjId = some (.tcb tcb))
    (hRef : lookupSlot tcb capAddr st = .ok ref) :
    syscallOperandCap? st tid capAddr = SystemState.lookupSlotCap st ref := by
  simp only [SystemState.getObject?_eq_getElem] at hTcb
  simp only [syscallOperandCap?, SystemState.getTcb?, hTcb, hRef]

/-- The signal's dispatch: `dispatchOperandCheckedR` with the signal's arm
(`dispatchSignalCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchSignalCheckedR (ctx : LabelingContext)
    (capAddr : SeLe4n.CPtr) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (signalOperandArmThenTaintR ctx tid executingCore
      (syscallRequiredRight .notificationSignal))

theorem dispatchSignalCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId)
    (hSig : decoded.syscallId = .notificationSignal) :
    dispatchSignalCheckedR ctx decoded.capAddr tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) := by
  apply dispatchOperandCheckedR_eq ctx decoded tid executingCore _ (by rw [hSig]; decide)
    (hNR := by rw [hSig]; decide)
  intro st tcb ref hTcb hRef
  rw [syscallTaintPlan_eq_signalTaintPlanOf st tid decoded hSig,
    syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef]
  have hArm := signalOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref hSig hRef
  simp only [hSig] at hArm ⊢
  exact hArm

/-- The wait's dispatch: `dispatchOperandCheckedR` with the wait's arm
(`dispatchWaitCheckedR_eq`).

A specification: the compiled entry runs the arm out of line
(`syscallEntryRoutedK`), so no code is generated for it. -/
noncomputable def dispatchWaitCheckedR (ctx : LabelingContext) (capAddr : SeLe4n.CPtr)
    (tid : SeLe4n.ThreadId) (executingCore : Concurrency.CoreId) (xc : Nat) : RefusalCarrying Unit :=
  dispatchOperandCheckedR capAddr tid executingCore xc
    (waitOperandArmThenTaintR ctx tid executingCore (syscallRequiredRight .notificationWait))

theorem dispatchWaitCheckedR_eq (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (tid : SeLe4n.ThreadId)
    (executingCore : Concurrency.CoreId)
    (hWait : decoded.syscallId = .notificationWait) :
    dispatchWaitCheckedR ctx decoded.capAddr tid executingCore (syscallExtraCapCount decoded.syscallId decoded.msgInfo.extraCaps) =
      RefusalCarrying.ofKernel (dispatchSyscallChecked ctx decoded tid executingCore) := by
  apply dispatchOperandCheckedR_eq ctx decoded tid executingCore _ (by rw [hWait]; decide)
    (hNR := by rw [hWait]; decide)
  intro st tcb ref hTcb hRef
  have hArm := waitOperandArmThenTaintR_eq ctx decoded tid executingCore
    { callerId := tid, cspaceRootCap := tcb.cspaceRootCap, capAddr := decoded.capAddr, requiredRight := syscallRequiredRight decoded.syscallId }
    st.declassificationAuditEpoch st.declassificationAudit.length
    st ref hWait hRef (syscallOperandCap?_of_resolved st tid _ tcb ref hTcb hRef)
  simp only [hWait] at hArm ⊢
  exact hArm

/-- WS-ZA ZA4.3: core `c`'s scheduling point as the total function it is
(`scheduleEffectiveOnCore_ne_error`); the refusal arm is unreachable. -/
noncomputable def scheduleEffectiveOnCoreTotal (st : SystemState) (c : Concurrency.CoreId) :
    SystemState :=
  match h : scheduleEffectiveOnCore st c with
  | .ok st' => st'
  | .error e => absurd h (scheduleEffectiveOnCore_ne_error st c e)

theorem scheduleEffectiveOnCoreTotal_eq (st : SystemState) (c : Concurrency.CoreId) :
    scheduleEffectiveOnCore st c = .ok (scheduleEffectiveOnCoreTotal st c) := by
  unfold scheduleEffectiveOnCoreTotal
  split
  · next st' h => exact h
  · next e h => exact absurd h (scheduleEffectiveOnCore_ne_error st c e)

/-- WS-ZA ZA4.5: the compiled `scheduleEffectiveOnCoreTotal`.  The state is
returned as it is, with no `Except` cell around it; the dispatched thread
leaves the run queue through its TCB links (`runRemoveOnCore`) and becomes current as
its code in the core's slot.  The two arms that
return `st` unchanged are the refusals the scheduling point never takes
(`scheduleEffectiveOnCore_ne_error`).  Proven equal
(`scheduleEffectiveOnCoreTotal_eq_impl`). -/
def scheduleEffectiveOnCoreTotalImpl (st : SystemState) (c : Concurrency.CoreId) :
    SystemState :=
  let k := chooseThreadEffectiveOnCoreCode st c
  if k = 0 then (idleFallbackOnCore (saveOutgoingContextOnCore st c) c).clearReschedulePendingOnCore c
  else
      let tid : SeLe4n.ThreadId := ⟨k⟩
      match st.getTcb? tid with
      | some tcb =>
          if tcb.domain = (st.scheduler.activeDomainOnCore c) then
            let stSaved := saveOutgoingContextOnCore st c
            let stDequeued := stSaved.runRemoveOnCore c tid
            let stRestored := restoreIncomingContextOnCore stDequeued c tid
            { stRestored with scheduler := (stRestored.scheduler.setCurrentOnCore c (some tid))
              |>.clearReschedulePendingOnCore c }
          else st
      | none => st

@[csimp] theorem scheduleEffectiveOnCoreTotal_eq_impl :
    @scheduleEffectiveOnCoreTotal = @scheduleEffectiveOnCoreTotalImpl := by
  funext st c
  apply Except.ok.inj (ε := KernelError)
  rw [← scheduleEffectiveOnCoreTotal_eq, scheduleEffectiveOnCore_eq_impl]
  have hne := scheduleEffectiveOnCore_ne_error st c
  rw [scheduleEffectiveOnCore_eq_impl] at hne
  unfold scheduleEffectiveOnCoreImpl at hne ⊢
  unfold scheduleEffectiveOnCoreTotalImpl
  dsimp only at hne ⊢
  generalize chooseThreadEffectiveOnCoreCode st c = k at hne ⊢
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]
  · simp only [hk0, ↓reduceIte] at hne ⊢
    cases hT : st.getTcb? ⟨k⟩ with
    | none => rw [hT] at hne; exact absurd rfl (hne _)
    | some tcb =>
      rw [hT] at hne
      simp only at hne ⊢
      split
      · try simp only
      · next h => rw [if_neg h] at hne; exact absurd rfl (hne _)

/-- WS-ZA ZA4.3: the yield on core `c`, refusing in the state it was handed
(`yieldOnCoreR_eq`).  Its refusals are the three lookups before the charge
writes (no caller, no TCB, no SchedContext), and the scheduling point after the
charge cannot refuse, so the state goes to the charge and nothing keeps it.
The bound arm reads the caller's scheduling parameters before the charge
consumes the state (D1), as their three parts (WS-ZA ZA6.3): the key as a
triple (`effectiveSchedParams`) has its arms joined by the compiler into a
built pair of pairs, so the parts go to the key hook's parts form
(`markKeyChangeParts`, `markKeyChangeFor_eq_parts`). -/
@[inline] def yieldOnCoreR (st : SystemState) (c : Concurrency.CoreId) :
    Except (KernelError × SystemState) SystemState :=
  match st.scheduler.currentOnCore c with
  | none => .error (.illegalState, st)
  | some tid =>
    match st.getTcbWitnessed? tid with
    | none => .error (.schedulerInvariantViolation, st)
    | some ⟨tcb, hTcb⟩ =>
      match tcb.schedContextBinding with
      | .unbound => .ok (scheduleEffectiveOnCoreTotal (sliceExpireOnCore st c tid tcb hTcb) c)
      | .bound scId | .donated scId _ =>
        match st.getSchedContextWitnessed? scId with
        | some ⟨sc, hSc⟩ =>
          let d := tcb.deadline
          .ok (scheduleEffectiveOnCoreTotal (markKeyChangeParts
            (spendBudgetOnCore st c tid scId sc hSc st.machine.timer sc.budget.word) tid
            tcb.boostedPriority d tcb.domain) c)
        | none => .error (.missingSchedContext, st)

theorem yieldOnCoreR_eq (st : SystemState) (c : Concurrency.CoreId) :
    yieldOnCoreR st c =
      match yieldOnCore st c with
      | .error e => .error (e, st)
      | .ok st' => .ok st' := by
  unfold yieldOnCoreR yieldOnCore yieldChargeOnCore
  cases st.scheduler.currentOnCore c with
  | none => rfl
  | some tid =>
    simp only
    cases st.getTcbWitnessed? tid with
    | none => rfl
    | some p =>
      obtain ⟨tcb, hTcb⟩ := p
      simp only
      cases tcb.schedContextBinding with
      | unbound => simp only [scheduleEffectiveOnCoreTotal_eq]
      | bound scId =>
        simp only
        cases st.getSchedContextWitnessed? scId with
        | none => rfl
        | some q =>
          obtain ⟨sc, hSc⟩ := q
          simp only [scheduleEffectiveOnCoreTotal_eq, markKeyChangeFor_eq_parts,
            effectiveSchedParams_eq_parts]
      | donated scId _ =>
        simp only
        cases st.getSchedContextWitnessed? scId with
        | none => rfl
        | some q =>
          obtain ⟨sc, hSc⟩ := q
          simp only [scheduleEffectiveOnCoreTotal_eq, markKeyChangeFor_eq_parts,
            effectiveSchedParams_eq_parts]

end SeLe4n.Kernel
