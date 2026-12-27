/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.Operations.DonationRefusal
import SeLe4n.Kernel.IPC.Operations.UnheldContextPop
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyDispatch

/-!
# The reply pop's refusal, read before it writes

WS-SX SX53.3 (checks-first): the refusal the reply's donation pop answers
(`applyReplyDonationOnCore`), read off the state it is handed, before any
write: the unheld pops' refusals (`returnUnheldSchedContext`,
`severUnheldSchedContext`) here, beside the donated and held pops' in
`DonationRefusal`.  Every read a pop makes after one of its own writes asks
only whether an object of a kind still stands at an id, and each write stores
an object of the kind already there, so the answer is the pre-state's.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The refusal `returnUnheldSchedContext` answers**, read off the state it
is handed: its guards before its first write, then whether the popped head's
predecessor is a reply object and the owner a thread. -/
noncomputable def returnUnheldRefusal? (st : SystemState) (scId : SeLe4n.SchedContextId)
    (owner : SeLe4n.ThreadId) (newOwner? : Option SeLe4n.ThreadId) : Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if sc.boundThreadCode != 0 then some .illegalState
    else if scId.word == 0 then some .illegalState
    else if !outerCallerAcceptable st owner owner newOwner? then some (.invalidArgument 0)
    else if !donationRecipientAcceptable st owner then some (.invalidArgument 0)
    else
    match donationHeadOf? st scId sc with
    | .error e => some e
    | .ok head? =>
      if (match head? with
          | some ⟨_, r⟩ => (match r.prev with
                            | some p => (st.getReply? p).isSome
                            | none => true)
          | none => true) = false then some .objectNotFound
      else if (lookupTcb st owner).isNone then some .objectNotFound
      else none
  | none => some .objectNotFound

theorem returnUnheldSchedContext_refusal (st : SystemState) (scId : SeLe4n.SchedContextId)
    (owner : SeLe4n.ThreadId) (newOwner? : Option SeLe4n.ThreadId) :
    refusalOf (returnUnheldSchedContext st scId owner newOwner?) =
      returnUnheldRefusal? st scId owner newOwner? := by
  unfold returnUnheldSchedContext returnUnheldRefusal?
  cases hSc : st.getSchedContext? scId with
  | none => rfl
  | some sc =>
    have hO : st.objects[scId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    dsimp only
    by_cases h1 : (sc.boundThreadCode != 0) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h0 : (scId.word == 0) = true
    · rw [ite_eq_left h0, ite_eq_left h0]; rfl
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h2 : (!outerCallerAcceptable st owner owner newOwner?) = true
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : (!donationRecipientAcceptable st owner) = true
    · rw [ite_eq_left h3, ite_eq_left h3]; rfl
    rw [ite_eq_right h3, ite_eq_right h3]
    cases hH : donationHeadOf? st scId sc with
    | error e => rfl
    | ok head? =>
      dsimp only
      rw [(storeObject_eq_storedState _ _ _)]
      dsimp only
      have k1 := lookupTcb_isSome_storedState (o := .schedContext
        (donationReturnSchedContext sc owner (head?.bind fun p => p.2.prev))) hO rfl
      cases head? with
      | none =>
        simp only [storeDonationHeadPop_none, ite_eq_right (by simp : ¬ (true = false))]
        split
        · next hL =>
          have := k1 owner; rw [hL] at this
          rw [ite_eq_left (by simpa using this.symm)]; rfl
        next ct hL =>
        have e1 := k1 owner; rw [hL] at e1
        rw [ite_eq_right (by cases hq : lookupTcb st owner <;> simp_all)]
        rw [(storeObject_eq_storedState _ _ _)]; rfl
      | some hd =>
        obtain ⟨rid, r⟩ := hd
        have hR : st.getReply? rid = some r := by
          unfold donationHeadOf? at hH
          split at hH
          · cases hH
          · split at hH
            · split at hH
              · cases hH
              · cases hH; assumption
            · cases hH
        have hRO : st.objects[rid.toObjId]? = some (.reply r) := by
          unfold SystemState.getReply? at hR; split at hR <;> simp_all
        simp only [storeDonationHeadPop_some, storeDonationHeadClear_some]
        rw [getReply?_storedState_nonReply (fun _ h => by cases h) (fun _ h => by cases h) hO, hR]
        dsimp only
        rw [(storeObject_eq_storedState _ _ _)]; dsimp only
        have kA : kindsAgree _ st := (kindsAgree_storedState (o := .reply { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) (o0 := .reply r)
          (by
            rw [storedState_getElem?, ite_eq_right]; exact hRO
            intro hE; have := eq_of_beq hE; rw [this] at hO; rw [hO] at hRO; cases hRO) rfl).trans
          (kindsAgree_storedState (o := .schedContext (donationReturnSchedContext sc owner
            ((some ⟨rid, r⟩ : Option StackFrame).bind fun p => p.reply.prev))) hO rfl)
        obtain ⟨q, hP⟩ : ∃ q, r.prev = q := ⟨_, rfl⟩
        cases q with
        | none =>
          simp only [hP, storeReplyReHead_none]
          rw [ite_eq_right (by simp)]
          split
          · next hL =>
            have := kA.lookupTcb owner; rw [hL] at this
            rw [ite_eq_left (by cases hq : lookupTcb st owner <;> simp_all)]; rfl
          next ct hL =>
          have e1 := kA.lookupTcb owner; rw [hL] at e1
          rw [ite_eq_right (by cases hq : lookupTcb st owner <;> simp_all)]
          rw [(storeObject_eq_storedState _ _ _)]; rfl
        | some p =>
          simp only [hP, storeReplyReHead_some]
          split
          · next e hE =>
            split at hE
            · rw [(storeObject_eq_storedState _ _ _)] at hE; cases hE
            next hPn =>
            cases hE
            have := kA.getReply? p; rw [hPn] at this
            rw [ite_eq_left (by cases hq : st.getReply? p <;> simp_all)]; rfl
          next st2 hE =>
          split at hE
          · next rp hPs =>
            rw [(storeObject_eq_storedState _ _ _)] at hE; cases hE
            have hp := kA.getReply? p; rw [hPs] at hp
            rw [ite_eq_right (by cases hq : st.getReply? p <;> simp_all)]
            have kX := (kindsAgree_storedState (o := .reply { rp with nextFrameCode := 0, headOfCode := scId.word }) (o0 := .reply rp)
              (getReply?_some_objects hPs) rfl).trans kA
            split
            · next hL =>
              have := kX.lookupTcb owner; rw [hL] at this
              rw [ite_eq_left (by cases hq : lookupTcb st owner <;> simp_all)]; rfl
            next ct hL =>
            have e1 := kX.lookupTcb owner; rw [hL] at e1
            rw [ite_eq_right (by cases hq : lookupTcb st owner <;> simp_all)]
            rw [(storeObject_eq_storedState _ _ _)]; rfl
          · cases hE

/-- **The refusal `severUnheldSchedContext` answers**, read off the state it is
handed: the context's guard, its head, and whether the popped head's
predecessor is a reply object. -/
noncomputable def severUnheldRefusal? (st : SystemState) (scId : SeLe4n.SchedContextId) : Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if sc.boundThreadCode != 0 then some .illegalState
    else
    match donationHeadOf? st scId sc with
    | .error e => some e
    | .ok head? =>
      if (match head? with
          | some ⟨_, r⟩ => (match r.prev with
                            | some p => (st.getReply? p).isSome
                            | none => true)
          | none => true) = false then some .objectNotFound
      else none
  | none => some .objectNotFound

theorem severUnheldSchedContext_refusal (st : SystemState) (scId : SeLe4n.SchedContextId)
    (newOwner? : Option SeLe4n.ThreadId) :
    refusalOf (severUnheldSchedContext st scId newOwner?) = severUnheldRefusal? st scId := by
  rw [severUnheldSchedContext_eq_store]
  unfold severUnheldRefusal?
  cases hSc : st.getSchedContext? scId with
  | none => rfl
  | some sc =>
    have hO : st.objects[scId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    dsimp only
    by_cases h1 : (sc.boundThreadCode != 0) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    cases hH : donationHeadOf? st scId sc with
    | error e => rfl
    | ok head? =>
      dsimp only
      rw [(storeObject_eq_storedState _ _ _)]
      dsimp only
      cases head? with
      | none => simp only [storeDonationHeadPop_none, ite_eq_right (by simp : ¬ (true = false))]; rfl
      | some hd =>
        obtain ⟨rid, r⟩ := hd
        have hR : st.getReply? rid = some r := by
          unfold donationHeadOf? at hH
          split at hH
          · cases hH
          · split at hH
            · split at hH
              · cases hH
              · cases hH; assumption
            · cases hH
        have hRO : st.objects[rid.toObjId]? = some (.reply r) := by
          unfold SystemState.getReply? at hR; split at hR <;> simp_all
        simp only [storeDonationHeadPop_some, storeDonationHeadClear_some]
        rw [getReply?_storedState_nonReply (fun _ h => by cases h) (fun _ h => by cases h) hO, hR]
        dsimp only
        rw [(storeObject_eq_storedState _ _ _)]; dsimp only
        have kA : kindsAgree _ st := (kindsAgree_storedState (o := .reply { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) (o0 := .reply r)
          (by
            rw [storedState_getElem?, ite_eq_right]; exact hRO
            intro hE; have := eq_of_beq hE; rw [this] at hO; rw [hO] at hRO; cases hRO) rfl).trans
          (kindsAgree_storedState (o := .schedContext (donationSeverSchedContext sc
            ((some ⟨rid, r⟩ : Option StackFrame).bind fun p => p.reply.prev))) hO rfl)
        obtain ⟨q, hP⟩ : ∃ q, r.prev = q := ⟨_, rfl⟩
        cases q with
        | none => simp only [hP, storeReplyReHead_none]; rw [ite_eq_right (by simp)]; rfl
        | some p =>
          simp only [hP, storeReplyReHead_some]
          have hp := kA.getReply? p
          cases hq : SystemState.getReply? _ p with
          | none =>
            rw [hq] at hp
            rw [ite_eq_left (by cases hq0 : st.getReply? p <;> simp_all)]; rfl
          | some rp =>
            rw [hq] at hp
            rw [ite_eq_right (by cases hq0 : st.getReply? p <;> simp_all)]
            dsimp only
            rw [(storeObject_eq_storedState _ _ _)]; rfl

/-- **The refusal the reply's donation pop answers** (`applyReplyDonationOnCore`),
read off the state it is handed: the frame's holder, the stack's outer caller,
then the donated, held or unheld pop's own refusal. -/
noncomputable def replyPopRefusal? (st : SystemState) (rid : SeLe4n.ReplyId) (target : SeLe4n.ThreadId) :
    Option KernelError :=
  match replyFrameHeadHolder? st rid with
  | none =>
    match replyFrameHeadContext? st rid with
    | none => none
    | some scId =>
      match replyStackOuterCaller? st scId with
      | .error e => some e
      | .ok n =>
        if donationRecipientAcceptable st target then returnUnheldRefusal? st scId target n
        else severUnheldRefusal? st scId
  | some (scId, holder) =>
    match SeLe4n.ThreadId.toValid? holder with
    | none => some (.invalidArgument 0)
    | some _ =>
      match replyStackOuterCaller? st scId with
      | .error e => some e
      | .ok n =>
        if donationRecipientAcceptable st target then returnDonatedRefusal? st holder scId target n
        else keepDonatedRefusal? st holder scId n

theorem applyReplyDonationOnCore_refusal (st : SystemState) (rid : SeLe4n.ReplyId)
    (tv : SeLe4n.ValidThreadId) (home : Concurrency.CoreId) (keep : Bool) (core : Concurrency.CoreId) :
    refusalOf (applyReplyDonationOnCore st rid tv home keep core) =
      replyPopRefusal? st rid tv.val := by
  unfold applyReplyDonationOnCore replyPopRefusal?
  cases hH : replyFrameHeadHolder? st rid with
  | none =>
    dsimp only
    unfold popUnheldReplyHead
    cases hC : replyFrameHeadContext? st rid with
    | none => rfl
    | some scId =>
      dsimp only
      by_cases hA : donationRecipientAcceptable st tv.val = true
      · rw [ite_eq_left hA]
        unfold returnUnheldSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [ite_eq_left hA, ← returnUnheldSchedContext_refusal]
          cases returnUnheldSchedContext st scId tv.val n <;> rfl
      · rw [ite_eq_right hA]
        unfold severUnheldSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [ite_eq_right hA, ← severUnheldSchedContext_refusal st scId n]
  | some p =>
    obtain ⟨scId, holder⟩ := p
    dsimp only
    cases hV : SeLe4n.ThreadId.toValid? holder with
    | none => rfl
    | some hv =>
      have hvv : hv.val = holder := SeLe4n.ThreadId.toValid?_some_val_eq holder hv hV
      dsimp only
      by_cases hA : donationRecipientAcceptable st tv.val = true
      · rw [ite_eq_left hA]
        unfold returnDonatedSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [ite_eq_left hA, ← returnDonatedSchedContext_refusal, hvv]
          cases returnDonatedSchedContext st holder scId tv.val n <;> rfl
      · rw [ite_eq_right hA]
        unfold keepDonatedSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [ite_eq_right hA, ← keepDonatedSchedContext_refusal, hvv]

/-! ## What the pop reads, kept across the reply's writes -/

/-- **Two states agreeing on everything the reply's pop reads**, off what the
reply's own writes change: every object's kind, every scheduling context,
every thread's binding and (off the answered caller `c`, which the reply makes
ready) its IPC state, every reply's links and (off the answered reply `rid`,
whose caller the reply clears) its caller. -/
structure ReplyPopReadsKept (s' s : SystemState) (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) :
    Prop where
  kinds : kindsAgree s' s
  sc : ∀ x, s'.getSchedContext? x = s.getSchedContext? x
  bind : ∀ t, (s'.getTcb? t).map (fun x => (x.scBindingScCode, x.scBindingOwnerCode)) =
    (s.getTcb? t).map (fun x => (x.scBindingScCode, x.scBindingOwnerCode))
  ipc : ∀ t, t ≠ c → (s'.getTcb? t).map TCB.ipcState = (s.getTcb? t).map TCB.ipcState
  ready : ∀ x, s'.getTcb? c = some x → x.ipcState = .ready
  links : ∀ r, (s'.getReply? r).map (fun x => (x.next, x.prev)) =
    (s.getReply? r).map (fun x => (x.next, x.prev))
  caller : ∀ r, r ≠ rid → (s'.getReply? r).map Reply.caller = (s.getReply? r).map Reply.caller

namespace ReplyPopReadsKept

variable {s' s : SystemState} {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}

theorem reply_none (h : ReplyPopReadsKept s' s c rid) {r : SeLe4n.ReplyId}
    (hn : s.getReply? r = none) : s'.getReply? r = none := by
  have := h.links r; rw [hn] at this
  cases hq : s'.getReply? r with
  | none => rfl
  | some _ => rw [hq] at this; cases this

theorem reply_some (h : ReplyPopReadsKept s' s c rid) {r : SeLe4n.ReplyId} {x : Reply}
    (hx : s.getReply? r = some x) : ∃ y, s'.getReply? r = some y ∧ y.next = x.next ∧ y.prev = x.prev := by
  have := h.links r; rw [hx] at this
  cases hq : s'.getReply? r with
  | none => rw [hq] at this; cases this
  | some y =>
    rw [hq] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨y, rfl, this.1, this.2⟩

theorem replyFrameHeadContext? (h : ReplyPopReadsKept s' s c rid) (r : SeLe4n.ReplyId) :
    SeLe4n.Kernel.replyFrameHeadContext? s' r = SeLe4n.Kernel.replyFrameHeadContext? s r := by
  unfold SeLe4n.Kernel.replyFrameHeadContext?
  cases hx : s.getReply? r with
  | none => rw [h.reply_none hx]
  | some x =>
    obtain ⟨y, hy, hn, _⟩ := h.reply_some hx
    rw [hy]; dsimp only; rw [hn]
    split <;> simp only [h.sc]

theorem replyFrameHeadHolder? (h : ReplyPopReadsKept s' s c rid) (r : SeLe4n.ReplyId) :
    SeLe4n.Kernel.replyFrameHeadHolder? s' r = SeLe4n.Kernel.replyFrameHeadHolder? s r := by
  unfold SeLe4n.Kernel.replyFrameHeadHolder?
  rw [h.replyFrameHeadContext? r]
  split <;> simp only [h.sc]

theorem tcb_none (h : ReplyPopReadsKept s' s c rid) {t : SeLe4n.ThreadId}
    (hn : s.getTcb? t = none) : s'.getTcb? t = none := by
  have := h.bind t; rw [hn] at this
  cases hq : s'.getTcb? t with
  | none => rfl
  | some _ => rw [hq] at this; cases this

theorem tcb_some (h : ReplyPopReadsKept s' s c rid) {t : SeLe4n.ThreadId} {x : TCB}
    (hx : s.getTcb? t = some x) : ∃ y, s'.getTcb? t = some y ∧
      y.scBindingScCode = x.scBindingScCode ∧ y.scBindingOwnerCode = x.scBindingOwnerCode := by
  have := h.bind t; rw [hx] at this
  cases hq : s'.getTcb? t with
  | none => rw [hq] at this; cases this
  | some y =>
    rw [hq] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨y, rfl, this.1, this.2⟩

theorem binding (h : ReplyPopReadsKept s' s c rid) (t : SeLe4n.ThreadId) :
    (s'.getTcb? t).map TCB.schedContextBinding = (s.getTcb? t).map TCB.schedContextBinding := by
  cases hx : s.getTcb? t with
  | none => rw [h.tcb_none hx]
  | some x =>
    obtain ⟨y, hy, h1, h2⟩ := h.tcb_some hx
    rw [hy]; simp only [Option.map_some, TCB.schedContextBinding, h1, h2]

theorem lookupTcb_isSome (h : ReplyPopReadsKept s' s c rid) (t : SeLe4n.ThreadId) :
    (lookupTcb s' t).isSome = (lookupTcb s t).isSome := by
  unfold lookupTcb
  split
  · rfl
  · cases hx : s.getTcb? t with
    | none => rw [h.tcb_none hx]
    | some x => obtain ⟨y, hy, _⟩ := h.tcb_some hx; rw [hy]; rfl

theorem lookupTcb_isNone (h : ReplyPopReadsKept s' s c rid) (t : SeLe4n.ThreadId) :
    (lookupTcb s' t).isNone = (lookupTcb s t).isNone := by
  have := h.lookupTcb_isSome t
  cases a : lookupTcb s' t <;> cases b : lookupTcb s t <;> simp_all

theorem donationRecipientAcceptable (h : ReplyPopReadsKept s' s c rid) (t : SeLe4n.ThreadId) :
    SeLe4n.Kernel.donationRecipientAcceptable s' t = SeLe4n.Kernel.donationRecipientAcceptable s t := by
  unfold SeLe4n.Kernel.donationRecipientAcceptable lookupTcb
  by_cases hR : t.isReserved = true
  · simp only [hR, ite_true]
  · simp only [hR]
    have := h.binding t
    cases hx : s.getTcb? t with
    | none => rw [h.tcb_none hx]
    | some x =>
      obtain ⟨y, hy, _⟩ := h.tcb_some hx
      rw [hx, hy] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simp only [hy, Bool.false_eq_true, ite_false, this]

theorem heldPopOuter? (h : ReplyPopReadsKept s' s c rid) (holder : SeLe4n.ThreadId)
    (n : Option SeLe4n.ThreadId) :
    SeLe4n.Kernel.heldPopOuter? s' holder n = SeLe4n.Kernel.heldPopOuter? s holder n := by
  unfold SeLe4n.Kernel.heldPopOuter?
  have := h.binding holder
  cases hx : s.getTcb? holder with
  | none => rw [h.tcb_none hx]
  | some x =>
    obtain ⟨y, hy, _⟩ := h.tcb_some hx
    rw [hx, hy] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [hy]; dsimp only; rw [this]

end ReplyPopReadsKept

/-- **`outerCallerAcceptable` as the reply leaves it**, read before the reply:
the answered caller `c` the reply makes ready is no outer caller a pop accepts;
any other thread reads as before. -/
noncomputable def outerCallerAcceptableAfterReply (st : SystemState) (c server owner : SeLe4n.ThreadId) :
    Option SeLe4n.ThreadId → Bool
  | none => true
  | some o => if o == c then false else outerCallerAcceptable st server owner (some o)

namespace ReplyPopReadsKept

variable {s' s : SystemState} {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}

theorem outerCallerAcceptable (h : ReplyPopReadsKept s' s c rid) (server owner : SeLe4n.ThreadId)
    (n : Option SeLe4n.ThreadId) :
    SeLe4n.Kernel.outerCallerAcceptable s' server owner n =
      outerCallerAcceptableAfterReply s c server owner n := by
  cases n with
  | none => rfl
  | some o =>
    simp only [outerCallerAcceptableAfterReply]
    by_cases hoc : o = c
    · subst hoc
      simp only [beq_self_eq_true, ite_true, SeLe4n.Kernel.outerCallerAcceptable]
      cases hq : s'.getTcb? o with
      | none => simp
      | some y => have hr := h.ready y hq; simp only [hr]; simp
    · rw [ite_eq_right (by simpa using hoc)]
      simp only [SeLe4n.Kernel.outerCallerAcceptable]
      have hb := h.binding o
      have hi := h.ipc o hoc
      cases hx : s.getTcb? o with
      | none => rw [h.tcb_none hx]
      | some x =>
        obtain ⟨y, hy, _⟩ := h.tcb_some hx
        rw [hx, hy] at hb hi
        simp only [Option.map_some, Option.some.injEq] at hb hi
        rw [hy]; dsimp only; rw [hb, hi]

theorem donationHeadOf? (h : ReplyPopReadsKept s' s c rid) (scId : SeLe4n.SchedContextId)
    (sc : SchedContext) :
    (SeLe4n.Kernel.donationHeadOf? s' scId sc).map (Option.map fun p => (p.1, p.2.prev)) =
      (SeLe4n.Kernel.donationHeadOf? s scId sc).map (Option.map fun p => (p.1, p.2.prev)) := by
  unfold SeLe4n.Kernel.donationHeadOf?
  cases sc.scReply with
  | none => rfl
  | some r =>
    dsimp only
    cases hx : s.getReply? r with
    | none => rw [h.reply_none hx]
    | some x =>
      obtain ⟨y, hy, hn, hp⟩ := h.reply_some hx
      rw [hy]; dsimp only; rw [hn]
      split <;> simp [Except.map, hp]

theorem replyStackOuterCaller? (h : ReplyPopReadsKept s' s c rid)
    (hRid : ∀ x, s.getReply? rid = some x → ∀ f, x.next ≠ some (.frame f))
    (scId : SeLe4n.SchedContextId) :
    SeLe4n.Kernel.replyStackOuterCaller? s' scId = SeLe4n.Kernel.replyStackOuterCaller? s scId := by
  unfold SeLe4n.Kernel.replyStackOuterCaller?
  rw [h.sc scId]
  cases s.getSchedContext? scId with
  | none => rfl
  | some sc =>
    dsimp only
    have hH := h.donationHeadOf? scId sc
    cases hA : SeLe4n.Kernel.donationHeadOf? s scId sc with
    | error e =>
      rw [hA] at hH
      cases hB : SeLe4n.Kernel.donationHeadOf? s' scId sc with
      | error e' => rw [hB] at hH; cases hH; rfl
      | ok _ => rw [hB] at hH; cases hH
    | ok hd =>
      rw [hA] at hH
      cases hB : SeLe4n.Kernel.donationHeadOf? s' scId sc with
      | error e' => rw [hB] at hH; cases hH
      | ok hd' =>
        rw [hB] at hH
        cases hd with
        | none =>
          cases hd' with
          | none => rfl
          | some _ => cases hH
        | some p =>
          obtain ⟨k, x⟩ := p
          cases hd' with
          | none => cases hH
          | some p' =>
            obtain ⟨k', y⟩ := p'
            simp only [Except.map, Option.map_some, Except.ok.injEq, Option.some.injEq,
              Prod.mk.injEq] at hH
            obtain ⟨hk, hyp⟩ := hH
            dsimp only
            rw [hyp, hk]
            cases x.prev with
            | none => rfl
            | some below =>
              dsimp only
              cases hb : s.getReply? below with
              | none => rw [h.reply_none hb]
              | some b =>
                obtain ⟨b', hb', hbn, _⟩ := h.reply_some hb
                rw [hb']; dsimp only; rw [hbn]
                by_cases hF : (b.next != some (.frame k)) = true
                · rw [ite_eq_left hF, ite_eq_left hF]
                · rw [ite_eq_right hF, ite_eq_right hF]
                  have hbe : b.next = some (.frame k) := by simpa using hF
                  have hNe : below ≠ rid := by
                    rintro rfl; exact hRid b hb k hbe
                  have hc := h.caller below hNe
                  rw [hb, hb'] at hc
                  simp only [Option.map_some, Option.some.injEq] at hc
                  rw [hc]

theorem reply_isSome (h : ReplyPopReadsKept s' s c rid) (r : SeLe4n.ReplyId) :
    (s'.getReply? r).isSome = (s.getReply? r).isSome := by
  cases hx : s.getReply? r with
  | none => rw [h.reply_none hx]
  | some x => obtain ⟨y, hy, _⟩ := h.reply_some hx; rw [hy]; rfl

theorem donationHead_cases (h : ReplyPopReadsKept s' s c rid) (scId : SeLe4n.SchedContextId)
    (sc : SchedContext) :
    (∃ e, SeLe4n.Kernel.donationHeadOf? s' scId sc = .error e ∧
        SeLe4n.Kernel.donationHeadOf? s scId sc = .error e) ∨
    (SeLe4n.Kernel.donationHeadOf? s' scId sc = .ok none ∧
        SeLe4n.Kernel.donationHeadOf? s scId sc = .ok none) ∨
    (∃ k x y, SeLe4n.Kernel.donationHeadOf? s' scId sc = .ok (some ⟨k, y⟩) ∧
        SeLe4n.Kernel.donationHeadOf? s scId sc = .ok (some ⟨k, x⟩) ∧ y.prev = x.prev) := by
  have hH := h.donationHeadOf? scId sc
  cases hA : SeLe4n.Kernel.donationHeadOf? s scId sc with
  | error e =>
    rw [hA] at hH
    cases hB : SeLe4n.Kernel.donationHeadOf? s' scId sc with
    | error e' => rw [hB] at hH; cases hH; exact .inl ⟨_, rfl, rfl⟩
    | ok _ => rw [hB] at hH; cases hH
  | ok hd =>
    rw [hA] at hH
    cases hB : SeLe4n.Kernel.donationHeadOf? s' scId sc with
    | error e' => rw [hB] at hH; cases hH
    | ok hd' =>
      rw [hB] at hH
      cases hd with
      | none =>
        cases hd' with
        | none => exact .inr (.inl ⟨rfl, rfl⟩)
        | some _ => cases hH
      | some p =>
        obtain ⟨k, x⟩ := p
        cases hd' with
        | none => cases hH
        | some p' =>
          obtain ⟨k', y⟩ := p'
          simp only [Except.map, Option.map_some, Except.ok.injEq, Option.some.injEq,
            Prod.mk.injEq] at hH
          obtain ⟨hk, hyp⟩ := hH
          subst hk
          exact .inr (.inr ⟨k', x, y, rfl, rfl, hyp⟩)

end ReplyPopReadsKept

/-- `returnDonatedRefusal?` as the reply leaves the state, read before the reply. -/
noncomputable def returnDonatedRefusalPre? (st : SystemState) (c : SeLe4n.ThreadId)
    (serverTid : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (newOwner? : Option SeLe4n.ThreadId) : Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if sc.boundThread != some serverTid then some (.invalidArgument 0)
    else if !outerCallerAcceptableAfterReply st c serverTid originalOwner newOwner? then
      some (.invalidArgument 0)
    else if !donationRecipientAcceptable st originalOwner then some (.invalidArgument 0)
    else
    match donationHeadOf? st scId sc with
    | .error e => some e
    | .ok head? =>
      if (match head? with
          | some ⟨_, r⟩ => (match r.prev with
                            | some p => (st.getReply? p).isSome
                            | none => true)
          | none => true) = false then some .objectNotFound
      else if (lookupTcb st originalOwner).isNone then some .objectNotFound
      else if (lookupTcb st serverTid).isNone then some .objectNotFound
      else none
  | none => some .objectNotFound

/-- `keepDonatedRefusal?` as the reply leaves the state, read before the reply. -/
noncomputable def keepDonatedRefusalPre? (st : SystemState) (c : SeLe4n.ThreadId)
    (holder : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) (newOwner? : Option SeLe4n.ThreadId) :
    Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if !sc.boundThread.isEqSome holder then some (.invalidArgument 0)
    else if !outerCallerAcceptableAfterReply st c holder holder (heldPopOuter? st holder newOwner?) then
      some (.invalidArgument 0)
    else
    match donationHeadOf? st scId sc with
    | .error e => some e
    | .ok head? =>
      if (match head? with
          | some ⟨_, r⟩ => (match r.prev with
                            | some p => (st.getReply? p).isSome
                            | none => true)
          | none => true) = false then some .objectNotFound
      else
      match lookupTcb st holder with
      | none => some .objectNotFound
      | some ht => if !ht.schedContextBinding.scId?.isEqSome scId then some (.invalidArgument 0) else none
  | none => some .objectNotFound

/-- `returnUnheldRefusal?` as the reply leaves the state, read before the reply. -/
noncomputable def returnUnheldRefusalPre? (st : SystemState) (c : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId) (newOwner? : Option SeLe4n.ThreadId) :
    Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if sc.boundThreadCode != 0 then some .illegalState
    else if scId.word == 0 then some .illegalState
    else if !outerCallerAcceptableAfterReply st c owner owner newOwner? then some (.invalidArgument 0)
    else if !donationRecipientAcceptable st owner then some (.invalidArgument 0)
    else
    match donationHeadOf? st scId sc with
    | .error e => some e
    | .ok head? =>
      if (match head? with
          | some ⟨_, r⟩ => (match r.prev with
                            | some p => (st.getReply? p).isSome
                            | none => true)
          | none => true) = false then some .objectNotFound
      else if (lookupTcb st owner).isNone then some .objectNotFound
      else none
  | none => some .objectNotFound

namespace ReplyPopReadsKept

variable {s' s : SystemState} {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}

theorem returnDonatedRefusal? (h : ReplyPopReadsKept s' s c rid) (server : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId) (n : Option SeLe4n.ThreadId) :
    SeLe4n.Kernel.returnDonatedRefusal? s' server scId owner n =
      returnDonatedRefusalPre? s c server scId owner n := by
  unfold SeLe4n.Kernel.returnDonatedRefusal? returnDonatedRefusalPre?
  rw [h.sc scId]
  cases s.getSchedContext? scId with
  | none => rfl
  | some sc =>
    dsimp only
    rw [h.outerCallerAcceptable, h.donationRecipientAcceptable]
    rcases h.donationHead_cases scId sc with ⟨e, h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, x, y, h1, h2, hp⟩
    · rw [h1, h2]
    · rw [h1, h2]; dsimp only; rw [h.lookupTcb_isNone, h.lookupTcb_isNone]
    · rw [h1, h2]
      obtain ⟨q, hq⟩ : ∃ q, x.prev = q := ⟨_, rfl⟩
      cases q <;> simp only [hp, hq, h.reply_isSome, h.lookupTcb_isNone]

theorem keepDonatedRefusal? (h : ReplyPopReadsKept s' s c rid) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (n : Option SeLe4n.ThreadId) :
    SeLe4n.Kernel.keepDonatedRefusal? s' holder scId n =
      keepDonatedRefusalPre? s c holder scId n := by
  unfold SeLe4n.Kernel.keepDonatedRefusal? keepDonatedRefusalPre?
  rw [h.sc scId]
  cases s.getSchedContext? scId with
  | none => rfl
  | some sc =>
    dsimp only
    rw [h.heldPopOuter?, h.outerCallerAcceptable]
    have hL : (lookupTcb s' holder).map TCB.schedContextBinding =
        (lookupTcb s holder).map TCB.schedContextBinding := by
      unfold lookupTcb; split
      · rfl
      · exact h.binding holder
    have hT : (lookupTcb s' holder = none ∧ lookupTcb s holder = none) ∨
        ∃ x y, lookupTcb s' holder = some y ∧ lookupTcb s holder = some x ∧
          y.schedContextBinding = x.schedContextBinding := by
      cases hx : lookupTcb s holder with
      | none =>
        rw [hx] at hL
        cases hy : lookupTcb s' holder with
        | none => exact .inl ⟨rfl, rfl⟩
        | some _ => rw [hy] at hL; cases hL
      | some x =>
        rw [hx] at hL
        cases hy : lookupTcb s' holder with
        | none => rw [hy] at hL; cases hL
        | some y =>
          rw [hy] at hL
          simp only [Option.map_some, Option.some.injEq] at hL
          exact .inr ⟨x, y, rfl, rfl, hL⟩
    rcases h.donationHead_cases scId sc with ⟨e, h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, x, y, h1, h2, hp⟩
    · rw [h1, h2]
    · rw [h1, h2]; dsimp only
      rcases hT with ⟨ha, hb⟩ | ⟨x, y, ha, hb, hbd⟩
      · rw [ha, hb]
      · rw [ha, hb]; dsimp only; rw [hbd]
    · rw [h1, h2]
      rcases hT with ⟨ha, hb⟩ | ⟨u, v, ha, hb, hbd⟩
      · rw [ha, hb]
        obtain ⟨q, hq⟩ : ∃ q, x.prev = q := ⟨_, rfl⟩
        cases q <;> simp only [hp, hq, h.reply_isSome]
      · rw [ha, hb]; dsimp only; rw [hbd]
        obtain ⟨q, hq⟩ : ∃ q, x.prev = q := ⟨_, rfl⟩
        cases q <;> simp only [hp, hq, h.reply_isSome]

theorem returnUnheldRefusal? (h : ReplyPopReadsKept s' s c rid)
    (scId : SeLe4n.SchedContextId) (owner : SeLe4n.ThreadId) (n : Option SeLe4n.ThreadId) :
    SeLe4n.Kernel.returnUnheldRefusal? s' scId owner n =
      returnUnheldRefusalPre? s c scId owner n := by
  unfold SeLe4n.Kernel.returnUnheldRefusal? returnUnheldRefusalPre?
  rw [h.sc scId]
  cases s.getSchedContext? scId with
  | none => rfl
  | some sc =>
    dsimp only
    rw [h.outerCallerAcceptable, h.donationRecipientAcceptable]
    rcases h.donationHead_cases scId sc with ⟨e, h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, x, y, h1, h2, hp⟩
    · rw [h1, h2]
    · rw [h1, h2]; dsimp only; rw [h.lookupTcb_isNone]
    · rw [h1, h2]
      obtain ⟨q, hq⟩ : ∃ q, x.prev = q := ⟨_, rfl⟩
      cases q <;> simp only [hp, hq, h.reply_isSome, h.lookupTcb_isNone]

theorem severUnheldRefusal? (h : ReplyPopReadsKept s' s c rid) (scId : SeLe4n.SchedContextId) :
    SeLe4n.Kernel.severUnheldRefusal? s' scId = SeLe4n.Kernel.severUnheldRefusal? s scId := by
  unfold SeLe4n.Kernel.severUnheldRefusal?
  rw [h.sc scId]
  cases s.getSchedContext? scId with
  | none => rfl
  | some sc =>
    dsimp only
    rcases h.donationHead_cases scId sc with ⟨e, h1, h2⟩ | ⟨h1, h2⟩ | ⟨k, x, y, h1, h2, hp⟩
    · rw [h1, h2]
    · rw [h1, h2]
    · rw [h1, h2]
      obtain ⟨q, hq⟩ : ∃ q, x.prev = q := ⟨_, rfl⟩
      cases q <;> simp only [hp, hq, h.reply_isSome]

end ReplyPopReadsKept

/-- **The reply pop's refusal as the reply leaves the state, read before the
reply** (`replyPopRefusal?` with the answered caller `c` made ready). -/
noncomputable def replyPopRefusalPre? (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId) :
    Option KernelError :=
  match replyFrameHeadHolder? st rid with
  | none =>
    match replyFrameHeadContext? st rid with
    | none => none
    | some scId =>
      match replyStackOuterCaller? st scId with
      | .error e => some e
      | .ok n =>
        if donationRecipientAcceptable st c then returnUnheldRefusalPre? st c scId c n
        else severUnheldRefusal? st scId
  | some (scId, holder) =>
    match SeLe4n.ThreadId.toValid? holder with
    | none => some (.invalidArgument 0)
    | some _ =>
      match replyStackOuterCaller? st scId with
      | .error e => some e
      | .ok n =>
        if donationRecipientAcceptable st c then returnDonatedRefusalPre? st c holder scId c n
        else keepDonatedRefusalPre? st c holder scId n

theorem ReplyPopReadsKept.replyPopRefusal? {s' s : SystemState} {c : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} (h : ReplyPopReadsKept s' s c rid)
    (hRid : ∀ x, s.getReply? rid = some x → ∀ f, x.next ≠ some (.frame f)) :
    SeLe4n.Kernel.replyPopRefusal? s' rid c = replyPopRefusalPre? s rid c := by
  unfold SeLe4n.Kernel.replyPopRefusal? replyPopRefusalPre?
  rw [h.replyFrameHeadHolder?, h.replyFrameHeadContext?]
  simp only [h.replyStackOuterCaller? hRid, h.donationRecipientAcceptable,
    h.returnUnheldRefusal?, h.severUnheldRefusal?, h.returnDonatedRefusal?, h.keepDonatedRefusal?]

end SeLe4n.Kernel
