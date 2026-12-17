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
    else if scId.val == 0 then some .illegalState
    else if !outerCallerAcceptable st owner owner newOwner? then some (.invalidArgument 0)
    else if !donationRecipientAcceptable st owner then some (.invalidArgument 0)
    else
    match donationHeadOf? st scId sc with
    | .error e => some e
    | .ok head? =>
      if (match head? with
          | some (_, r) => (match r.prev with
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
    · rw [if_pos h1, if_pos h1]; rfl
    rw [if_neg h1, if_neg h1]
    by_cases h0 : (scId.val == 0) = true
    · rw [if_pos h0, if_pos h0]; rfl
    rw [if_neg h0, if_neg h0]
    by_cases h2 : (!outerCallerAcceptable st owner owner newOwner?) = true
    · rw [if_pos h2, if_pos h2]; rfl
    rw [if_neg h2, if_neg h2]
    by_cases h3 : (!donationRecipientAcceptable st owner) = true
    · rw [if_pos h3, if_pos h3]; rfl
    rw [if_neg h3, if_neg h3]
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
        simp only [storeDonationHeadPop_none, if_neg (by simp : ¬ (true = false))]
        split
        · next hL =>
          have := k1 owner; rw [hL] at this
          rw [if_pos (by simpa using this.symm)]; rfl
        next ct hL =>
        have e1 := k1 owner; rw [hL] at e1
        rw [if_neg (by cases hq : lookupTcb st owner <;> simp_all)]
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
        have kA : kindsAgree _ st := (kindsAgree_storedState (o := .reply { r with prev := none, next := none }) (o0 := .reply r)
          (by
            rw [storedState_getElem?, if_neg]; exact hRO
            intro hE; have := eq_of_beq hE; rw [this] at hO; rw [hO] at hRO; cases hRO) rfl).trans
          (kindsAgree_storedState (o := .schedContext (donationReturnSchedContext sc owner
            ((some (rid, r)).bind fun p => p.snd.prev))) hO rfl)
        cases hP : r.prev with
        | none =>
          simp only [storeReplyReHead_none]
          rw [if_neg (by simp)]
          split
          · next hL =>
            have := kA.lookupTcb owner; rw [hL] at this
            rw [if_pos (by cases hq : lookupTcb st owner <;> simp_all)]; rfl
          next ct hL =>
          have e1 := kA.lookupTcb owner; rw [hL] at e1
          rw [if_neg (by cases hq : lookupTcb st owner <;> simp_all)]
          rw [(storeObject_eq_storedState _ _ _)]; rfl
        | some p =>
          simp only [storeReplyReHead_some]
          split
          · next e hE =>
            split at hE
            · rw [(storeObject_eq_storedState _ _ _)] at hE; cases hE
            next hPn =>
            cases hE
            have := kA.getReply? p; rw [hPn] at this
            rw [if_pos (by cases hq : st.getReply? p <;> simp_all)]; rfl
          next st2 hE =>
          split at hE
          · next rp hPs =>
            rw [(storeObject_eq_storedState _ _ _)] at hE; cases hE
            have hp := kA.getReply? p; rw [hPs] at hp
            rw [if_neg (by cases hq : st.getReply? p <;> simp_all)]
            have kX := (kindsAgree_storedState (o := .reply { rp with next := some (.head scId) }) (o0 := .reply rp)
              (getReply?_some_objects hPs) rfl).trans kA
            split
            · next hL =>
              have := kX.lookupTcb owner; rw [hL] at this
              rw [if_pos (by cases hq : lookupTcb st owner <;> simp_all)]; rfl
            next ct hL =>
            have e1 := kX.lookupTcb owner; rw [hL] at e1
            rw [if_neg (by cases hq : lookupTcb st owner <;> simp_all)]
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
          | some (_, r) => (match r.prev with
                            | some p => (st.getReply? p).isSome
                            | none => true)
          | none => true) = false then some .objectNotFound
      else none
  | none => some .objectNotFound

theorem severUnheldSchedContext_refusal (st : SystemState) (scId : SeLe4n.SchedContextId)
    (newOwner? : Option SeLe4n.ThreadId) :
    refusalOf (severUnheldSchedContext st scId newOwner?) = severUnheldRefusal? st scId := by
  unfold severUnheldSchedContext severUnheldRefusal?
  cases hSc : st.getSchedContext? scId with
  | none => rfl
  | some sc =>
    have hO : st.objects[scId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    dsimp only
    by_cases h1 : (sc.boundThreadCode != 0) = true
    · rw [if_pos h1, if_pos h1]; rfl
    rw [if_neg h1, if_neg h1]
    cases hH : donationHeadOf? st scId sc with
    | error e => rfl
    | ok head? =>
      dsimp only
      rw [(storeObject_eq_storedState _ _ _)]
      dsimp only
      cases head? with
      | none => simp only [storeDonationHeadPop_none, if_neg (by simp : ¬ (true = false))]; rfl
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
        have kA : kindsAgree _ st := (kindsAgree_storedState (o := .reply { r with prev := none, next := none }) (o0 := .reply r)
          (by
            rw [storedState_getElem?, if_neg]; exact hRO
            intro hE; have := eq_of_beq hE; rw [this] at hO; rw [hO] at hRO; cases hRO) rfl).trans
          (kindsAgree_storedState (o := .schedContext (donationSeverSchedContext sc
            ((some (rid, r)).bind fun p => p.snd.prev))) hO rfl)
        cases hP : r.prev with
        | none => simp only [storeReplyReHead_none]; rw [if_neg (by simp)]; rfl
        | some p =>
          simp only [storeReplyReHead_some]
          have hp := kA.getReply? p
          cases hq : SystemState.getReply? _ p with
          | none =>
            rw [hq] at hp
            rw [if_pos (by cases hq0 : st.getReply? p <;> simp_all)]; rfl
          | some rp =>
            rw [hq] at hp
            rw [if_neg (by cases hq0 : st.getReply? p <;> simp_all)]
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
      · rw [if_pos hA]
        unfold returnUnheldSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [if_pos hA, ← returnUnheldSchedContext_refusal]
          cases returnUnheldSchedContext st scId tv.val n <;> rfl
      · rw [if_neg hA]
        unfold severUnheldSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [if_neg hA, ← severUnheldSchedContext_refusal st scId n]
  | some p =>
    obtain ⟨scId, holder⟩ := p
    dsimp only
    cases hV : SeLe4n.ThreadId.toValid? holder with
    | none => rfl
    | some hv =>
      have hvv : hv.val = holder := SeLe4n.ThreadId.toValid?_some_val_eq holder hv hV
      dsimp only
      by_cases hA : donationRecipientAcceptable st tv.val = true
      · rw [if_pos hA]
        unfold returnDonatedSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [if_pos hA, ← returnDonatedSchedContext_refusal, hvv]
          cases returnDonatedSchedContext st holder scId tv.val n <;> rfl
      · rw [if_neg hA]
        unfold keepDonatedSchedContextResolved
        cases hR : replyStackOuterCaller? st scId with
        | error e => rfl
        | ok n =>
          dsimp only
          rw [if_neg hA, ← keepDonatedSchedContext_refusal, hvv]

end SeLe4n.Kernel
