/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.DualQueue.Refusal
import SeLe4n.Kernel.IPC.Operations.Donation

/-!
# A donation return's refusal, read before it writes

WS-SX SX53.3 (checks-first): the refusal the donation pops answer
(`returnDonatedSchedContext`, `keepDonatedSchedContext`, `popHeldReplyHead`),
read off the state each is handed, before any write.  Every read a pop makes
after one of its own writes asks only whether an object of a kind still stands
at an id, and each write stores an object of the kind already there, so the
answer is the pre-state's (`storedState_kind`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- A compiled reader tests `o = some x` with `Option.isEqSome`, which builds
no `some x` to compare against; proofs read it back as the comparison. -/
theorem not_isEqSome_eq_bne {α : Type} [BEq α] (o : Option α) (x : α) :
    (!o.isEqSome x) = (o != some x) := by
  cases o <;> rfl

theorem storedState_getElem? (st : SystemState) (k : SeLe4n.ObjId) (o : KernelObject)
    (id : SeLe4n.ObjId) :
    (storedState k o st).objects[id]? = if k == id then some o else st.objects[id]? := by
  unfold storedState storeObject; exact ObjectStore.getElem?_insert' _ _ _ _

/-- A store of an object of the kind already at its id keeps every id's kind. -/
theorem storedState_kind {st : SystemState} {k : SeLe4n.ObjId} {o o0 : KernelObject}
    (h0 : st.objects[k]? = some o0) (hK : o.objectType = o0.objectType) (id : SeLe4n.ObjId) :
    ((storedState k o st).objects[id]?).map KernelObject.objectType =
      (st.objects[id]?).map KernelObject.objectType := by
  unfold storedState storeObject
  simp only [ObjectStore.getElem?_insert']
  by_cases hE : k = id
  · subst hE; simp only [beq_self_eq_true, ↓reduceIte, h0, Option.map_some, hK]
  · simp only [beq_iff_eq, hE, ↓reduceIte]

theorem getTcb?_isSome_iff_kind (st : SystemState) (n : SeLe4n.ThreadId) :
    (st.getTcb? n).isSome = ((st.objects[n.toObjId]?).map KernelObject.objectType == some .tcb) := by
  unfold SystemState.getTcb?
  cases st.objects[n.toObjId]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem getReply?_isSome_iff_kind (st : SystemState) (r : SeLe4n.ReplyId) :
    (st.getReply? r).isSome = ((st.objects[r.toObjId]?).map KernelObject.objectType == some .reply) := by
  unfold SystemState.getReply?
  cases st.objects[r.toObjId]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem lookupTcb_isSome_iff_kind (st : SystemState) (n : SeLe4n.ThreadId) :
    (lookupTcb st n).isSome = (!n.isReserved && (st.getTcb? n).isSome) := by
  unfold lookupTcb; cases n.isReserved <;> rfl

/-- Two states hold an object of the same kind at every id. -/
abbrev kindsAgree (s' s : SystemState) : Prop :=
  ∀ id : SeLe4n.ObjId, (s'.objects[id]?).map KernelObject.objectType = (s.objects[id]?).map KernelObject.objectType

theorem kindsAgree.trans {a b c : SystemState} (h₂ : kindsAgree c b) (h₁ : kindsAgree b a) :
    kindsAgree c a := fun id => (h₂ id).trans (h₁ id)

theorem kindsAgree_storedState {st : SystemState} {k : SeLe4n.ObjId} {o o0 : KernelObject}
    (h0 : st.objects[k]? = some o0) (hK : o.objectType = o0.objectType) :
    kindsAgree (storedState k o st) st := storedState_kind h0 hK

theorem kindsAgree.lookupTcb {s' s : SystemState} (h : kindsAgree s' s) (n : SeLe4n.ThreadId) :
    (lookupTcb s' n).isSome = (lookupTcb s n).isSome := by
  rw [lookupTcb_isSome_iff_kind, lookupTcb_isSome_iff_kind, getTcb?_isSome_iff_kind,
    getTcb?_isSome_iff_kind, h n.toObjId]

theorem kindsAgree.getReply? {s' s : SystemState} (h : kindsAgree s' s) (r : SeLe4n.ReplyId) :
    (s'.getReply? r).isSome = (s.getReply? r).isSome := by
  rw [getReply?_isSome_iff_kind, getReply?_isSome_iff_kind, h r.toObjId]

/-- A kind-preserving store keeps whether each thread looks up. -/
theorem lookupTcb_isSome_storedState {st : SystemState} {k : SeLe4n.ObjId} {o o0 : KernelObject}
    (h0 : st.objects[k]? = some o0) (hK : o.objectType = o0.objectType) (n : SeLe4n.ThreadId) :
    (lookupTcb (storedState k o st) n).isSome = (lookupTcb st n).isSome :=
  (kindsAgree_storedState h0 hK).lookupTcb n

/-- A reply read after storing a non-reply object over a non-reply object is
the read before. -/
theorem getReply?_storedState_nonReply {st : SystemState} {k : SeLe4n.ObjId}
    {o o0 : KernelObject} (hO : ∀ r, o ≠ .reply r) (hO0 : ∀ r, o0 ≠ .reply r)
    (h0 : st.objects[k]? = some o0) (n : SeLe4n.ReplyId) :
    (storedState k o st).getReply? n = st.getReply? n := by
  unfold SystemState.getReply? storedState storeObject
  simp only [ObjectStore.getElem?_insert']
  by_cases hE : k = n.toObjId
  · subst hE
    simp only [beq_self_eq_true, ↓reduceIte, h0]
    cases o <;> cases o0 <;> first | rfl | exact absurd rfl (hO _) | exact absurd rfl (hO0 _)
  · simp only [beq_iff_eq, hE, ↓reduceIte]

theorem getReply?_some_objects {s : SystemState} {p : SeLe4n.ReplyId} {r : Reply}
    (h : s.getReply? p = some r) : s.objects[p.toObjId]? = some (.reply r) := by
  unfold SystemState.getReply? at h
  split at h
  · cases h; assumption
  · cases h

/-- The refusal an `Except` result carries. -/
@[inline] def refusalOf {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

/-- **The refusal `returnDonatedSchedContext` answers**, read off the state it
is handed: every guard it reads before its first write, then whether the
popped head's predecessor is a reply object, the original owner a thread and
the server a thread (each asked after a write that keeps every id's kind, so
asked of the pre-state). -/
def returnDonatedRefusal? (st : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (newOwner? : Option SeLe4n.ThreadId) : Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if sc.boundThread != some serverTid then some (.invalidArgument 0)
    else if !outerCallerAcceptable st serverTid originalOwner newOwner? then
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

theorem returnDonatedSchedContext_refusal (st : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (newOwner? : Option SeLe4n.ThreadId) :
    refusalOf (returnDonatedSchedContext st serverTid scId originalOwner newOwner?) =
      returnDonatedRefusal? st serverTid scId originalOwner newOwner? := by
  unfold returnDonatedSchedContext returnDonatedRefusal?
  cases hSc : st.getSchedContext? scId with
  | none => rfl
  | some sc =>
    have hO : st.objects[scId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    dsimp only
    by_cases h1 : (sc.boundThread != some serverTid) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (!outerCallerAcceptable st serverTid originalOwner newOwner?) = true
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : (!donationRecipientAcceptable st originalOwner) = true
    · rw [ite_eq_left h3, ite_eq_left h3]; rfl
    rw [ite_eq_right h3, ite_eq_right h3]
    cases hH : donationHeadOf? st scId sc with
    | error e => rfl
    | ok head? =>
      dsimp only
      rw [(storeObject_eq_storedState _ _ _)]
      dsimp only
      -- the context's store keeps every kind
      have k1 := lookupTcb_isSome_storedState (o := .schedContext
        (donationReturnSchedContext sc originalOwner (head?.bind fun p => p.2.prev))) hO rfl
      cases head? with
      | none =>
        simp only [storeDonationHeadPop_none, ite_eq_right (by simp : ¬ (true = false))]
        split
        · next hL => 
          have := k1 originalOwner; rw [hL] at this
          rw [ite_eq_left (by simpa using this.symm)]; rfl
        next ct hL =>
        have e1 := k1 originalOwner; rw [hL] at e1
        rw [ite_eq_right (by cases hq : lookupTcb st originalOwner <;> simp_all)]
        rw [(storeObject_eq_storedState _ _ _)]; dsimp only
        have k2 := lookupTcb_isSome_storedState (o := .tcb { ct with
            scBindingScCode := SchedContextBinding.scCode (donationReturnBinding scId newOwner?),
            scBindingOwnerCode := SchedContextBinding.ownerCode (donationReturnBinding scId newOwner?) })
          (lookupTcb_some_objects _ _ _ hL) rfl
        split
        · next hS =>
          have := (k2 serverTid).trans (k1 serverTid); rw [hS] at this
          rw [ite_eq_left (by simpa using this.symm)]; rfl
        next stcb hS =>
        have := (k2 serverTid).trans (k1 serverTid); rw [hS] at this
        rw [ite_eq_right (by cases hq : lookupTcb st serverTid <;> simp_all), (storeObject_eq_storedState _ _ _)]; rfl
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
          (kindsAgree_storedState (o := .schedContext (donationReturnSchedContext sc originalOwner
            ((some ⟨rid, r⟩ : Option StackFrame).bind fun p => p.reply.prev))) hO rfl)
        obtain ⟨q, hP⟩ : ∃ q, r.prev = q := ⟨_, rfl⟩
        cases q with
        | none =>
          simp only [hP, storeReplyReHead_none]
          rw [ite_eq_right (by simp)]
          have kX := kA
          split
          · next hL =>
            have := kX.lookupTcb originalOwner; rw [hL] at this
            rw [ite_eq_left (by cases hq : lookupTcb st originalOwner <;> simp_all)]; rfl
          next ct hL =>
          have e1 := kX.lookupTcb originalOwner; rw [hL] at e1
          rw [ite_eq_right (by cases hq : lookupTcb st originalOwner <;> simp_all)]
          rw [(storeObject_eq_storedState _ _ _)]; dsimp only
          have k2 := (kindsAgree_storedState (o := .tcb { ct with
              scBindingScCode := SchedContextBinding.scCode (donationReturnBinding scId newOwner?),
              scBindingOwnerCode := SchedContextBinding.ownerCode (donationReturnBinding scId newOwner?) })
            (lookupTcb_some_objects _ _ _ hL) rfl).trans kX
          split
          · next hS =>
            have := k2.lookupTcb serverTid; rw [hS] at this
            rw [ite_eq_left (by cases hq : lookupTcb st serverTid <;> simp_all)]; rfl
          next stcb hS =>
          have := k2.lookupTcb serverTid; rw [hS] at this
          rw [ite_eq_right (by cases hq : lookupTcb st serverTid <;> simp_all), (storeObject_eq_storedState _ _ _)]; rfl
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
              have := kX.lookupTcb originalOwner; rw [hL] at this
              rw [ite_eq_left (by cases hq : lookupTcb st originalOwner <;> simp_all)]; rfl
            next ct hL =>
            have e1 := kX.lookupTcb originalOwner; rw [hL] at e1
            rw [ite_eq_right (by cases hq : lookupTcb st originalOwner <;> simp_all)]
            rw [(storeObject_eq_storedState _ _ _)]; dsimp only
            have k2 := (kindsAgree_storedState (o := .tcb { ct with
                scBindingScCode := SchedContextBinding.scCode (donationReturnBinding scId newOwner?),
                scBindingOwnerCode := SchedContextBinding.ownerCode (donationReturnBinding scId newOwner?) })
              (lookupTcb_some_objects _ _ _ hL) rfl).trans kX
            split
            · next hS =>
              have := k2.lookupTcb serverTid; rw [hS] at this
              rw [ite_eq_left (by cases hq : lookupTcb st serverTid <;> simp_all)]; rfl
            next stcb hS =>
            have := k2.lookupTcb serverTid; rw [hS] at this
            rw [ite_eq_right (by cases hq : lookupTcb st serverTid <;> simp_all), (storeObject_eq_storedState _ _ _)]; rfl
          · cases hE
  
/-- A thread lookup after storing a non-thread object over a non-thread object. -/
theorem lookupTcb_storedState_nonTcb {st : SystemState} {k : SeLe4n.ObjId}
    {o o0 : KernelObject} (hO : ∀ t, o ≠ .tcb t) (hO0 : ∀ t, o0 ≠ .tcb t)
    (h0 : st.objects[k]? = some o0) (n : SeLe4n.ThreadId) :
    lookupTcb (storedState k o st) n = lookupTcb st n :=
  lookupTcb_storeObject_nonTcb hO hO0 h0 (storeObject_eq_storedState _ _ _) n

/-- **The refusal `keepDonatedSchedContext` answers**, read off the state it
is handed: its guards before its first write, then whether the popped head's
predecessor is a reply object and the holder a thread naming the context (the
writes before those reads store only the context and reply objects, so the
pre-state answers them). -/
noncomputable def keepDonatedRefusal? (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (newOwner? : Option SeLe4n.ThreadId) : Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if !sc.boundThread.isEqSome holder then some (.invalidArgument 0)
    else if !outerCallerAcceptable st holder holder (heldPopOuter? st holder newOwner?) then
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

theorem keepDonatedSchedContext_refusal (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (newOwner? : Option SeLe4n.ThreadId) :
    refusalOf (keepDonatedSchedContext st holder scId newOwner?) =
      keepDonatedRefusal? st holder scId newOwner? := by
  unfold keepDonatedSchedContext keepDonatedRefusal?
  simp only [not_isEqSome_eq_bne]
  cases hSc : st.getSchedContext? scId with
  | none => rfl
  | some sc =>
    have hO : st.objects[scId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    dsimp only
    by_cases h1 : (sc.boundThread != some holder) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : (!outerCallerAcceptable st holder holder (heldPopOuter? st holder newOwner?)) = true
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    rw [ite_eq_right h2, ite_eq_right h2]
    cases hH : donationHeadOf? st scId sc with
    | error e => rfl
    | ok head? =>
      dsimp only
      rw [(storeObject_eq_storedState _ _ _)]
      dsimp only
      have l1 := lookupTcb_storedState_nonTcb (o := .schedContext
        (donationSeverSchedContext sc (head?.bind fun p => p.2.prev)))
        (fun _ h => by cases h) (fun _ h => by cases h) hO holder
      cases head? with
      | none =>
        simp only [storeDonationHeadPop_none, ite_eq_right (by simp : ¬ (true = false))]
        rw [l1]
        cases lookupTcb st holder with
        | none => rfl
        | some ht =>
          dsimp only
          by_cases h3 : (ht.schedContextBinding.scId? != some scId) = true
          · rw [ite_eq_left h3, ite_eq_left h3]; rfl
          rw [ite_eq_right h3, ite_eq_right h3, (storeObject_eq_storedState _ _ _)]; rfl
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
        have hRO : st.objects[rid.toObjId]? = some (.reply r) := getReply?_some_objects hR
        simp only [storeDonationHeadPop_some, storeDonationHeadClear_some]
        rw [getReply?_storedState_nonReply (fun _ h => by cases h) (fun _ h => by cases h) hO, hR]
        dsimp only
        rw [(storeObject_eq_storedState _ _ _)]; dsimp only
        have hRO' : (storedState scId.toObjId (.schedContext
            (donationSeverSchedContext sc ((some ⟨rid, r⟩ : Option StackFrame).bind fun p => p.reply.prev))) st).objects[rid.toObjId]?
            = some (.reply r) := by
          rw [storedState_getElem?, ite_eq_right]; exact hRO
          intro hE; have := eq_of_beq hE; rw [this] at hO; rw [hO] at hRO; cases hRO
        have kA : kindsAgree _ st := (kindsAgree_storedState (o := .reply { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 })
          (o0 := .reply r) hRO' rfl).trans (kindsAgree_storedState (o := .schedContext
            (donationSeverSchedContext sc ((some ⟨rid, r⟩ : Option StackFrame).bind fun p => p.reply.prev))) hO rfl)
        have l2 := (lookupTcb_storedState_nonTcb (o := .reply { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 })
          (fun _ h => by cases h) (fun _ h => by cases h) hRO' holder).trans l1
        obtain ⟨q, hP⟩ : ∃ q, r.prev = q := ⟨_, rfl⟩
        cases q with
        | none =>
          simp only [hP, storeReplyReHead_none]
          rw [ite_eq_right (by simp), l2]
          cases lookupTcb st holder with
          | none => rfl
          | some ht =>
            dsimp only
            by_cases h3 : (ht.schedContextBinding.scId? != some scId) = true
            · rw [ite_eq_left h3, ite_eq_left h3]; rfl
            rw [ite_eq_right h3, ite_eq_right h3, (storeObject_eq_storedState _ _ _)]; rfl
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
            rw [lookupTcb_storedState_nonTcb (fun _ h => by cases h) (fun _ h => by cases h)
              (getReply?_some_objects hPs), l2]
            cases lookupTcb st holder with
            | none => rfl
            | some ht =>
              dsimp only
              by_cases h3 : (ht.schedContextBinding.scId? != some scId) = true
              · rw [ite_eq_left h3, ite_eq_left h3]; rfl
              rw [ite_eq_right h3, ite_eq_right h3, (storeObject_eq_storedState _ _ _)]; rfl
          · cases hE

/-- **The refusal `popHeldReplyHead` answers**: the reply stack's outer
caller resolved, then the donation return's or the held pop's refusal. -/
noncomputable def popHeldReplyHeadRefusal? (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) : Option KernelError :=
  match replyStackOuterCaller? st scId with
  | .error e => some e
  | .ok n =>
    if donationRecipientAcceptable st recipient then returnDonatedRefusal? st holder scId recipient n
    else keepDonatedRefusal? st holder scId n

/-- `returnDonatedRefusal?` of the outer caller's word. -/
def returnDonatedRefusalWord? (st : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (outer : UInt64) : Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if sc.boundThread != some serverTid then some (.invalidArgument 0)
    else if !outerCallerAcceptableCode st serverTid originalOwner outer then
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

theorem returnDonatedRefusalWord?_eq (st : SystemState) (serverTid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (originalOwner : SeLe4n.ThreadId)
    (outer : UInt64) :
    returnDonatedRefusalWord? st serverTid scId originalOwner outer =
      returnDonatedRefusal? st serverTid scId originalOwner (SeLe4n.ThreadId.ofLinkCode outer) := by
  unfold returnDonatedRefusalWord? returnDonatedRefusal?
  simp only [← outerCallerAcceptableCode_eq]

/-- `keepDonatedRefusal?` of the outer caller's word. -/
def keepDonatedRefusalWord? (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (outer : UInt64) : Option KernelError :=
  match st.getSchedContext? scId with
  | some sc =>
    if !sc.boundThread.isEqSome holder then some (.invalidArgument 0)
    else if !outerCallerAcceptableCode st holder holder (heldPopOuterCode st holder outer) then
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

theorem keepDonatedRefusalWord?_eq (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (outer : UInt64) :
    keepDonatedRefusalWord? st holder scId outer =
      keepDonatedRefusal? st holder scId (SeLe4n.ThreadId.ofLinkCode outer) := by
  unfold keepDonatedRefusalWord? keepDonatedRefusal?
  simp only [← heldPopOuterCode_eq, ← outerCallerAcceptableCode_eq]

/-- `popHeldReplyHeadRefusal?` as compiled: the outer caller stays the word the
reply stack holds. -/
def popHeldReplyHeadRefusalImpl? (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) : Option KernelError :=
  match replyStackOuterRefusal? st scId with
  | some e => some e
  | none =>
    if donationRecipientAcceptable st recipient then
      returnDonatedRefusalWord? st holder scId recipient (replyStackOuterCode st scId)
    else keepDonatedRefusalWord? st holder scId (replyStackOuterCode st scId)

@[csimp] theorem popHeldReplyHeadRefusal?_eq_impl :
    @popHeldReplyHeadRefusal? = @popHeldReplyHeadRefusalImpl? := by
  funext st holder scId recipient
  unfold popHeldReplyHeadRefusal? popHeldReplyHeadRefusalImpl?
  rw [replyStackOuterCaller?_eq_codes]
  cases replyStackOuterRefusal? st scId with
  | some e => rfl
  | none => simp only [returnDonatedRefusalWord?_eq, keepDonatedRefusalWord?_eq]

theorem popHeldReplyHead_refusal (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) :
    refusalOf (popHeldReplyHead st holder scId recipient) =
      popHeldReplyHeadRefusal? st holder scId recipient := by
  unfold popHeldReplyHead popHeldReplyHeadRefusal? returnDonatedSchedContextResolved
    keepDonatedSchedContextResolved
  cases replyStackOuterCaller? st scId with
  | error e => split <;> rfl
  | ok n =>
    dsimp only
    split
    · exact returnDonatedSchedContext_refusal st holder scId recipient n
    · exact keepDonatedSchedContext_refusal st holder scId n

/-- **The refusal the pre-receive cleanup answers** (`cleanupPreReceiveDonationChecked`):
a receiver holding a loaned context pops its held head; anything else is
untouched. -/
def cleanupPreReceiveRefusal? (st : SystemState) (receiver : SeLe4n.ThreadId) :
    Option KernelError :=
  match lookupTcb st receiver with
  | none => none
  | some t =>
    match t.schedContextBinding with
    | .donated scId owner => popHeldReplyHeadRefusal? st receiver scId owner
    | _ => none

theorem cleanupPreReceiveDonationChecked_refusal (st : SystemState) (receiver : SeLe4n.ThreadId) :
    refusalOf (cleanupPreReceiveDonationChecked st receiver) =
      cleanupPreReceiveRefusal? st receiver := by
  unfold cleanupPreReceiveDonationChecked cleanupPreReceiveRefusal?
  cases lookupTcb st receiver with
  | none => rfl
  | some t =>
    dsimp only
    cases hB : t.schedContextBinding with
    | donated scId owner => exact popHeldReplyHead_refusal _ _ _ _
    | _ => rfl

/-- **The refusal `donateSchedContext` answers**, read off the state it is
handed: its guards before its first write, then the push's own guard, whether
the context's old head is a reply object, and whether the server is a thread
(asked after writes that keep every id's kind, so of the pre-state). -/
noncomputable def donateRefusal? (st : SystemState) (clientTid serverTid : SeLe4n.ThreadId)
    (clientScId : SeLe4n.SchedContextId) : Option KernelError :=
  match st.getSchedContext? clientScId with
  | some sc =>
    if sc.boundThread != some clientTid then some (.invalidArgument 0)
    else
    match lookupTcb st clientTid with
    | none => some .objectNotFound
    | some donorTcb =>
      match donationPushFrame? st donorTcb with
      | .error e => some e
      | .ok (pushRid, _) =>
        match donationPushRefusal? st serverTid sc.scReply pushRid with
        | some e => some e
        | none =>
          if sc.scReply == some pushRid then some (.invalidArgument 0)
          else if (match sc.scReply with
                   | some old => (st.getReply? old).isSome
                   | none => true) = false then some .objectNotFound
          else if (lookupTcb st serverTid).isNone then some .objectNotFound
          else none
  | none => some .objectNotFound

theorem donationPushFrame?_reply {st : SystemState} {t : TCB} {rid : SeLe4n.ReplyId} {r : Reply}
    (h : donationPushFrame? st t = .ok (rid, r)) : st.getReply? rid = some r := by
  unfold donationPushFrame? at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; assumption

theorem donateSchedContext_refusal (st : SystemState) (clientTid serverTid : SeLe4n.ThreadId)
    (clientScId : SeLe4n.SchedContextId) :
    refusalOf (donateSchedContext st clientTid serverTid clientScId) =
      donateRefusal? st clientTid serverTid clientScId := by
  unfold donateSchedContext donateRefusal?
  cases hSc : st.getSchedContext? clientScId with
  | none => rfl
  | some sc =>
    have hO : st.objects[clientScId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    dsimp only
    by_cases h1 : (sc.boundThread != some clientTid) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    cases hD : lookupTcb st clientTid with
    | none => rfl
    | some donorTcb =>
      dsimp only
      cases hF : donationPushFrame? st donorTcb with
      | error e => rfl
      | ok pr =>
        obtain ⟨pushRid, pushReply⟩ := pr
        have hPR := donationPushFrame?_reply hF
        dsimp only
        cases donationPushRefusal? st serverTid sc.scReply pushRid with
        | some e => rfl
        | none =>
          dsimp only
          rw [(storeObject_eq_storedState _ _ _)]; dsimp only
          unfold storeDonationFramePush
          by_cases h2 : (sc.scReply == some pushRid) = true
          · rw [ite_eq_left h2, ite_eq_left h2]; rfl
          rw [ite_eq_right h2, ite_eq_right h2, (storeObject_eq_storedState _ _ _)]; dsimp only
          have hPO' : (storedState clientScId.toObjId (.schedContext
              { sc with boundThreadCode := SeLe4n.ThreadId.linkCode (some serverTid),
                        scReplyCode := pushRid.word }) st).objects[pushRid.toObjId]?
              = some (.reply pushReply) := by
            rw [storedState_getElem?, ite_eq_right]; exact getReply?_some_objects hPR
            intro hE; have := eq_of_beq hE
            have h3 := getReply?_some_objects hPR; rw [← this, hO] at h3; cases h3
          have kA : kindsAgree _ st := (kindsAgree_storedState
            (o := .reply { pushReply with prevCode := SeLe4n.ReplyId.linkCode (sc.scReply), nextFrameCode := 0, headOfCode := clientScId.word })
            (o0 := .reply pushReply) hPO' rfl).trans (kindsAgree_storedState (o := .schedContext
              { sc with boundThreadCode := SeLe4n.ThreadId.linkCode (some serverTid),
                        scReplyCode := pushRid.word }) hO rfl)
          cases hS : sc.scReply with
          | none =>
            rw [ite_eq_right (by simp)]
            dsimp only
            rw [hS] at kA
            have kX := kA
            split
            · next hL =>
              have := kX.lookupTcb clientTid; rw [hL, hD] at this; cases this
            next ct hL =>
            rw [(storeObject_eq_storedState _ _ _)]; dsimp only
            have k2 := (kindsAgree_storedState (o := .tcb { ct with scBindingScCode := 0, scBindingOwnerCode := 0 })
              (lookupTcb_some_objects _ _ _ hL) rfl).trans kX
            split
            · next hS =>
              have := k2.lookupTcb serverTid; rw [hS] at this
              rw [ite_eq_left (by cases hq : lookupTcb st serverTid <;> simp_all)]; rfl
            next stcb hS =>
            have := k2.lookupTcb serverTid; rw [hS] at this
            rw [ite_eq_right (by cases hq : lookupTcb st serverTid <;> simp_all), (storeObject_eq_storedState _ _ _)]; rfl
          | some old =>
            dsimp only
            rw [hS] at kA
            split
            · next e hE =>
              split at hE
              · next hOn =>
                cases hE
                have := kA.getReply? old; rw [hOn] at this
                rw [ite_eq_left (by cases hq : st.getReply? old <;> simp_all)]; rfl
              rw [(storeObject_eq_storedState _ _ _)] at hE; cases hE
            next st2 hE =>
            split at hE
            · cases hE
            next oldR hOs =>
            rw [(storeObject_eq_storedState _ _ _)] at hE; cases hE
            have := kA.getReply? old; rw [hOs] at this
            rw [ite_eq_right (by cases hq : st.getReply? old <;> simp_all)]
            have kX := (kindsAgree_storedState (o := .reply { oldR with nextFrameCode := pushRid.word, headOfCode := 0 })
              (o0 := .reply oldR) (getReply?_some_objects hOs) rfl).trans kA
            split
            · next hL =>
              have := kX.lookupTcb clientTid; rw [hL, hD] at this; cases this
            next ct hL =>
            rw [(storeObject_eq_storedState _ _ _)]; dsimp only
            have k2 := (kindsAgree_storedState (o := .tcb { ct with scBindingScCode := 0, scBindingOwnerCode := 0 })
              (lookupTcb_some_objects _ _ _ hL) rfl).trans kX
            split
            · next hS =>
              have := k2.lookupTcb serverTid; rw [hS] at this
              rw [ite_eq_left (by cases hq : lookupTcb st serverTid <;> simp_all)]; rfl
            next stcb hS =>
            have := k2.lookupTcb serverTid; rw [hS] at this
            rw [ite_eq_right (by cases hq : lookupTcb st serverTid <;> simp_all), (storeObject_eq_storedState _ _ _)]; rfl

/-- **The refusal a call donation answers** (`applyCallDonation`, and its
cross-core form, whose replenishment migration never refuses): only the
donation itself, where an unbound receiver meets a caller holding a context. -/
noncomputable def callDonationRefusal? (st : SystemState) (callerVtid receiverVtid : SeLe4n.ValidThreadId) :
    Option KernelError :=
  match lookupTcb st receiverVtid.val with
  | none => none
  | some receiverTcb =>
    match receiverTcb.schedContextBinding with
    | .unbound =>
      match lookupTcb st callerVtid.val with
      | none => none
      | some callerTcb =>
        match callerTcb.schedContextBinding.scId? with
        | some clientScId => donateRefusal? st callerVtid.val receiverVtid.val clientScId
        | none => none
    | _ => none

theorem applyCallDonation_refusal (st : SystemState) (callerVtid receiverVtid : SeLe4n.ValidThreadId) :
    refusalOf (applyCallDonation st callerVtid receiverVtid) =
      callDonationRefusal? st callerVtid receiverVtid := by
  unfold applyCallDonation callDonationRefusal?
  dsimp only
  cases lookupTcb st receiverVtid.val with
  | none => rfl
  | some rt =>
    dsimp only
    cases rt.schedContextBinding with
    | unbound =>
      dsimp only
      cases lookupTcb st callerVtid.val with
      | none => rfl
      | some ct =>
        dsimp only
        cases ct.schedContextBinding.scId? with
        | none => rfl
        | some sc =>
          dsimp only
          rw [← donateSchedContext_refusal]
          unfold donateSchedContextValid
          cases donateSchedContext st callerVtid.val receiverVtid.val sc <;> rfl
    | _ => rfl

theorem applyCallDonationOnCore_refusal (st : SystemState)
    (callerVtid receiverVtid : SeLe4n.ValidThreadId) (donorHome doneeHome : Concurrency.CoreId) :
    refusalOf (applyCallDonationOnCore st callerVtid receiverVtid donorHome doneeHome) =
      callDonationRefusal? st callerVtid receiverVtid := by
  rw [← applyCallDonation_refusal]
  unfold applyCallDonationOnCore
  cases applyCallDonation st callerVtid receiverVtid with
  | error e => rfl
  | ok st' => dsimp only; split <;> rfl

/-- **The refusal the receive rendezvous's donation answers**
(`applyReceiveRendezvousDonation`): on a dequeued caller, the call donation's,
with both ids required valid. -/
noncomputable def receiveRendezvousDonationRefusal? (st : SystemState) (receiver dequeued : SeLe4n.ThreadId) :
    Option KernelError :=
  if rendezvousDequeuedCall st dequeued then
    match dequeued.toValid?, receiver.toValid? with
    | some donorV, some receiverV => callDonationRefusal? st donorV receiverV
    | _, _ => some (.invalidArgument 0)
  else none

theorem applyReceiveRendezvousDonation_refusal (st : SystemState) (receiver dequeued : SeLe4n.ThreadId) :
    refusalOf (applyReceiveRendezvousDonation st receiver dequeued) =
      receiveRendezvousDonationRefusal? st receiver dequeued := by
  unfold applyReceiveRendezvousDonation receiveRendezvousDonationRefusal?
  split
  · unfold applyRendezvousCallDonation
    cases dequeued.toValid? with
    | none => rfl
    | some d =>
      cases receiver.toValid? with
      | none => rfl
      | some r => exact applyCallDonationOnCore_refusal _ _ _ _ _
  · rfl

/-! ## What the donation pops leave for the receive

The receive reads, after its pre-receive cleanup, only endpoints, each
thread's IPC state and queue links, and which kind of object stands at each id.
The cleanup writes scheduling contexts, reply objects, threads' bindings and the
scheduler, so every one of those reads is the pre-state's
(`receiveReadsKept`). -/

/-- The part of an object the receive reads after its cleanup: an endpoint
whole, a thread off its scheduling-context binding, anything else by kind. -/
noncomputable def receiveView : KernelObject → KernelObject ⊕ KernelObjectType
  | .tcb t => .inl (.tcb { t with scBindingScCode := 0, scBindingOwnerCode := 0 })
  | .endpoint e => .inl (.endpoint e)
  | o => .inr o.objectType

/-- Two states agree on every object the receive reads after its cleanup. -/
abbrev receiveReadsKept (s' s : SystemState) : Prop :=
  ∀ x : SeLe4n.ObjId, (s'.objects[x]?).map receiveView = (s.objects[x]?).map receiveView

theorem receiveReadsKept.refl (s : SystemState) : receiveReadsKept s s := fun _ => rfl

theorem receiveReadsKept.trans {a b c : SystemState} (h₂ : receiveReadsKept c b)
    (h₁ : receiveReadsKept b a) : receiveReadsKept c a := fun x => (h₂ x).trans (h₁ x)

theorem receiveReadsKept_storedState {st : SystemState} {k : SeLe4n.ObjId} {o o0 : KernelObject}
    (h0 : st.objects[k]? = some o0) (hV : receiveView o = receiveView o0) :
    receiveReadsKept (storedState k o st) st := by
  intro x
  rw [storedState_getElem?]
  by_cases hE : k = x
  · subst hE; simp only [beq_self_eq_true, ↓reduceIte, h0, Option.map_some, hV]
  · simp only [beq_iff_eq, hE, ↓reduceIte]

theorem receiveReadsKept_of_objects_eq {s' s : SystemState} (h : s'.objects = s.objects) :
    receiveReadsKept s' s := fun x => by rw [h]

theorem receiveReadsKept_of_offReleaseLinks {s' s : SystemState}
    (h : s'.objectsAgreeOffReleaseLinks s) : receiveReadsKept s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (cases hx; done) | (cases hx; rfl) | (simp only [KernelObject.withoutRelease] at hx; cases hx) | (simp only [KernelObject.withoutRelease] at hx; cases hx; rfl)

theorem receiveReadsKept.kinds {s' s : SystemState} (h : receiveReadsKept s' s) : kindsAgree s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [receiveView] at hx; cases hx)

theorem receiveReadsKept.getEndpoint? {s' s : SystemState} (h : receiveReadsKept s' s)
    (id : SeLe4n.ObjId) : s'.getEndpoint? id = s.getEndpoint? id := by
  have hx := h id
  unfold SystemState.getEndpoint?
  cases h1 : s'.objects[id]? with
  | none => rw [h1] at hx; cases h2 : s.objects[id]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[id]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o' <;> cases o <;> first | rfl | (simp only [receiveView] at hx; cases hx; done) |
        (simp only [receiveView, Sum.inl.injEq, KernelObject.endpoint.injEq] at hx; rw [hx]) |
        (simp only [receiveView] at hx; cases hx; rfl)

/-- A thread off its scheduling-context binding. -/
noncomputable def tcbOffBinding (t : TCB) : TCB := { t with scBindingScCode := 0, scBindingOwnerCode := 0 }

theorem receiveReadsKept.lookupTcb_off {s' s : SystemState} (h : receiveReadsKept s' s)
    (tid : SeLe4n.ThreadId) :
    (lookupTcb s' tid).map tcbOffBinding = (lookupTcb s tid).map tcbOffBinding := by
  have hx := h tid.toObjId
  unfold lookupTcb SystemState.getTcb?
  cases tid.isReserved
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : s'.objects[tid.toObjId]? with
    | none => rw [h1] at hx; cases h2 : s.objects[tid.toObjId]? <;> simp_all
    | some o' =>
      cases h2 : s.objects[tid.toObjId]? with
      | none => rw [h1, h2] at hx; cases hx
      | some o =>
        rw [h1, h2] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        cases o' <;> cases o <;> first | rfl | (simp only [receiveView] at hx; cases hx; done) |
          (simp only [receiveView, Sum.inl.injEq, KernelObject.tcb.injEq] at hx
           simp only [Option.map_some, tcbOffBinding]; rw [hx]) |
          (simp only [receiveView] at hx; cases hx; rfl)
  · rfl

/-- **The enqueue's refusal is read alike** on two states agreeing on what
the receive reads. -/
theorem enqueueRefusal?_of_receiveReadsKept {s' s : SystemState} (h : receiveReadsKept s' s)
    (endpointId : SeLe4n.ObjId) (isReceiveQ : Bool) (tid : SeLe4n.ThreadId) :
    enqueueRefusal? endpointId isReceiveQ tid s' = enqueueRefusal? endpointId isReceiveQ tid s := by
  have hE := h.getEndpoint? endpointId
  have hK := h.kinds endpointId
  have hT := h.lookupTcb_off tid
  unfold enqueueRefusal?
  have hO : ∀ st : SystemState, st.getObject? endpointId = st.objects[endpointId]? := fun _ => rfl
  rw [hO, hO]
  unfold SystemState.getEndpoint? at hE
  cases h1 : s'.objects[endpointId]? with
  | none => rw [h1] at hK; cases h2 : s.objects[endpointId]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[endpointId]? with
    | none => rw [h1, h2] at hK; cases hK
    | some o =>
      rw [h1, h2] at hE hK
      cases o' <;> cases o <;> simp only [Option.map_some, Option.some.injEq,
        KernelObject.objectType, reduceCtorEq] at hK hE ⊢
      · subst hE
        cases hs' : lookupTcb s' tid <;> cases hs : lookupTcb s tid <;> rw [hs', hs] at hT <;>
          simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hT
        all_goals try rfl
        next t' t =>
          have e1 : t'.ipcState = t.ipcState := (congrArg TCB.ipcState hT : (tcbOffBinding t').ipcState = (tcbOffBinding t).ipcState)
          have e2 : t'.queuePPrev = t.queuePPrev := (congrArg TCB.queuePPrev hT : (tcbOffBinding t').queuePPrev = (tcbOffBinding t).queuePPrev)
          have e3 : t'.queuePrev = t.queuePrev := (congrArg TCB.queuePrev hT : (tcbOffBinding t').queuePrev = (tcbOffBinding t).queuePrev)
          have e4 : t'.queueNext = t.queueNext := (congrArg TCB.queueNext hT : (tcbOffBinding t').queueNext = (tcbOffBinding t).queueNext)
          have hAll : ∀ tl, (lookupTcb s' tl).isSome = (lookupTcb s tl).isSome := h.kinds.lookupTcb
          simp only [e1, e2, e3, e4, hAll]

theorem receiveReadsKept_markKeyChangeFrom (pre st : SystemState) (tid : SeLe4n.ThreadId) :
    receiveReadsKept (markKeyChangeFrom pre st tid) st :=
  receiveReadsKept_of_objects_eq (markKeyChangeFrom_objects pre st tid)

/-- A head pop writes only reply objects. -/
theorem storeDonationHeadPop_receiveReadsKept {scId : SeLe4n.SchedContextId}
    {head? : Option StackFrame} {st st' : SystemState}
    (h : storeDonationHeadPop scId head? st = .ok st') : receiveReadsKept st' st := by
  cases head? with
  | none => cases h; exact .refl _
  | some hd =>
    obtain ⟨rid, r⟩ := hd
    simp only [storeDonationHeadPop_some, storeDonationHeadClear_some] at h
    cases hR1 : st.getReply? rid with
    | none => rw [hR1] at h; cases h
    | some r1 =>
      rw [hR1] at h; dsimp only at h; rw [(storeObject_eq_storedState _ _ _)] at h; dsimp only at h
      have k1 := receiveReadsKept_storedState (o := .reply { r1 with prevCode := 0, nextFrameCode := 0, headOfCode := 0 })
        (getReply?_some_objects hR1) rfl
      cases hP : r.prev with
      | none => rw [hP] at h; cases h; exact k1
      | some p =>
        rw [hP] at h
        simp only [storeReplyReHead_some] at h
        split at h
        · next r2 hR2 =>
          rw [(storeObject_eq_storedState _ _ _)] at h; cases h
          exact (receiveReadsKept_storedState (o := .reply { r2 with nextFrameCode := 0, headOfCode := scId.word })
            (getReply?_some_objects hR2) rfl).trans k1
        · cases h

/-- A donation return writes the context, reply objects, two threads'
bindings and the scheduler. -/
theorem returnDonatedSchedContext_receiveReadsKept {st st' : SystemState}
    {serverTid : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {originalOwner : SeLe4n.ThreadId}
    {newOwner? : Option SeLe4n.ThreadId}
    (h : returnDonatedSchedContext st serverTid scId originalOwner newOwner? = .ok st') :
    receiveReadsKept st' st := by
  unfold returnDonatedSchedContext at h
  cases hSc : st.getSchedContext? scId with
  | none => rw [hSc] at h; cases h
  | some sc =>
    rw [hSc] at h; dsimp only at h
    have hO : st.objects[scId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases hH : donationHeadOf? st scId sc with
    | error e => rw [hH] at h; cases h
    | ok head? =>
      rw [hH] at h; dsimp only at h
      rw [(storeObject_eq_storedState _ _ _)] at h; dsimp only at h
      have k1 := receiveReadsKept_storedState (o := .schedContext
        (donationReturnSchedContext sc originalOwner (head?.bind fun p => p.2.prev))) hO rfl
      split at h
      · cases h
      next st2 hP =>
      have k2 := (storeDonationHeadPop_receiveReadsKept hP).trans k1
      split at h
      · cases h
      next ct hL =>
      rw [(storeObject_eq_storedState _ _ _)] at h; dsimp only at h
      have k3 := (receiveReadsKept_storedState (o := .tcb { ct with
          scBindingScCode := SchedContextBinding.scCode (donationReturnBinding scId newOwner?),
          scBindingOwnerCode := SchedContextBinding.ownerCode (donationReturnBinding scId newOwner?) })
        (lookupTcb_some_objects _ _ _ hL) rfl).trans k2
      split at h
      · cases h
      next stcb hS =>
      rw [(storeObject_eq_storedState _ _ _)] at h; cases h
      exact (receiveReadsKept_markKeyChangeFrom _ _ _).trans <|
        (receiveReadsKept_markKeyChangeFrom _ _ _).trans <|
        (receiveReadsKept_storedState (o := .tcb { stcb with scBindingScCode := 0, scBindingOwnerCode := 0 })
          (lookupTcb_some_objects _ _ _ hS) rfl).trans k3

/-- A held pop writes the context, reply objects and the holder's binding. -/
theorem keepDonatedSchedContext_receiveReadsKept {st st' : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {newOwner? : Option SeLe4n.ThreadId}
    (h : keepDonatedSchedContext st holder scId newOwner? = .ok st') :
    receiveReadsKept st' st := by
  unfold keepDonatedSchedContext at h
  cases hSc : st.getSchedContext? scId with
  | none => rw [hSc] at h; cases h
  | some sc =>
    rw [hSc] at h; dsimp only at h
    have hO : st.objects[scId.toObjId]? = some (.schedContext sc) := by
      unfold SystemState.getSchedContext? at hSc; split at hSc <;> simp_all
    split at h; · cases h
    split at h; · cases h
    cases hH : donationHeadOf? st scId sc with
    | error e => rw [hH] at h; cases h
    | ok head? =>
      rw [hH] at h; dsimp only at h
      rw [(storeObject_eq_storedState _ _ _)] at h; dsimp only at h
      have k1 := receiveReadsKept_storedState (o := .schedContext
        (donationSeverSchedContext sc (head?.bind fun p => p.2.prev))) hO rfl
      split at h
      · cases h
      next st2 hP =>
      have k2 := (storeDonationHeadPop_receiveReadsKept hP).trans k1
      split at h
      · cases h
      next ht hL =>
      split at h
      · cases h
      rw [(storeObject_eq_storedState _ _ _)] at h; cases h
      exact (receiveReadsKept_storedState (o := .tcb { ht with
          scBindingScCode := SchedContextBinding.scCode
            (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)),
          scBindingOwnerCode := SchedContextBinding.ownerCode
            (donationReturnBinding scId (heldPopOwner? ht.schedContextBinding newOwner?)) })
        (lookupTcb_some_objects _ _ _ hL) rfl).trans k2

/-- **The pre-receive cleanup keeps what the receive reads.** -/
theorem cleanupPreReceiveDonationChecked_receiveReadsKept {st st' : SystemState}
    {receiver : SeLe4n.ThreadId}
    (h : cleanupPreReceiveDonationChecked st receiver = .ok st') : receiveReadsKept st' st := by
  unfold cleanupPreReceiveDonationChecked at h
  split at h
  · cases h; exact .refl _
  · split at h
    · unfold popHeldReplyHead returnDonatedSchedContextResolved keepDonatedSchedContextResolved at h
      split at h
      · split at h
        · cases h
        · exact returnDonatedSchedContext_receiveReadsKept h
      · split at h
        · cases h
        · exact keepDonatedSchedContext_receiveReadsKept h
    · cases h; exact .refl _

end SeLe4n.Kernel
