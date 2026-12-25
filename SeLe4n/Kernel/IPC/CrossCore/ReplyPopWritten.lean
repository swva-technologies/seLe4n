/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopRefusalCode
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallHandoff
import SeLe4n.Kernel.IPC.Operations.HeldContextPopInPlace
import SeLe4n.Kernel.IPC.Operations.UnheldContextPopInPlace

/-!
# The reply's pop, written for every shape

WS-SX SX53.3 (no specification fallback): seL4-MCS's `reply_pop` as one
in-place router (`replyPopWritten`) over the four pops it can make — the
donation handed back from a holder (`replyDonationPopInPlace`) or from no
holder (`returnUnheldSchedContextInPlace`, settled), or the head popped off the
context alone (`keepDonatedSchedContextInPlace`, `severUnheldSchedContextInPlace`)
— and the proof that it is the specification's pop (`applyReplyDonationOnCore`)
on every state on which that pop refuses nothing
(`applyReplyDonationOnCore_written`).  Every guard the in-place pops' own
equalities ask for (each slot holding its object, the frame below linked up to
the head) follows from the objects the pop reads and from its refusal answering
nothing, so the router asks no gate of its own.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

section PopHeadFacts

variable {st : SystemState} {rid : SeLe4n.ReplyId} {rp : Reply} {s : SeLe4n.SchedContextId}

/-- **The frame below a head whose outer resolution answers**: a reply object
other than the head, linked up to it, with a caller, at a slot that holds it. -/
theorem popBelow_of_outer (hRp : st.getReply? rid = some rp) (hN : rp.next = some (.head s))
    (hK : popOuterRefusalCode st rid rp = 0) :
    ∀ b, rp.prev = some b → b ≠ rid ∧ (∃ bR, st.getReply? b = some bR ∧
      bR.next = some (.frame rid) ∧ bR.callerCode ≠ 0) ∧
      storeLeavesIndexAndTypes st b.toObjId .reply = true ∧
      st.objects.findsKey b.toObjId = true := by
  intro b hb
  unfold popOuterRefusalCode at hK
  rw [hb] at hK
  dsimp only at hK
  cases hB : st.getReply? b with
  | none => rw [hB] at hK; cases hK
  | some bR =>
    rw [hB] at hK
    dsimp only at hK
    obtain ⟨f, hF, hFv⟩ : ∃ f, bR.next = some (.frame f) ∧ f.word = rid.word := by
      revert hK
      cases hn : bR.next with
      | none => intro hK; simp at hK
      | some l =>
        cases l with
        | head _ => intro hK; simp at hK
        | frame f =>
          intro hK
          refine ⟨f, rfl, ?_⟩
          by_cases h : f.word = rid.word
          · exact h
          · simp [h] at hK
    have hfr : f = rid := by cases f; cases rid; simp only at hFv; rw [hFv]
    subst hfr
    have hC : bR.callerCode ≠ 0 := by
      intro h0; rw [hF] at hK; simp [h0] at hK
    have hBO : st.objects[b.toObjId]? = some (.reply bR) :=
      (SystemState.getReply?_eq_some_iff _ _ _).mp hB
    refine ⟨?_, ⟨bR, rfl, hF, hC⟩, ?_, ObjectStore.findsKey_of_getElem? hBO⟩
    · intro e; subst e
      rw [hRp] at hB; cases hB; rw [hN] at hF; cases hF
    · have := storeLeavesIndexAndTypes_of_getElem? hBO (by simp [KernelObject.objectType])
      simpa only [KernelObject.objectType] using this

end PopHeadFacts

section SeverInPlace

/-- **The sever, in place** (seL4-MCS's `reply_pop` at a context no thread
holds, its recipient holding a context of its own): the context's head moved to
the frame below, the popped head's links cleared and the frame below re-headed;
no binding written.  The links it stores are the cells the head already holds,
so the sever builds nothing.  The identity where a read the specification
refuses on finds nothing (`severUnheldSchedContextResolved_eq_inPlace` states
the states on which it is the specification's). -/
@[noinline] def severUnheldSchedContextInPlace (st : SystemState)
    (scId : SeLe4n.SchedContextId) : SystemState :=
  match st.getSchedContext? scId with
  | none => st
  | some sc =>
    match sc.scReply with
    | none => st
    | some hr =>
      match st.getReply? hr with
      | none => st
      | some r =>
        let pc := r.prevCode
        let nf := r.nextFrameCode
        let ho := r.headOfCode
        let s1 := st.updateSchedContext scId fun s => { s with scReplyCode := SeLe4n.ReplyId.linkCode r.prev }
        let s2 := s1.modifyObject hr.toObjId
          (SystemState.mapReplyObject fun x => { x with prevCode := 0, nextFrameCode := 0, headOfCode := 0 })
        match SeLe4n.ReplyId.ofLinkCode pc with
        | none => s2
        | some b => s2.modifyObject b.toObjId
            (SystemState.mapReplyObject fun x => { x with nextFrameCode := ReplyStackLink.frameCode (ReplyStackLink.ofCodes nf ho), headOfCode := ReplyStackLink.headCode (ReplyStackLink.ofCodes nf ho) })

/-- **The sever, in place, is the specification's**: on a state whose checks
pass (the context unheld and heading a stack at `hr`, the frame below linked up
to it with a caller) and whose writes each find their key in place. -/
theorem severUnheldSchedContextResolved_eq_inPlace (st : SystemState)
    (scId : SeLe4n.SchedContextId) (sc : SchedContext) (hr : SeLe4n.ReplyId) (r : Reply)
    (hSc : st.getSchedContext? scId = some sc) (hBT : sc.boundThreadCode = 0)
    (hHead : sc.scReply = some hr) (hR : st.getReply? hr = some r)
    (hNext : r.next = some (.head scId))
    (hBelow : ∀ b, r.prev = some b → b ≠ hr ∧ (∃ bR, st.getReply? b = some bR ∧
      bR.next = some (.frame hr) ∧ bR.callerCode ≠ 0) ∧
      storeLeavesIndexAndTypes st b.toObjId .reply = true ∧
      st.objects.findsKey b.toObjId = true)
    (hLsc : storeLeavesIndexAndTypes st scId.toObjId .schedContext = true)
    (hFsc : st.objects.findsKey scId.toObjId = true)
    (hLr : storeLeavesIndexAndTypes st hr.toObjId .reply = true)
    (hFr : st.objects.findsKey hr.toObjId = true) :
    severUnheldSchedContextResolved st scId = .ok (severUnheldSchedContextInPlace st scId) := by
  obtain ⟨hD, hRes⟩ := replyStackOuterCaller?_of_head st scId sc hr r hSc hHead hR hNext
    (fun b hb => (hBelow b hb).2.1)
  have hScO : st.objects[scId.toObjId]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  have hRO : st.objects[hr.toObjId]? = some (.reply r) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hR
  have hScR : scId.toObjId ≠ hr.toObjId := fun h => by rw [h, hRO] at hScO; cases hScO
  unfold severUnheldSchedContextResolved
  rw [hRes]
  simp only []
  unfold severUnheldSchedContext severUnheldSchedContextInPlace
  simp only [Reply.ofLinkCode_prevCode, Reply.ofCodes_nextCodes]
  rw [hSc]
  simp only [hBT, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hD, hHead, hR,
    Option.bind_some]
  unfold donationSeverSchedContext
  rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hLsc),
    SystemState.updateSchedContext_eq_of_some hSc]
  simp only []
  generalize hS1 : ({ st with objects := st.objects.insert scId.toObjId (.schedContext
    { sc with scReplyCode := SeLe4n.ReplyId.linkCode (r.prev) }) } : SystemState) = S1
  have hO1 : ∀ x, scId.toObjId ≠ x → S1.objects[x]? = st.objects[x]? := fun x hx => by
    rw [← hS1]; exact ObjectStore.getElem?_insert_ne_of_findsKey x _ hFsc hx
  have hK1 : ∀ x, S1.objects.findsKey x = st.objects.findsKey x := fun x => by
    rw [← hS1]; exact ObjectStore.findsKey_insert_of_findsKey x _ hFsc
  have hL1 : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes S1 id ty = true := fun h => by
    rw [← hS1]; exact storeLeavesIndexAndTypes_insert_inPlace_of_leaves hFsc (by simpa only [KernelObject.objectType] using hLsc) h
  have hR1 : S1.objects[hr.toObjId]? = some (.reply r) := (hO1 _ hScR).trans hRO
  rw [storeDonationHeadPop_some, storeDonationHeadClear_some,
    (SystemState.getReply?_eq_some_iff _ _ _).mpr hR1]
  simp only []
  rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hL1 hLr)]
  simp only []
  have hM2 : S1.modifyObject hr.toObjId (SystemState.mapReplyObject fun x =>
        { x with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) =
      { S1 with objects := S1.objects.insert hr.toObjId (.reply { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) } := by
    unfold SystemState.modifyObject
    rw [ObjectStore.modify_of_getElem? (by exact hR1)]
    rfl
  rw [hM2]
  have hFr1 := (hK1 _).trans hFr
  generalize hS2 : ({ S1 with objects := S1.objects.insert hr.toObjId (.reply
    { r with prevCode := 0, nextFrameCode := 0, headOfCode := 0 }) } : SystemState) = S2
  have hO2 : ∀ x, hr.toObjId ≠ x → S2.objects[x]? = S1.objects[x]? := fun x hx => by
    rw [← hS2]; exact ObjectStore.getElem?_insert_ne_of_findsKey x _ hFr1 hx
  have hK2 : ∀ x, S2.objects.findsKey x = st.objects.findsKey x := fun x => by
    rw [← hS2]; exact (ObjectStore.findsKey_insert_of_findsKey x _ hFr1).trans (hK1 x)
  have hL2 : ∀ {id ty}, storeLeavesIndexAndTypes st id ty = true →
      storeLeavesIndexAndTypes S2 id ty = true := fun h => by
    rw [← hS2]; exact storeLeavesIndexAndTypes_insert_inPlace_of_leaves hFr1 (by simpa only [KernelObject.objectType] using hL1 hLr) (hL1 h)
  cases hP : r.prev with
  | none => rfl
  | some b =>
    obtain ⟨hbNe, ⟨bR, hBR, _, _⟩, hLb, hFb⟩ := hBelow b hP
    have hBO : st.objects[b.toObjId]? = some (.reply bR) :=
      (SystemState.getReply?_eq_some_iff _ _ _).mp hBR
    have hRB : hr.toObjId ≠ b.toObjId :=
      fun h => hbNe (SeLe4n.ReplyId.toObjId_injective _ _ h).symm
    have hScB : scId.toObjId ≠ b.toObjId := fun h => by rw [h, hBO] at hScO; cases hScO
    have hB2 : S2.objects[b.toObjId]? = some (.reply bR) :=
      ((hO2 _ hRB).trans (hO1 _ hScB)).trans hBO
    rw [storeReplyReHead_some, (SystemState.getReply?_eq_some_iff _ _ _).mpr hB2]
    simp only []
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using hL2 hLb)]
    show _ = Except.ok (S2.modifyObject b.toObjId (SystemState.mapReplyObject fun x =>
      { x with nextFrameCode := ReplyStackLink.frameCode (r.next), headOfCode := ReplyStackLink.headCode (r.next) }))
    unfold SystemState.modifyObject
    rw [ObjectStore.modify_of_getElem? (by exact hB2), hNext]
    rfl

end SeverInPlace

section PopBranchesWritten

variable {st : SystemState} {rid : SeLe4n.ReplyId} {rp : Reply} {s : SeLe4n.SchedContextId}
  {sc : SchedContext}

/-- A slot holding an object other than a VSpace root passes the store check at
its own kind. -/
theorem storeLeaves_of_obj {id : SeLe4n.ObjId} {o : KernelObject} {ty : KernelObjectType}
    (ho : st.objects[id]? = some o) (ht : o.objectType = ty) (hv : ty ≠ .vspaceRoot) :
    storeLeavesIndexAndTypes st id ty = true := by
  subst ht; exact storeLeavesIndexAndTypes_of_getElem? ho hv

/-- A thread `lookupTcb` resolves: unreserved, its TCB at its slot. -/
theorem lookupTcb_facts {t : SeLe4n.ThreadId} {tcb : TCB} (h : lookupTcb st t = some tcb) :
    t.isReserved = false ∧ st.getTcb? t = some tcb ∧
      storeLeavesIndexAndTypes st t.toObjId .tcb = true ∧ st.objects.findsKey t.toObjId = true := by
  have hO := lookupTcb_some_objects st t tcb h
  refine ⟨by simpa using lookupTcb_some_not_reserved st t tcb h,
    (SystemState.getTcb?_eq_some_iff _ _ _).mpr hO,
    storeLeaves_of_obj hO rfl (by decide), ObjectStore.findsKey_of_getElem? hO⟩

/-- The head context's and the head's slots pass the store check. -/
theorem popHead_slots (hRp : st.getReply? rid = some rp) (hSc : st.getSchedContext? s = some sc) :
    storeLeavesIndexAndTypes st s.toObjId .schedContext = true ∧
      st.objects.findsKey s.toObjId = true ∧
      storeLeavesIndexAndTypes st rid.toObjId .reply = true ∧
      st.objects.findsKey rid.toObjId = true := by
  have hS := (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  have hR := (SystemState.getReply?_eq_some_iff _ _ _).mp hRp
  exact ⟨storeLeaves_of_obj hS rfl (by decide), ObjectStore.findsKey_of_getElem? hS,
    storeLeaves_of_obj hR rfl (by decide), ObjectStore.findsKey_of_getElem? hR⟩

/-- **The unheld return, written**: where its refusal answers nothing, the
resolved unheld pop is the in-place one. -/
theorem returnUnheld_written (c : SeLe4n.ThreadId)
    (hRp : st.getReply? rid = some rp) (hN : rp.next = some (.head s))
    (hSc : st.getSchedContext? s = some sc) (hSR : sc.scReply = some rid)
    (hK : popOuterRefusalCode st rid rp = 0)
    (hRef : returnUnheldRefusal? st s c (SeLe4n.ThreadId.ofLinkCode (popOuterCode st rp)) = none) :
    returnUnheldSchedContextResolved st s c = .ok (returnUnheldSchedContextInPlace st c s) := by
  unfold returnUnheldRefusal? at hRef
  rw [hSc] at hRef
  dsimp only at hRef
  rw [donationHeadOf?_at_head hRp hN hSR] at hRef
  dsimp only at hRef
  split at hRef; · cases hRef
  next hB0 =>
  split at hRef; · cases hRef
  next h0 =>
  split at hRef; · cases hRef
  next hO =>
  split at hRef; · cases hRef
  next hA =>
  have hPP : ∀ b, rp.prev = some b → (st.getReply? b).isSome = true := fun b hb => by
    obtain ⟨_, ⟨bR, hBR, _⟩, _⟩ := popBelow_of_outer hRp hN hK b hb
    rw [hBR]; rfl
  obtain ⟨ot, hOt⟩ : ∃ ot, lookupTcb st c = some ot := by
    revert hRef
    cases h : lookupTcb st c with
    | some ot => intro _; exact ⟨ot, rfl⟩
    | none =>
      obtain ⟨q, hP⟩ : ∃ q, rp.prev = q := ⟨_, rfl⟩
      cases q with
      | none => simp [hP]
      | some b => simp [hP, hPP b hP]
  obtain ⟨hORes, hOT, hLo, _⟩ := lookupTcb_facts hOt
  obtain ⟨hLsc, hFsc, hLr, hFr⟩ := popHead_slots hRp hSc
  exact returnUnheldSchedContextResolved_eq_inPlace st c s sc rid rp ot
    (by simpa using h0) hSc (by simpa using hB0) hSR hRp hN (popBelow_of_outer hRp hN hK)
    (by simpa using hO) (by simpa using hA) hORes hOT hLsc hFsc hLr hFr hLo

/-- **The donation return, written**: where its refusal answers nothing and the
the resolved return is the in-place one. -/
theorem returnDonated_written (holder c : SeLe4n.ThreadId)
    (hRp : st.getReply? rid = some rp) (hN : rp.next = some (.head s))
    (hSc : st.getSchedContext? s = some sc) (hSR : sc.scReply = some rid)
    (hK : popOuterRefusalCode st rid rp = 0)
    (hRef : returnDonatedRefusal? st holder s c
      (SeLe4n.ThreadId.ofLinkCode (popOuterCode st rp)) = none) :
    returnDonatedSchedContextResolved st holder s c =
      .ok (returnDonatedSchedContextInPlace st holder c s) := by
  have hPP : ∀ b, rp.prev = some b → (st.getReply? b).isSome = true := fun b hb => by
    obtain ⟨_, ⟨bR, hBR, _⟩, _⟩ := popBelow_of_outer hRp hN hK b hb
    rw [hBR]; rfl
  unfold returnDonatedRefusal? at hRef
  rw [hSc] at hRef
  dsimp only at hRef
  rw [donationHeadOf?_at_head hRp hN hSR] at hRef
  dsimp only at hRef
  split at hRef; · cases hRef
  next hB =>
  split at hRef; · cases hRef
  next hO =>
  split at hRef; · cases hRef
  next hA =>
  obtain ⟨⟨ot, hOt⟩, ⟨ht, hHt⟩⟩ : (∃ ot, lookupTcb st c = some ot) ∧
      ∃ ht, lookupTcb st holder = some ht := by
    revert hRef
    cases h : lookupTcb st c with
    | none =>
      obtain ⟨q, hP⟩ : ∃ q, rp.prev = q := ⟨_, rfl⟩
      cases q with
      | none => simp [hP]
      | some b => simp [hP, hPP b hP]
    | some ot =>
      cases h2 : lookupTcb st holder with
      | none =>
        obtain ⟨q, hP⟩ : ∃ q, rp.prev = q := ⟨_, rfl⟩
        cases q with
        | none => simp [hP]
        | some b => simp [hP, hPP b hP]
      | some ht => intro _; exact ⟨⟨ot, rfl⟩, ⟨ht, rfl⟩⟩
  obtain ⟨hORes, hOT, hLo, hFo⟩ := lookupTcb_facts hOt
  obtain ⟨hHRes, hHT, hLh, _⟩ := lookupTcb_facts hHt
  obtain ⟨hLsc, hFsc, hLr, hFr⟩ := popHead_slots hRp hSc
  exact returnDonatedSchedContextResolved_eq_inPlace st holder c s sc rid rp ot ht hSc
    (by simpa using hB) hSR hRp hN (popBelow_of_outer hRp hN hK)
    (by simpa using hO) (by simpa using hA) hORes hHRes hOT hHT hLsc hFsc hLr hFr hLo hFo hLh

/-- **The held pop, written**: where its refusal answers nothing, the resolved
held pop is the in-place one. -/
theorem keepDonated_written (holder : SeLe4n.ThreadId)
    (hRp : st.getReply? rid = some rp) (hN : rp.next = some (.head s))
    (hSc : st.getSchedContext? s = some sc) (hSR : sc.scReply = some rid)
    (hK : popOuterRefusalCode st rid rp = 0)
    (hRef : keepDonatedRefusal? st holder s
      (SeLe4n.ThreadId.ofLinkCode (popOuterCode st rp)) = none) :
    keepDonatedSchedContextResolved st holder s =
      .ok (keepDonatedSchedContextInPlace st holder s) := by
  have hPP : ∀ b, rp.prev = some b → (st.getReply? b).isSome = true := fun b hb => by
    obtain ⟨_, ⟨bR, hBR, _⟩, _⟩ := popBelow_of_outer hRp hN hK b hb
    rw [hBR]; rfl
  unfold keepDonatedRefusal? at hRef
  rw [hSc] at hRef
  dsimp only at hRef
  rw [donationHeadOf?_at_head hRp hN hSR] at hRef
  dsimp only at hRef
  split at hRef; · cases hRef
  next hB =>
  split at hRef; · cases hRef
  next hO =>
  obtain ⟨ht, hHt, hS⟩ : ∃ ht, lookupTcb st holder = some ht ∧
      ht.schedContextBinding.scId?.isEqSome s = true := by
    revert hRef
    cases h : lookupTcb st holder with
    | none =>
      obtain ⟨q, hP⟩ : ∃ q, rp.prev = q := ⟨_, rfl⟩
      cases q with
      | none => simp [hP]
      | some b => simp [hP, hPP b hP]
    | some ht =>
      obtain ⟨q, hP⟩ : ∃ q, rp.prev = q := ⟨_, rfl⟩
      cases q with
      | none => simp only [hP, Bool.true_eq_false, ↓reduceIte]; intro hR; exact ⟨ht, rfl, by simpa using hR⟩
      | some b => simp only [hP, hPP b hP, Bool.true_eq_false, ↓reduceIte]; intro hR; exact ⟨ht, rfl, by simpa using hR⟩
  obtain ⟨hHRes, hHT, hLh, _⟩ := lookupTcb_facts hHt
  obtain ⟨hLsc, hFsc, hLr, hFr⟩ := popHead_slots hRp hSc
  have hBT : sc.boundThread = some holder := by
    revert hB; cases sc.boundThread with
    | none => simp
    | some x => simp
  exact keepDonatedSchedContextResolved_eq_inPlace st holder s sc rid rp ht hSc hBT hSR hRp hN
    (popBelow_of_outer hRp hN hK) (by simpa using hO) hHRes hHT
    (by rw [← scId?_isEqSome_eq_linkIs]; exact hS) hLsc hFsc hLr hFr hLh

/-- **The sever, written**: at an unheld head whose frame below resolves, the
resolved sever is the in-place one. -/
theorem severUnheld_written
    (hRp : st.getReply? rid = some rp) (hN : rp.next = some (.head s))
    (hSc : st.getSchedContext? s = some sc) (hSR : sc.scReply = some rid)
    (hK : popOuterRefusalCode st rid rp = 0) (hB0 : sc.boundThreadCode = 0) :
    severUnheldSchedContextResolved st s = .ok (severUnheldSchedContextInPlace st s) := by
  obtain ⟨hLsc, hFsc, hLr, hFr⟩ := popHead_slots hRp hSc
  exact severUnheldSchedContextResolved_eq_inPlace st s sc rid rp hSc hB0 hSR hRp hN
    (popBelow_of_outer hRp hN hK) hLsc hFsc hLr hFr

end PopBranchesWritten

section ReplyPopWritten

/-- **The reply's pop, written** (seL4-MCS's `reply_pop`, every shape): at the
context the answered reply `rid` heads (and that names it back), the donation
handed back to the answered caller `c` where `c` holds no context
(`replyDonationPopInPlace` from the holder, `returnUnheldSchedContextInPlace`
settled on `home` from no holder), and otherwise the head popped off the
context alone (`keepDonatedSchedContextInPlace`, `severUnheldSchedContextInPlace`);
the identity where `rid` heads no context.  Every read is a code, so the router
builds nothing; `applyReplyDonationOnCore_written` states it is the
specification's pop wherever that pop refuses nothing. -/
@[noinline] def replyPopWritten (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
    (home : CoreId) (keepCurrent : Bool) (core : CoreId) : SystemState :=
  match st.getReply? rid with
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        if (match sc.scReply with
            | some h => h.word == rid.word
            | none => false) then
          let h := sc.boundThreadCode
          if h = 0 then
            if recipientAcceptableCode st c then
              SchedContextOps.settleReturnedContext (returnUnheldSchedContextInPlace st c s) home s
            else severUnheldSchedContextInPlace st s
          else
            if recipientAcceptableCode st c then
              replyDonationPopInPlace st c ⟨h⟩ s home keepCurrent core
            else keepDonatedSchedContextInPlace st ⟨h⟩ s
        else st
      | none => st
    | _ => st
  | none => st

/-- **The reply's pop is the written pop** wherever the specification's pop
refuses nothing (`replyPopRefusal?`). -/
theorem applyReplyDonationOnCore_written (st : SystemState) (rid : SeLe4n.ReplyId)
    (cv : SeLe4n.ValidThreadId) (home : CoreId) (keep : Bool) (core : CoreId)
    (hOk : replyPopRefusal? st rid cv.val = none) :
    applyReplyDonationOnCore st rid cv home keep core =
      .ok (replyPopWritten st rid cv.val home keep core) := by
  unfold replyPopWritten
  cases hRp : st.getReply? rid with
  | none =>
    have hC : replyFrameHeadContext? st rid = none := by
      unfold replyFrameHeadContext?; rw [hRp]
    unfold applyReplyDonationOnCore
    rw [replyFrameHeadHolder?_of_no_head _ _ hC]
    exact popUnheldReplyHead_of_no_head _ _ _ _ hC
  | some rp =>
    dsimp only
    obtain ⟨nx, hNx⟩ : ∃ nx, rp.next = nx := ⟨_, rfl⟩
    have hNoHead : (∀ s, nx ≠ some (.head s)) →
        applyReplyDonationOnCore st rid cv home keep core = .ok st := by
      intro hn
      have hC : replyFrameHeadContext? st rid = none := by
        unfold replyFrameHeadContext?; rw [hRp]
        dsimp only
        rw [hNx]
        rcases nx with _ | ⟨_ | _⟩
        · rfl
        · rfl
        · exact absurd rfl (hn _)
      unfold applyReplyDonationOnCore
      rw [replyFrameHeadHolder?_of_no_head _ _ hC]
      exact popUnheldReplyHead_of_no_head _ _ _ _ hC
    rcases nx with _ | ⟨f | s⟩
    · simp only [hNx]; exact hNoHead (fun _ e => by cases e)
    · simp only [hNx]; exact hNoHead (fun _ e => by cases e)
    simp only [hNx]
    have hNoCtx : replyFrameHeadContext? st rid = none →
        applyReplyDonationOnCore st rid cv home keep core = .ok st := fun hC => by
      unfold applyReplyDonationOnCore
      rw [replyFrameHeadHolder?_of_no_head _ _ hC]
      exact popUnheldReplyHead_of_no_head _ _ _ _ hC
    cases hSc : st.getSchedContext? s with
    | none =>
      apply hNoCtx
      unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hNx]; dsimp only; rw [hSc]
    | some sc =>
    dsimp only
    have hCtxNone : (sc.scReply == some rid) = false → replyFrameHeadContext? st rid = none := by
      intro hT
      unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hNx]; dsimp only; rw [hSc]
      dsimp only; rw [ite_eq_right (by simp [hT])]
    cases hS : sc.scReply with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hNoCtx (hCtxNone (by rw [hS]; rfl))
    | some hh =>
    by_cases hEq : ¬ hh = rid
    · have hv : (hh.word == rid.word) = false := by
        cases hh; cases rid; simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; exact hEq (by rw [e])
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact hNoCtx (hCtxNone (by rw [hS]; simp [hEq]))
    simp only [Classical.not_not] at hEq
    rw [hEq] at hS
    simp only [hEq, beq_self_eq_true, ↓reduceIte]
    have hSR : sc.scReply = some rid := hS
    have hC : replyFrameHeadContext? st rid = some s := by
      unfold replyFrameHeadContext?; rw [hRp]; dsimp only; rw [hNx]; dsimp only; rw [hSc]
      dsimp only; rw [ite_eq_left (by simp [hS])]
    have hOuter := replyStackOuterCaller?_at_head hRp hNx hSc hSR
    have hHolder : replyFrameHeadHolder? st rid = (sc.boundThread).map (fun h => (s, h)) := by
      unfold replyFrameHeadHolder?; rw [hC]; simp only [hSc, Option.bind_some]
      cases sc.boundThread <;> rfl
    unfold replyPopRefusal? at hOk
    unfold applyReplyDonationOnCore
    generalize hB : sc.boundThreadCode = k
    by_cases hk : k = 0
    · subst hk
      have hBT : sc.boundThread = none := by
        simp only [SchedContext.boundThread, hB, SeLe4n.ThreadId.ofLinkCode_zero]
      rw [hHolder, hBT] at hOk
      rw [hHolder, hBT]
      simp only [Option.map_none] at hOk ⊢
      rw [hC] at hOk
      dsimp only at hOk
      rw [hOuter] at hOk
      by_cases hK : popOuterRefusalCode st rid rp = 0
      · rw [ite_eq_left hK] at hOk
        dsimp only at hOk
        unfold popUnheldReplyHead
        rw [hC]
        dsimp only
        rw [← recipientAcceptableCode_eq] at hOk ⊢
        by_cases hA : recipientAcceptableCode st cv.val = true
        · rw [ite_eq_left hA] at hOk
          simp only [hA, ↓reduceIte]
          rw [returnUnheld_written cv.val hRp hNx hSc hSR hK hOk]
        · rw [ite_eq_right hA] at hOk
          simp only [hA, Bool.false_eq_true, ↓reduceIte]
          exact severUnheld_written hRp hNx hSc hSR hK hB
      · rw [ite_eq_right hK] at hOk; cases hOk
    · have hBT : sc.boundThread = some ⟨k⟩ := by
        simp only [SchedContext.boundThread, hB, SeLe4n.ThreadId.ofLinkCode, hk, ↓reduceIte]
      rw [hHolder, hBT] at hOk
      rw [hHolder, hBT]
      simp only [Option.map_some] at hOk ⊢
      obtain ⟨hv, hV⟩ := Option.isSome_iff_exists.mp
        ((SeLe4n.ThreadId.toValid?_isSome_iff (⟨k⟩ : SeLe4n.ThreadId)).mpr
          (by simp [SeLe4n.ThreadId.isReserved, hk]))
      have hvv := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hV
      rw [hV] at hOk ⊢
      dsimp only at hOk ⊢
      rw [hOuter] at hOk
      by_cases hK : popOuterRefusalCode st rid rp = 0
      · rw [ite_eq_left hK] at hOk
        dsimp only at hOk
        rw [← recipientAcceptableCode_eq] at hOk ⊢
        rw [hvv]
        by_cases hA : recipientAcceptableCode st cv.val = true
        · rw [ite_eq_left hA] at hOk
          simp only [hA, hk, ↓reduceIte]
          rw [returnDonated_written ⟨k⟩ cv.val hRp hNx hSc hSR hK hOk]
          rfl
        · rw [ite_eq_right hA] at hOk
          simp only [hA, hk, Bool.false_eq_true, ↓reduceIte]
          exact keepDonated_written ⟨k⟩ hRp hNx hSc hSR hK hOk
      · rw [ite_eq_right hK] at hOk; cases hOk

section ReplyRecvPopWrittenDefs

/-- **The reply-receive's pop, written**: `replyPopWritten` with the donation
from a holder settled on `home` and its holder left for the receive leg
(`popDonationSettledInPlace`). -/
@[noinline] def replyRecvPopWritten (st : SystemState) (rid : SeLe4n.ReplyId) (c : SeLe4n.ThreadId)
    (home : CoreId) : SystemState :=
  match st.getReply? rid with
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        if (match sc.scReply with
            | some h => h.word == rid.word
            | none => false) then
          let h := sc.boundThreadCode
          if h = 0 then
            if recipientAcceptableCode st c then
              SchedContextOps.settleReturnedContext (returnUnheldSchedContextInPlace st c s) home s
            else severUnheldSchedContextInPlace st s
          else
            if recipientAcceptableCode st c then
              popDonationSettledInPlace st c ⟨h⟩ s home
            else keepDonatedSchedContextInPlace st ⟨h⟩ s
        else st
      | none => st
    | _ => st
  | none => st

/-- **What the reply-receive's pop hands back, as a code**: the holder's id
where the pop returns a donated context from its holder to the answered caller
`c`, 0 otherwise.  Out of line, the state borrowed. -/
@[noinline] def replyRecvPopReturnedCode (st : @& SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) : UInt64 :=
  match st.getReply? rid with
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        if (match sc.scReply with
            | some h => h.word == rid.word
            | none => false) then
          let h := sc.boundThreadCode
          if h = 0 then 0
          else if recipientAcceptableCode st c then h else 0
        else 0
      | none => 0
    | _ => 0
  | none => 0

/-- What the reply-receive's pop hands back, as the specification states it:
the returned context and its holder where the pop returns a donation from a
holder. -/
noncomputable def replyRecvPopReturned? (st : SystemState) (rid : SeLe4n.ReplyId)
    (c : SeLe4n.ThreadId) : Option (SeLe4n.SchedContextId × SeLe4n.ThreadId) :=
  match st.getReply? rid with
  | some rp =>
    match rp.next with
    | some (.head s) =>
      match st.getSchedContext? s with
      | some sc =>
        if (match sc.scReply with
            | some h => h.word == rid.word
            | none => false) then
          let h := sc.boundThreadCode
          if h = 0 then none
          else if recipientAcceptableCode st c then some (s, ⟨h⟩) else none
        else none
      | none => none
    | _ => none
  | none => none

end ReplyRecvPopWrittenDefs

end ReplyPopWritten

end SeLe4n.Kernel
