/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCallDonatingInPlace
import SeLe4n.Kernel.IPC.Operations.HeldContextPopInPlace
import SeLe4n.Kernel.IPC.Operations.DonationPopInPlace
import SeLe4n.Kernel.IPC.CrossCore.EndpointReply

/-!
# The receive's pre-block clean-up, written

A receiver that blocks while it holds a loaned scheduling context first hands
the context back down its reply stack (seL4-MCS's `reply_remove` of the reply
it abandons, `cleanupPreReceiveDonationMigrated`).  The blocking take runs it
only after the receive's refusal reader answers none, so the clean-up succeeds
there, and a clean-up that succeeds is a written state: the held-head pop in
place (`popHeldReplyHeadW`), whichever of the two pops runs and whether or not
the context heads a stack, then the replenishment's migration.  Nothing here
assumes an invariant: each written form is proved equal to the specification
wherever the specification succeeds.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.RobinHood SeLe4n.Kernel.Concurrency

/-- A store writes its object at its key, whatever it finds there. -/
theorem storeObject_ok_objects {st s : SystemState} {id : SeLe4n.ObjId} {o : KernelObject}
    (h : storeObject id o st = .ok ((), s)) : s.objects = st.objects.insert id o := by
  unfold storeObject at h; cases h; rfl

/-- A store of an object that is no TCB keeps every TCB the store held after
it was there before it. -/
theorem storeObject_tcb_back {st s : SystemState} {id x : SeLe4n.ObjId} {o : KernelObject}
    {t : TCB} (hNt : ∀ t', o ≠ .tcb t') (h : storeObject id o st = .ok ((), s))
    (hx : s.objects[x]? = some (.tcb t)) : st.objects[x]? = some (.tcb t) := by
  rw [storeObject_ok_objects h, ObjectStore.getElem?_insert'] at hx
  split at hx
  · cases hx; exact absurd rfl (hNt t)
  · exact hx

/-- The stack pop writes replies alone, so every TCB after it was there
before it. -/
theorem storeDonationHeadPop_tcb_back {scId : SeLe4n.SchedContextId}
    {head? : Option (SeLe4n.ReplyId × Reply)} {st s : SystemState} {x : SeLe4n.ObjId} {t : TCB}
    (h : storeDonationHeadPop scId head? st = .ok s) (hx : s.objects[x]? = some (.tcb t)) :
    st.objects[x]? = some (.tcb t) := by
  rcases storeDonationHeadPop_cases h with ⟨_, rfl⟩ | ⟨rid, r, s1, _, hClear, hReHead⟩
  · exact hx
  · have h1 : s1.objects[x]? = some (.tcb t) := by
      cases hp : r.prev with
      | none => rw [hp, storeReplyReHead_none] at hReHead; cases hReHead; exact hx
      | some b =>
        rw [hp, storeReplyReHead_some] at hReHead
        split at hReHead
        · split at hReHead
          · cases hReHead
          · rename_i s' hS; cases hReHead
            exact storeObject_tcb_back (fun _ h => by cases h) hS hx
        · cases hReHead
    rw [storeDonationHeadClear_some] at hClear
    split at hClear
    · split at hClear
      · cases hClear
      · rename_i s' hS; cases hClear
        exact storeObject_tcb_back (fun _ h => by cases h) hS h1
    · cases hClear

/-- A store to a key holding an object of the kind it writes is that one
write. -/
theorem storeObject_ok_eq_of_kind {st s : SystemState} {id : SeLe4n.ObjId}
    {o o' : KernelObject} (h : storeObject id o' st = .ok ((), s))
    (ho : st.objects[id]? = some o) (hk : o'.objectType = o.objectType)
    (hv : o.objectType ≠ .vspaceRoot) :
    s = { st with objects := st.objects.insert id o' } := by
  rw [storeObject_eq_of_leaves (hk ▸ storeLeavesIndexAndTypes_of_getElem? ho hv)] at h
  cases h; rfl

/-- **The held pop of a context heading no stack, in place**: the context's
head left empty (it is) and the holder keeps the context, owing it to no one
further out (`heldPopOwnerCode` at the bottom of the stack).  The identity
where a read the specification refuses on finds nothing. -/
@[noinline] def keepDonatedSchedContextNoStack (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : SystemState :=
  match st.getSchedContext? scId with
  | none => st
  | some _ =>
    match st.getTcb? holder with
    | none => st
    | some ht =>
      let kept := heldPopOwnerCode ht.scBindingOwnerCode 0
      (st.updateSchedContext scId fun s => { s with scReplyCode := 0 }).updateTcb holder
        fun t => { t with scBindingScCode := scId.word, scBindingOwnerCode := kept }

/-- **A held pop of a context heading no stack that succeeds is the written
one** (`keepDonatedSchedContextNoStack`). -/
theorem keepDonatedSchedContextResolved_ok_noStack {st s : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {sc : SchedContext}
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = none)
    (h : keepDonatedSchedContextResolved st holder scId = .ok s) :
    s = keepDonatedSchedContextNoStack st holder scId := by
  unfold keepDonatedSchedContextResolved at h
  rw [replyStackOuterCaller?_of_no_stack _ _ _ hSc hH] at h
  dsimp only at h
  obtain ⟨sc', head?, ht, s1, s2, hG, hO, -, -, hD, hS1, hS2, hL, hS3⟩ :=
    keepDonatedSchedContext_ok_storeChainGuarded h
  have hScO : st.objects[scId.toObjId]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  rw [hScO] at hO; cases hO
  rw [donationHeadOf?_of_no_stack _ _ _ hH] at hD; cases hD
  rw [storeDonationHeadPop_none] at hS2; cases hS2
  have hHT : st.objects[holder.toObjId]? = some (.tcb ht) :=
    storeObject_tcb_back (fun _ h => by cases h) hS1 (lookupTcb_some_objects _ _ _ hL)
  have hHg : st.getTcb? holder = some ht := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hHT
  have hb := (SchedContextBinding.scId?_ofCodes_eq_some_iff _ _ _).mp
    (show SchedContextBinding.scId? (SchedContextBinding.ofCodes ht.scBindingScCode
      ht.scBindingOwnerCode) = some scId from hG)
  obtain ⟨hc, h0⟩ := (SeLe4n.SchedContextId.linkIs_iff _ _).mp hb
  have h0' : scId.word ≠ 0 := hc ▸ h0
  have hBind : ht.schedContextBinding =
      SchedContextBinding.ofCodes scId.word ht.scBindingOwnerCode := by
    unfold TCB.schedContextBinding; rw [hc]
  rw [hBind, show (none : Option SeLe4n.ThreadId) = SeLe4n.ThreadId.ofLinkCode 0 from rfl,
    heldPopOwner?_ofCodes _ _ _ h0'] at hS3
  obtain ⟨hC1, hC2⟩ := donationReturnBinding_ofLinkCode_codes scId
    (heldPopOwnerCode ht.scBindingOwnerCode 0)
  rw [hC1, hC2] at hS3
  have e1 := storeObject_ok_eq_of_kind hS1 hScO rfl (by simp [KernelObject.objectType])
  subst e1
  have hL1 : lookupTcb _ holder = some ht := hL
  have hT1 := lookupTcb_some_objects _ _ _ hL1
  have e3 := storeObject_ok_eq_of_kind hS3 hT1 rfl (by simp [KernelObject.objectType])
  subst e3
  unfold keepDonatedSchedContextNoStack
  rw [hSc, hHg]
  dsimp only
  rw [SystemState.updateSchedContext_eq_of_some hSc]
  show _ = SystemState.updateTcb
    { st with objects := st.objects.insert scId.toObjId (.schedContext (donationSeverSchedContext sc ((none : Option (SeLe4n.ReplyId × Reply)).bind fun p => p.snd.prev))) }
    holder _
  rw [SystemState.updateTcb_eq_of_some ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hT1)]

/-- **The frame below a stack head the resolver walks**: where the outer
caller resolves, the head's frame below (if any) is another reply linked up to
the head with a caller, each slot holding the object it names. -/
theorem replyStackOuterCaller?_ok_below {st : SystemState} {scId : SeLe4n.SchedContextId}
    {sc : SchedContext} {hr : SeLe4n.ReplyId} {r : Reply} {n : Option SeLe4n.ThreadId}
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = some hr)
    (hR : st.getReply? hr = some r) (hNext : r.next = some (.head scId))
    (hRes : replyStackOuterCaller? st scId = .ok n) :
    ∀ b, r.prev = some b → b ≠ hr ∧ (∃ bR, st.getReply? b = some bR ∧
      bR.next = some (.frame hr) ∧ bR.callerCode ≠ 0) ∧
      storeLeavesIndexAndTypes st b.toObjId .reply = true ∧
      st.objects.findsKey b.toObjId = true := by
  intro b hb
  have hD : donationHeadOf? st scId sc = .ok (some (hr, r)) := by
    unfold donationHeadOf?
    rw [hH]
    simp only [hR, hNext, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold replyStackOuterCaller? at hRes
  rw [hSc] at hRes
  simp only [hD, hb] at hRes
  cases hB : st.getReply? b with
  | none => rw [hB] at hRes; cases hRes
  | some bR =>
    rw [hB] at hRes
    simp only [] at hRes
    have hBN : bR.next = some (.frame hr) := by
      by_cases e : (bR.next != some (.frame hr)) = true
      · rw [if_pos e] at hRes; cases hRes
      · simpa using e
    rw [hBN] at hRes
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hRes
    have hC : bR.callerCode ≠ 0 := by
      intro h0
      simp only [Reply.caller, h0] at hRes
      cases hRes
    have hBO : st.objects[b.toObjId]? = some (.reply bR) :=
      (SystemState.getReply?_eq_some_iff _ _ _).mp hB
    refine ⟨?_, ⟨bR, rfl, hBN, hC⟩, storeLeavesIndexAndTypes_of_getElem? hBO
      (by simp [KernelObject.objectType]), ObjectStore.findsKey_of_getElem? hBO⟩
    intro e
    subst e
    rw [hR] at hB
    cases hB
    rw [hNext] at hBN
    cases hBN

/-- **A held pop of a context heading a stack that succeeds is the written
one** (`keepDonatedSchedContextInPlace`): every check the in-place equality
asks follows from the specification succeeding. -/
theorem keepDonatedSchedContextResolved_ok_stack {st s : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {sc : SchedContext}
    {hr : SeLe4n.ReplyId}
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = some hr)
    (h : keepDonatedSchedContextResolved st holder scId = .ok s) :
    s = keepDonatedSchedContextInPlace st holder scId := by
  have h0 := h
  obtain ⟨n, hRes, hK⟩ := keepDonatedSchedContextResolved_ok_decompose h
  obtain ⟨sc', head?, ht, s1, s2, hG, hO, hBT, hOut, hD, hS1, hS2, hL, -⟩ :=
    keepDonatedSchedContext_ok_storeChainGuarded hK
  have hScO : st.objects[scId.toObjId]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  rw [hScO] at hO; cases hO
  unfold donationHeadOf? at hD
  rw [hH] at hD
  dsimp only at hD
  cases hRg : st.getReply? hr with
  | none => rw [hRg] at hD; cases hD
  | some r =>
  rw [hRg] at hD
  dsimp only at hD
  have hNext : r.next = some (.head scId) := by
    by_cases e : (r.next != some (.head scId)) = true
    · simp only [e, ↓reduceIte] at hD; cases hD
    · simpa using e
  have hBelow := replyStackOuterCaller?_ok_below hSc hH hRg hNext hRes
  obtain ⟨_, hRes'⟩ := replyStackOuterCaller?_of_head st scId sc hr r hSc hH hRg hNext
    (fun b hb => (hBelow b hb).2.1)
  rw [hRes'] at hRes
  cases hRes
  have hHT : st.objects[holder.toObjId]? = some (.tcb ht) :=
    storeObject_tcb_back (fun _ h => by cases h) hS1
      (storeDonationHeadPop_tcb_back hS2 (lookupTcb_some_objects _ _ _ hL))
  have hRO : st.objects[hr.toObjId]? = some (.reply r) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hRg
  have hb := (SchedContextBinding.scId?_ofCodes_eq_some_iff _ _ _).mp
    (show SchedContextBinding.scId? (SchedContextBinding.ofCodes ht.scBindingScCode
      ht.scBindingOwnerCode) = some scId from hG)
  rw [keepDonatedSchedContextResolved_eq_inPlace st holder scId sc hr r ht hSc hBT hH hRg hNext
    hBelow hOut (Bool.eq_false_iff.mpr (lookupTcb_some_not_reserved _ _ _ hL))
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hHT) hb
    (storeLeavesIndexAndTypes_of_getElem? hScO (by simp [KernelObject.objectType]))
    (ObjectStore.findsKey_of_getElem? hScO)
    (storeLeavesIndexAndTypes_of_getElem? hRO (by simp [KernelObject.objectType]))
    (ObjectStore.findsKey_of_getElem? hRO)
    (storeLeavesIndexAndTypes_of_getElem? hHT (by simp [KernelObject.objectType]))] at h0
  exact (Except.ok.inj h0).symm

/-- **The donation pop of a context heading no stack, in place**: the context
rebound to `owner` with no head, `owner` bound to it (owing it to no one) and
the holder unbound, every key the reschedule hook compares read before the
first write.  The identity where a read the specification refuses on finds
nothing. -/
@[noinline] def returnDonatedSchedContextNoStack (st : SystemState)
    (holder owner : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId) : SystemState :=
  match st.getSchedContext? scId with
  | none => st
  | some _ =>
    match st.getTcb? owner with
    | none => st
    | some ot =>
      match st.getTcb? holder with
      | none => st
      | some ht =>
        let op := ot.boostedPriority
        let od := ot.deadline
        let odom := ot.domain
        let oe := hasSufficientBudget st ot
        let hp := ht.boostedPriority
        let hd := ht.deadline
        let hdom := ht.domain
        let he := hasSufficientBudget st ht
        let s1 := st.updateSchedContext scId fun s =>
          { s with boundThreadCode := SeLe4n.ThreadId.linkCode (some owner), scReplyCode := 0 }
        let s4 := s1.updateTcb owner fun t =>
          { t with scBindingScCode := scId.word, scBindingOwnerCode := 0 }
        let s5 := s4.updateTcb holder fun t =>
          { t with scBindingScCode := 0, scBindingOwnerCode := 0 }
        markKeyChangeParts (markCandidacyGainFor (markKeyChangeParts
          (markCandidacyGainFor s5 owner oe) owner op od odom) holder he) holder hp hd hdom

/-- **A donation pop of a context heading no stack that succeeds is the
written one** (`returnDonatedSchedContextNoStack`), for an owner that is not
the holder. -/
theorem returnDonatedSchedContextResolved_ok_noStack {st s : SystemState}
    {holder owner : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {sc : SchedContext}
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = none)
    (hNeOH : owner ≠ holder)
    (h : returnDonatedSchedContextResolved st holder scId owner = .ok s) :
    s = returnDonatedSchedContextNoStack st holder owner scId := by
  have h0 := h
  unfold returnDonatedSchedContextResolved at h
  rw [replyStackOuterCaller?_of_no_stack _ _ _ hSc hH] at h
  dsimp only at h
  obtain ⟨sc', head?, ot, ht, s1, s2, s3, s4, hO, hOut, hRecip, hD, hS1, hS2, hLo, hS3, hLh,
    hS4, -⟩ := returnDonatedSchedContext_ok_storeChain _ _ _ _ _ _ h
  have hScO : st.objects[scId.toObjId]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  rw [hScO] at hO; cases hO
  rw [donationHeadOf?_of_no_stack _ _ _ hH] at hD; cases hD
  rw [storeDonationHeadPop_none] at hS2; cases hS2
  have hOT : st.objects[owner.toObjId]? = some (.tcb ot) :=
    storeObject_tcb_back (fun _ h => by cases h) hS1 (lookupTcb_some_objects _ _ _ hLo)
  have hOH : owner.toObjId ≠ holder.toObjId :=
    fun e => hNeOH (SeLe4n.ThreadId.toObjId_injective _ _ e)
  have hH3 := lookupTcb_some_objects _ _ _ hLh
  rw [storeObject_ok_objects hS3, ObjectStore.getElem?_insert',
    if_neg (fun e => hOH (eq_of_beq e))] at hH3
  have hHT : st.objects[holder.toObjId]? = some (.tcb ht) :=
    storeObject_tcb_back (fun _ h => by cases h) hS1 hH3
  obtain ⟨sc'', hSc'', hBT⟩ := returnDonatedSchedContext_ok_implies_sc_bound _ _ _ _ _ _ h
  rw [hSc] at hSc''; cases hSc''
  have hOg : st.getTcb? owner = some ot := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hOT
  have hHg : st.getTcb? holder = some ht := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hHT
  have hORes : owner.isReserved = false :=
    Bool.eq_false_iff.mpr (lookupTcb_some_not_reserved _ _ _ hLo)
  have hHRes : holder.isReserved = false :=
    Bool.eq_false_iff.mpr (lookupTcb_some_not_reserved _ _ _ hLh)
  have hScOw : scId.toObjId ≠ owner.toObjId := fun e => by rw [e, hOT] at hScO; cases hScO
  have hScH : scId.toObjId ≠ holder.toObjId := fun e => by rw [e, hHT] at hScO; cases hScO
  have hBNe : (sc.boundThread != some holder) = false := by
    rw [hBT]; exact bne_self_eq_false _
  have key : returnDonatedSchedContextResolved st holder scId owner =
      .ok (returnDonatedSchedContextNoStack st holder owner scId) := by
    unfold returnDonatedSchedContextResolved
    rw [replyStackOuterCaller?_of_no_stack _ _ _ hSc hH]
    simp only []
    unfold returnDonatedSchedContext returnDonatedSchedContextNoStack
    rw [hSc]
    simp only [hBNe, hOut, hRecip, donationHeadOf?_of_no_stack _ _ _ hH, hOg, hHg,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_none]
    unfold donationReturnSchedContext
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using
        storeLeavesIndexAndTypes_of_getElem? hScO (by simp [KernelObject.objectType])),
      SystemState.updateSchedContext_eq_of_some hSc]
    simp only [storeDonationHeadPop_none, SeLe4n.ReplyId.linkCode_none]
    generalize hS1 : ({ st with objects := st.objects.insert scId.toObjId (.schedContext
      { sc with boundThreadCode := SeLe4n.ThreadId.linkCode (some owner), scReplyCode := 0 }) } :
        SystemState) = S1
    have hO1 : ∀ x, scId.toObjId ≠ x → S1.objects[x]? = st.objects[x]? := fun x hx => by
      rw [← hS1, ObjectStore.getElem?_insert', if_neg (fun e => hx (eq_of_beq e))]
    have hO1o : S1.objects[owner.toObjId]? = some (.tcb ot) := (hO1 _ hScOw).trans hOT
    have hO1g : S1.getTcb? owner = some ot := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hO1o
    have hLk1 : lookupTcb S1 owner = some ot := by unfold lookupTcb; rw [hORes]; exact hO1g
    rw [hLk1]
    simp only []
    obtain ⟨hC1, hC2⟩ := donationReturnBinding_ofLinkCode_codes scId 0
    rw [show (none : Option SeLe4n.ThreadId) = SeLe4n.ThreadId.ofLinkCode 0 from rfl, hC1, hC2,
      storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using
        storeLeavesIndexAndTypes_of_getElem? hO1o (by simp [KernelObject.objectType])),
      SystemState.updateTcb_eq_of_some hO1g]
    simp only []
    generalize hT3 : ({ S1 with objects := S1.objects.insert owner.toObjId (.tcb
      { ot with scBindingScCode := scId.word, scBindingOwnerCode := 0 }) } : SystemState) = T3
    have hX : T3.objects[holder.toObjId]? = some (.tcb ht) := by
      rw [← hT3, ObjectStore.getElem?_insert', if_neg (fun e => hOH (eq_of_beq e))]
      exact (hO1 _ hScH).trans hHT
    have hXT : T3.getTcb? holder = some ht := (SystemState.getTcb?_eq_some_iff _ _ _).mpr hX
    have hLk3 : lookupTcb T3 holder = some ht := by unfold lookupTcb; rw [hHRes]; exact hXT
    rw [hLk3]
    simp only []
    rw [storeObject_eq_of_leaves (by simpa only [KernelObject.objectType] using
        storeLeavesIndexAndTypes_of_getElem? hX (by simp [KernelObject.objectType])),
      SystemState.updateTcb_eq_of_some hXT]
    simp only []
    rw [markKeyChangeFrom_of_getTcb st _ owner ot hOg,
      markKeyChangeFrom_of_getTcb st _ holder ht hHg]
  rw [key] at h0
  exact (Except.ok.inj h0).symm

/-- **A donation pop of a context heading a stack that succeeds is the written
one** (`returnDonatedSchedContextInPlace`), for an owner that is not the
holder: every check the in-place equality asks follows from the specification
succeeding. -/
theorem returnDonatedSchedContextResolved_ok_stack {st s : SystemState}
    {holder owner : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {sc : SchedContext}
    {hr : SeLe4n.ReplyId}
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = some hr)
    (hNeOH : owner ≠ holder)
    (h : returnDonatedSchedContextResolved st holder scId owner = .ok s) :
    s = returnDonatedSchedContextInPlace st holder owner scId := by
  have h0 := h
  obtain ⟨n, hRes, hK⟩ := returnDonatedSchedContextResolved_ok_decompose h
  obtain ⟨sc', head?, ot, ht, s1, s2, s3, s4, hO, hOut, hRecip, hD, hS1, hS2, hLo, hS3, hLh,
    hS4, -⟩ := returnDonatedSchedContext_ok_storeChain _ _ _ _ _ _ hK
  have hScO : st.objects[scId.toObjId]? = some (.schedContext sc) :=
    (SystemState.getSchedContext?_eq_some_iff _ _ _).mp hSc
  rw [hScO] at hO; cases hO
  unfold donationHeadOf? at hD
  rw [hH] at hD
  dsimp only at hD
  cases hRg : st.getReply? hr with
  | none => rw [hRg] at hD; cases hD
  | some r =>
  rw [hRg] at hD
  dsimp only at hD
  have hNext : r.next = some (.head scId) := by
    by_cases e : (r.next != some (.head scId)) = true
    · simp only [e, ↓reduceIte] at hD; cases hD
    · simpa using e
  have hBelow := replyStackOuterCaller?_ok_below hSc hH hRg hNext hRes
  obtain ⟨_, hRes'⟩ := replyStackOuterCaller?_of_head st scId sc hr r hSc hH hRg hNext
    (fun b hb => (hBelow b hb).2.1)
  rw [hRes'] at hRes
  cases hRes
  have hOT : st.objects[owner.toObjId]? = some (.tcb ot) :=
    storeObject_tcb_back (fun _ h => by cases h) hS1
      (storeDonationHeadPop_tcb_back hS2 (lookupTcb_some_objects _ _ _ hLo))
  have hOH : owner.toObjId ≠ holder.toObjId :=
    fun e => hNeOH (SeLe4n.ThreadId.toObjId_injective _ _ e)
  have hH3 := lookupTcb_some_objects _ _ _ hLh
  rw [storeObject_ok_objects hS3, ObjectStore.getElem?_insert',
    if_neg (fun e => hOH (eq_of_beq e))] at hH3
  have hHT : st.objects[holder.toObjId]? = some (.tcb ht) :=
    storeObject_tcb_back (fun _ h => by cases h) hS1 (storeDonationHeadPop_tcb_back hS2 hH3)
  obtain ⟨sc'', hSc'', hBT⟩ := returnDonatedSchedContext_ok_implies_sc_bound _ _ _ _ _ _ hK
  rw [hSc] at hSc''; cases hSc''
  have hRO : st.objects[hr.toObjId]? = some (.reply r) :=
    (SystemState.getReply?_eq_some_iff _ _ _).mp hRg
  rw [returnDonatedSchedContextResolved_eq_inPlace st holder owner scId sc hr r ot ht hSc hBT hH
    hRg hNext hBelow hOut hRecip
    (Bool.eq_false_iff.mpr (lookupTcb_some_not_reserved _ _ _ hLo))
    (Bool.eq_false_iff.mpr (lookupTcb_some_not_reserved _ _ _ hLh))
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hOT)
    ((SystemState.getTcb?_eq_some_iff _ _ _).mpr hHT)
    (storeLeavesIndexAndTypes_of_getElem? hScO (by simp [KernelObject.objectType]))
    (ObjectStore.findsKey_of_getElem? hScO)
    (storeLeavesIndexAndTypes_of_getElem? hRO (by simp [KernelObject.objectType]))
    (ObjectStore.findsKey_of_getElem? hRO)
    (storeLeavesIndexAndTypes_of_getElem? hOT (by simp [KernelObject.objectType]))
    (ObjectStore.findsKey_of_getElem? hOT)
    (storeLeavesIndexAndTypes_of_getElem? hHT (by simp [KernelObject.objectType]))] at h0
  exact (Except.ok.inj h0).symm

/-- **The held-head pop, written**: the donation pop where the recipient holds
no context, the held pop where it holds one, each in place whether or not the
context heads a stack.  The identity where the context does not resolve.  A
held-head pop that succeeds for a holder the context is loaned to is this
(`popHeldReplyHead_ok_written`). -/
@[inline] def popHeldReplyHeadW (st : SystemState) (holder : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) (recipient : SeLe4n.ThreadId) : SystemState :=
  match st.getSchedContext? scId with
  | none => st
  | some sc =>
    if donationRecipientAcceptable st recipient then
      match sc.scReply with
      | some _ => returnDonatedSchedContextInPlace st holder recipient scId
      | none => returnDonatedSchedContextNoStack st holder recipient scId
    else
      match sc.scReply with
      | some _ => keepDonatedSchedContextInPlace st holder scId
      | none => keepDonatedSchedContextNoStack st holder scId

/-- **A held-head pop that succeeds is the written one**, for a holder the
context is loaned to: the holder's binding names a loan, so it is no
acceptable recipient, and the donation pop's owner is not the holder. -/
theorem popHeldReplyHead_ok_written {st s : SystemState} {holder owner : SeLe4n.ThreadId}
    {scId : SeLe4n.SchedContextId} {t : TCB}
    (hLk : lookupTcb st holder = some t) (hB : t.schedContextBinding = .donated scId owner)
    (h : popHeldReplyHead st holder scId owner = .ok s) :
    s = popHeldReplyHeadW st holder scId owner := by
  rcases popHeldReplyHead_ok_cases h with ⟨hA, hR⟩ | ⟨hA, hK⟩
  · obtain ⟨n, -, hK⟩ := returnDonatedSchedContextResolved_ok_decompose hR
    obtain ⟨sc, -, -, -, -, -, -, -, hO, -⟩ := returnDonatedSchedContext_ok_storeChain _ _ _ _ _ _ hK
    have hScg : st.getSchedContext? scId = some sc :=
      (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hO
    have hNe : owner ≠ holder := by
      intro e
      subst e
      unfold donationRecipientAcceptable at hA
      rw [hLk] at hA
      dsimp only at hA
      rw [hB] at hA
      cases hA
    unfold popHeldReplyHeadW
    rw [hScg]
    simp only [hA, ↓reduceIte]
    cases hH : sc.scReply with
    | none => exact returnDonatedSchedContextResolved_ok_noStack hScg hH hNe hR
    | some hr => exact returnDonatedSchedContextResolved_ok_stack hScg hH hNe hR
  · obtain ⟨n, -, hK'⟩ := keepDonatedSchedContextResolved_ok_decompose hK
    obtain ⟨sc, -, -, -, -, -, hO, -⟩ := keepDonatedSchedContext_ok_storeChainGuarded hK'
    have hScg : st.getSchedContext? scId = some sc :=
      (SystemState.getSchedContext?_eq_some_iff _ _ _).mpr hO
    unfold popHeldReplyHeadW
    rw [hScg]
    simp only [hA, Bool.false_eq_true, ↓reduceIte]
    cases hH : sc.scReply with
    | none => exact keepDonatedSchedContextResolved_ok_noStack hScg hH hK
    | some hr => exact keepDonatedSchedContextResolved_ok_stack hScg hH hK

/-- **The receive's pre-block clean-up, written**: where the receiver holds a
loan, the held-head pop in place (`popHeldReplyHeadW`), then the context's
replenishment migrated off the core the receiver ran on, both read before the
pop wrote; the identity elsewhere.  It is total: a clean-up that succeeds is
this (`cleanupPreReceiveDonationMigrated_ok_written`). -/
@[inline] def cleanupPreReceiveDonationMigratedW (st : SystemState)
    (receiver : SeLe4n.ThreadId) : SystemState :=
  match lookupTcb st receiver with
  | none => st
  | some t =>
    match t.schedContextBinding with
    | .donated scId owner =>
        let fromCore := determineTargetCore st receiver
        let stClean := popHeldReplyHeadW st receiver scId owner
        migrateSchedContextReplenishment stClean scId fromCore
          (replenishHomeOfSchedContext stClean scId fromCore)
    | _ => st

/-- **A pre-block clean-up that succeeds is the written one.** -/
theorem cleanupPreReceiveDonationMigrated_ok_written {st s : SystemState}
    {receiver : SeLe4n.ThreadId}
    (h : cleanupPreReceiveDonationMigrated st receiver = .ok s) :
    s = cleanupPreReceiveDonationMigratedW st receiver := by
  obtain ⟨stClean, hC, rfl⟩ := cleanupPreReceiveDonationMigrated_ok_decompose h
  unfold cleanupPreReceiveDonationChecked at hC
  unfold preReceiveReturnMigration preReceiveDonation? cleanupPreReceiveDonationMigratedW
  cases hLk : lookupTcb st receiver with
  | none => rw [hLk] at hC; cases hC; rfl
  | some t =>
    rw [hLk] at hC
    dsimp only at hC ⊢
    cases hB : t.schedContextBinding with
    | donated scId owner =>
      rw [hB] at hC
      dsimp only at hC ⊢
      rw [popHeldReplyHead_ok_written hLk hB hC]
    | unbound => rw [hB] at hC; cases hC; rfl
    | bound scId => rw [hB] at hC; cases hC; rfl

end SeLe4n.Kernel
