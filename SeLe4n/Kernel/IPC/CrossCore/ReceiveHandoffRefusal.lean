/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveRefusal
import SeLe4n.Kernel.Scheduler.ReplyWaitersOps
import SeLe4n.Kernel.IPC.CrossCore.TransferCommute

/-!
# The rendezvous hand-off's refusal, read before the receive writes

WS-SX SX53.3 (checks-first): the receive leg's hand-off donation runs on the
state the receive left.  What it reads there -- each thread's IPC state,
scheduling-context binding and reply link, each scheduling context, each reply
object, and which kind of object stands at each id (`handoffReadsKept`) -- the
receive writes only at the dequeued caller, its reply object and the receiver,
so the hand-off's refusal is read off the receive's entry state.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The part of an object the hand-off reads: a thread's IPC state, binding and
reply link, a scheduling context or reply whole, anything else by kind. -/
noncomputable def handoffView : KernelObject →
    ((ThreadIpcState × SchedContextBinding × Option SeLe4n.ReplyId) ⊕ SchedContext ⊕ Reply) ⊕
      KernelObjectType
  | .tcb t => .inl (.inl (t.ipcState, t.schedContextBinding, t.replyObject))
  | .schedContext sc => .inl (.inr (.inl sc))
  | .reply r => .inl (.inr (.inr r))
  | o => .inr o.objectType

/-- Two states agree on every object the hand-off reads. -/
abbrev handoffReadsKept (s' s : SystemState) : Prop :=
  ∀ x : SeLe4n.ObjId, (s'.objects[x]?).map handoffView = (s.objects[x]?).map handoffView

theorem handoffReadsKept.refl (s : SystemState) : handoffReadsKept s s := fun _ => rfl

theorem handoffReadsKept.trans {a b c : SystemState} (h₂ : handoffReadsKept c b)
    (h₁ : handoffReadsKept b a) : handoffReadsKept c a := fun x => (h₂ x).trans (h₁ x)

theorem handoffReadsKept_of_objects_eq {s' s : SystemState} (h : s'.objects = s.objects) :
    handoffReadsKept s' s := fun x => by rw [h]

theorem handoffReadsKept_storedState {st : SystemState} {k : SeLe4n.ObjId} {o o0 : KernelObject}
    (h0 : st.objects[k]? = some o0) (hV : handoffView o = handoffView o0) :
    handoffReadsKept (storedState k o st) st := by
  intro x
  rw [storedState_getElem?]
  by_cases hE : k = x
  · subst hE; simp only [beq_self_eq_true, ↓reduceIte, h0, Option.map_some, hV]
  · simp only [beq_iff_eq, hE, ↓reduceIte]

theorem handoffReadsKept.kinds {s' s : SystemState} (h : handoffReadsKept s' s) : kindsAgree s' s := by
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
      cases o' <;> cases o <;> first | rfl | (simp only [handoffView] at hx; cases hx)

/-- A thread write by `mapTcbInPlace` that keeps what the hand-off reads of a
thread keeps what it reads. -/
theorem mapTcbInPlace_handoffReadsKept (st : SystemState) (t : SeLe4n.ThreadId) {g : TCB → TCB}
    (hg : ∀ x, handoffView (.tcb (g x)) = handoffView (.tcb x)) :
    handoffReadsKept (st.mapTcbInPlace t g) st := by
  intro x
  rw [SystemState.objects_mapTcbInPlace]
  split
  · cases st.objects[x]? with
    | none => rfl
    | some o => cases o <;> simp only [Option.map_some, KernelObject.mapTcb, hg]
  · rfl

theorem updateTcbAtCode_handoffReadsKept (st : SystemState) (k : UInt64) {g : TCB → TCB}
    (hg : ∀ x, handoffView (.tcb (g x)) = handoffView (.tcb x)) :
    handoffReadsKept (st.updateTcbAtCode k g) st := by
  unfold SystemState.updateTcbAtCode
  split
  · exact .refl _
  · exact mapTcbInPlace_handoffReadsKept _ _ hg

/-- **Linking a reply waiter keeps what the hand-off reads**: it writes only
reply-waiter links. -/
theorem linkReplyWaiter_handoffReadsKept (st : SystemState) (w s : SeLe4n.ThreadId) :
    handoffReadsKept (st.linkReplyWaiter w s) st := by
  unfold SystemState.linkReplyWaiter
  dsimp only
  have h1 := mapTcbInPlace_handoffReadsKept st w
    (g := fun x => { x with replyWaiterPrevCode := 0, replyWaiterNextCode := st.replyHeadCode s })
    (fun _ => rfl)
  have h2 := updateTcbAtCode_handoffReadsKept (st.mapTcbInPlace w fun x =>
      { x with replyWaiterPrevCode := 0, replyWaiterNextCode := st.replyHeadCode s })
    (st.replyHeadCode s) (g := fun x => { x with replyWaiterPrevCode := LinkedQueue.code w })
    (fun _ => rfl)
  exact (mapTcbInPlace_handoffReadsKept _ s (g := fun x => { x with
    replyWaitersHeadCode := LinkedQueue.code w, replyWaitersCount := x.replyWaitersCount + 1 })
    (fun _ => rfl)).trans (h2.trans h1)

namespace handoffReadsKept
variable {Z s : SystemState}

theorem mapValueAt (h : handoffReadsKept s Z) (k : SeLe4n.ObjId) (F : KernelObject → KernelObject)
    (hF : ∀ o, s.objects[k]? = some o → handoffView (F o) = handoffView o) :
    handoffReadsKept { s with objects := s.objects.mapValueAt k F } Z := by
  refine handoffReadsKept.trans ?_ h
  intro x
  show ((s.objects.mapValueAt k F)[x]?).map _ = _
  rw [ObjectStore.getElem?_mapValueAt]
  split
  · next hk =>
    have hk' : k = x := beq_iff_eq.mp hk
    subst hk'
    cases hg : s.objects[k]? with
    | none => rfl
    | some o => simp only [Option.map_some]; rw [hF o hg]
  · rfl

theorem setSlotLinkWords (h : handoffReadsKept s Z) (o : SeLe4n.ObjId) (sl : SeLe4n.Slot)
    (f : LinkField) (x w : UInt64) : handoffReadsKept (s.setSlotLinkWords o sl f x w) Z := by
  rw [setSlotLinkWords_eq_modifyObject _ _ _ _ _ _, SystemState.modifyObject_eq_mapValueAt _ _ _]
  exact h.mapValueAt o _ (fun o' _ => by cases o' <;> rfl)

theorem linkAddChild (h : handoffReadsKept s Z) (p q : SlotRef) :
    handoffReadsKept (s.linkAddChild p q) Z := by
  unfold SystemState.linkAddChild
  dsimp only
  split <;> (repeat apply handoffReadsKept.setSlotLinkWords) <;> exact h

theorem cdtAddChild (h : handoffReadsKept s Z) (p q : SlotRef) (op : DerivationOp) :
    handoffReadsKept (s.cdtAddChild p q op) Z :=
  handoffReadsKept.linkAddChild (s := s.modifyCdt _) h p q

theorem storeObject_cnode {s' : SystemState} (h : handoffReadsKept s Z) (k : SeLe4n.ObjId)
    (cn0 cn : CNode) (hk : s.objects[k]? = some (.cnode cn0))
    (hS : storeObject k (.cnode cn) s = .ok ((), s')) : handoffReadsKept s' Z := by
  rw [storeObject_eq_storedState] at hS
  cases hS
  exact (handoffReadsKept_storedState (o := .cnode cn) hk rfl).trans h

theorem storeCNodeWith (h : handoffReadsKept s Z) (k : SeLe4n.ObjId) (f : CNode → CNode) :
    handoffReadsKept (s.storeCNodeWith k f) Z := by
  rcases SystemState.storeCNodeWith_cases s k f with ⟨cn, hk, hS⟩ | e
  · exact h.storeObject_cnode k cn (f cn) hk hS
  · rw [e]; exact h

theorem untypedSourceSetFull (h : handoffReadsKept s Z) (src : CSpaceAddr) (cap : Capability) :
    handoffReadsKept (SeLe4n.Kernel.untypedSourceSetFull s src cap) Z :=
  untypedSourceSetFull_of (P := fun x => handoffReadsKept x Z) h (fun _ => h.storeCNodeWith _ _)

theorem ipcTransferSingleCap {s' : SystemState} (h : handoffReadsKept s Z)
    (cap : Capability) (src : SlotRef) (dst : CSpaceAddr)
    (hT : SeLe4n.Kernel.ipcTransferSingleCap cap src dst s = .ok ((), s')) :
    handoffReadsKept s' Z := by
  obtain ⟨_, s2, -, -, -, hIns, rfl⟩ := ipcTransferSingleCap_ok_cases hT
  obtain ⟨cn, hC, -, -, hS⟩ := cspaceInsertSlot_ok_decompose _ _ _ _ hIns
  exact ((h.storeObject_cnode _ cn _ ((SystemState.getCNode?_eq_some_iff _ _ _).mp hC)
    hS).cdtAddChild _ _ _).untypedSourceSetFull _ _

end handoffReadsKept

/-- **The capability transfer keeps what the hand-off reads**: it writes
CNodes, the derivation tree and the physical-write ledger. -/
theorem receiveTransferCaps_handoffReadsKept
    (req : Option (Capability × Array SeLe4n.CPtr))
    (endpointId : Option SeLe4n.ObjId) (target? : Option (TCB × Option CSpaceAddr))
    {Z Z' : SystemState} {r : CapTransferSummary}
    (h : receiveTransferCaps req endpointId target? Z = .ok (r, Z')) : handoffReadsKept Z' Z := by
  have hK : handoffReadsKept Z Z := .refl _
  unfold receiveTransferCaps at h
  rcases req with _ | ⟨root, addrs⟩
  · cases h; exact hK
  · simp only [] at h
    split at h
    · cases h; exact hK
    · rcases target? with _ | ⟨rtcb, slot?⟩
      · cases h; exact hK
      · exact ipcUnwrapCapsLoop_rel (fun a b => handoffReadsKept b Z → handoffReadsKept a Z)
          (fun _ h => h) (fun _ _ _ h1 h2 h => h1 (h2 h)) _ _ rtcb
          (fun s i b h => (handoffReadsKept_of_objects_eq (recordUnwrappedBadge_objects s rtcb i b)).trans h)
          _ _ _ _ _ _ _
          (fun _ _ _ _ _ _ hT h => h.ipcTransferSingleCap _ _ _ hT) h hK

/-- A thread write that keeps what the hand-off reads of a thread keeps what it
reads. -/
theorem modifyTcb_handoffReadsKept {s s' : SystemState} {tid : SeLe4n.ThreadId} {f : TCB → TCB}
    (hF : ∀ t, handoffView (.tcb (f t)) = handoffView (.tcb t)) (h : modifyTcb s tid f = .ok s') :
    handoffReadsKept s' s := by
  cases hT : lookupTcb s tid with
  | none => unfold modifyTcb at h; rw [hT] at h; cases h
  | some t =>
    rw [modifyTcb_eq_stored _ hT] at h
    cases h
    exact handoffReadsKept_storedState (o0 := .tcb t) (lookupTcb_some_objects _ _ _ hT) (hF t)

/-- **The endpoint-queue pop keeps what the hand-off reads**: an endpoint store
and two queue-link writes. -/
theorem endpointQueuePopHead_handoffReadsKept {eid : SeLe4n.ObjId} {isRecv : Bool}
    {st st' : SystemState} {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hStep : endpointQueuePopHead eid isRecv st = .ok (tid, tcb, st')) :
    handoffReadsKept st' st := by
  have hQ : ∀ {s s' : SystemState} {t p pp n},
      storeTcbQueueLinks s t p pp n = .ok s' → handoffReadsKept s' s :=
    by intro s s' t p pp n h; unfold storeTcbQueueLinks at h
       exact modifyTcb_handoffReadsKept (f := fun tcb => tcbWithQueueLinks tcb p pp n) (fun _ => rfl) h
  unfold endpointQueuePopHead SystemState.getObject? at hStep
  cases hObj : st.objects[eid]? with
  | none => simp [hObj] at hStep
  | some obj => cases obj with
    | tcb _ | cnode _ | notification _ | vspaceRoot _ | untyped _ | schedContext _ | reply _ | frame _ | pageTable _ | asidPool _ => simp [hObj] at hStep
    | endpoint ep =>
      simp only [hObj] at hStep
      cases hHead : (if isRecv then ep.receiveQ else ep.sendQ).head with
      | none => simp [hHead] at hStep
      | some headTid =>
        simp only [hHead] at hStep
        cases hLookup : lookupTcb st headTid with
        | none => simp [hLookup] at hStep
        | some htcb =>
          simp only [hLookup, storeObject_eq_storedState] at hStep
          have hV1 : ∀ e : Endpoint, handoffReadsKept (storedState eid (.endpoint e) st) st :=
            fun _ => handoffReadsKept_storedState hObj rfl
          cases hNext : htcb.queueNext with
          | none =>
            simp only [hNext] at hStep
            split at hStep
            · cases hStep
            · next st3 hFinal =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
              obtain ⟨_, _, rfl⟩ := hStep
              exact (hQ hFinal).trans (hV1 _)
          | some nextTid =>
            simp only [hNext] at hStep
            split at hStep
            · cases hStep
            · next st2 hMid =>
              split at hStep
              · cases hStep
              · next st3 hFinal =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hStep
                obtain ⟨_, _, rfl⟩ := hStep
                split at hMid
                · cases hMid
                · exact ((hQ hFinal).trans (hQ hMid)).trans (hV1 _)

/-- **The hand-off donation's refusal after a granting caller's link**, read
off the receive's entry state: the receiver's binding, the caller's context,
and the reply object below the context's head.  The link the receive just made
is the frame the donation pushes, free and on no stack, so the push itself
never refuses. -/
def linkedDonationRefusal? (st : SystemState) (sender receiver : SeLe4n.ThreadId)
    (rid : SeLe4n.ReplyId) (unbound : Bool := false) : Option KernelError :=
  match sender.toValid?, receiver.toValid? with
  | some _, some _ =>
    match lookupTcb st receiver with
    | none => none
    | some rT =>
      match cond unbound .unbound rT.schedContextBinding with
      | .unbound =>
        match lookupTcb st sender with
        | none => none
        | some cT =>
          match cT.schedContextBinding.scId? with
          | some scId =>
            match st.getSchedContext? scId with
            | some sc =>
              if !sc.boundThread.isEqSome sender then some .invalidArgumentZero
              else
                match sc.scReply with
                | some old =>
                  if old == rid then some .invalidArgumentZero
                  else if (st.getReply? old).isNone then some .objectNotFound
                  else none
                | none => none
            | none => some .objectNotFound
          | none => none
      | _ => none
  | _, _ => some (.invalidArgument 0)

/-- **The donation refuses as `linkedDonationRefusal?` reads**, on any state
whose reads are the entry state's, the caller blocked on its reply and linked
to the free reply object `rid`. -/
theorem receiveRendezvousDonationRefusal?_of_linked {sF st : SystemState}
    {sender receiver : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {tS cT : TCB} {r : Reply}
    (hS : lookupTcb sF sender = some tS) (hSc : lookupTcb st sender = some cT)
    (hSI : ∃ e t, tS.ipcState = .blockedOnReply e t)
    (hSB : tS.schedContextBinding = cT.schedContextBinding) (hSR : tS.replyObject = some rid)
    (hR : ∀ rT, lookupTcb st receiver = some rT →
      ∃ rT', lookupTcb sF receiver = some rT' ∧ rT'.schedContextBinding = rT.schedContextBinding)
    (hSC : ∀ id, sF.getSchedContext? id = st.getSchedContext? id)
    (hRid : sF.getReply? rid = some r) (hRf : r.prev = none ∧ r.next = none ∧ r.caller.isSome)
    (hRk : ∀ x, (sF.getReply? x).isSome = (st.getReply? x).isSome)
    (hTk : ∀ t, (lookupTcb sF t).isSome = (lookupTcb st t).isSome) :
    receiveRendezvousDonationRefusal? sF receiver sender =
      linkedDonationRefusal? st sender receiver rid := by
  obtain ⟨e, t, hI⟩ := hSI
  unfold receiveRendezvousDonationRefusal? linkedDonationRefusal?
  simp only [not_isEqSome_eq_bne]
  have hCall : rendezvousDequeuedCall sF sender = true := by
    unfold rendezvousDequeuedCall; rw [hS]; dsimp only; rw [hI]
  rw [if_pos hCall]
  cases hSV : sender.toValid? with
  | none => rfl
  | some sV =>
    cases hRV : receiver.toValid? with
    | none => rfl
    | some rV =>
      dsimp only
      have e1 := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hSV
      have e2 := SeLe4n.ThreadId.toValid?_some_val_eq _ _ hRV
      unfold callDonationRefusal?
      rw [e1, e2]
      cases hRst : lookupTcb st receiver with
      | none =>
        have h0 : lookupTcb sF receiver = none := by
          have := hTk receiver; rw [hRst] at this
          cases h : lookupTcb sF receiver <;> simp_all
        rw [h0]
      | some rT =>
        obtain ⟨rT', hRF, hB⟩ := hR rT hRst
        rw [hRF]; dsimp only [cond]; rw [hB]
        cases rT.schedContextBinding with
        | unbound =>
          dsimp only; rw [hS, hSc]; dsimp only; rw [hSB]
          cases cT.schedContextBinding.scId? with
          | none => rfl
          | some scId =>
            dsimp only
            unfold donateRefusal?
            rw [hSC scId]
            cases st.getSchedContext? scId with
            | none => rfl
            | some sc =>
              dsimp only
              by_cases hb : (sc.boundThread != some sender) = true
              · rw [if_pos hb, if_pos hb]; rfl
              · rw [if_neg hb, if_neg hb, hS]
                dsimp only
                have hPF : donationPushFrame? sF tS = .ok (rid, r) := by
                  obtain ⟨hp, hn, hc⟩ := hRf
                  unfold donationPushFrame?
                  rw [hSR]; dsimp only; rw [hRid]; dsimp only
                  rw [hp, hn]
                  have hc' : r.caller.isNone = false := by
                    cases h : r.caller <;> simp_all
                  simp [hc']
                rw [hPF]
                dsimp only
                unfold donationPushRefusal?
                have hRecvSome : (lookupTcb sF receiver).isNone = false := by rw [hRF]; rfl
                cases sc.scReply with
                | none => simp [hRecvSome]
                | some old =>
                  dsimp only
                  by_cases ho : (old == rid) = true
                  · rw [if_pos ho, if_pos ho]; rfl
                  · rw [if_neg ho, if_neg ho]
                    have hk := hRk old
                    have hne : (some old == some rid) = false := by simpa using ho
                    cases h1 : st.getReply? old <;> cases h2 : sF.getReply? old <;>
                      simp_all
        | _ => rfl

/-- Agreement off the run-queue links keeps what the hand-off reads. -/
theorem handoffReadsKept_of_offRunLinks {s' s : SystemState}
    (h : SystemState.objectsAgreeOffRunLinks s' s) : handoffReadsKept s' s := by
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
      cases o' <;> cases o <;> first | rfl | (simp only [KernelObject.withoutRunLinks] at hx; cases hx; done) |
        (simp only [KernelObject.withoutRunLinks] at hx; cases hx; rfl) | skip
      case tcb.tcb t' t =>
        simp only [KernelObject.withoutRunLinks, KernelObject.tcb.injEq] at hx
        have := congrArg (fun t : TCB => (t.ipcState, t.schedContextBinding, t.replyObject)) hx
        exact congrArg (fun p => Sum.inl (Sum.inl p)) this

/-- **A wake of a thread already ready keeps what the hand-off reads**: it marks
the thread ready and writes its run-queue links. -/
theorem wakeThread_handoffReadsKept_of_ready (st : SystemState) (tid : SeLe4n.ThreadId)
    (c : Concurrency.CoreId) (hR : ∀ t, st.getTcb? tid = some t → t.ipcState = .ready) :
    handoffReadsKept (wakeThread st tid c).1 st := by
  rw [wakeThread_state_eq_enqueue]
  unfold enqueueRunnableOnCore
  split
  · next tcb h _ =>
    split
    · exact .refl _
    · intro x
      have k := handoffReadsKept_of_offRunLinks (SystemState.runEnqueueAdmitted_objectsAgreeOffRunLinks
        (st.rewriteObject tid.toObjId (.tcb (tcb.setIpcState .ready))
          (SystemState.rewriteAdmissible_tcb h _)) (determineTargetCore st tid) tid
        tcb.boostedPriority) x
      refine k.trans ?_
      show ((st.objects.insert tid.toObjId (.tcb (tcb.setIpcState .ready)))[x]?).map _ = _
      rw [ObjectStore.getElem?_insert']
      by_cases hE : tid.toObjId = x
      · subst hE
        simp only [beq_self_eq_true, ↓reduceIte, Option.map_some,
          (SystemState.getTcb?_eq_some_iff st tid tcb).mp h]
        simp [handoffView, hR tcb h]
      · simp only [beq_iff_eq, hE, ↓reduceIte]
  · exact .refl _

/-- What the hand-off reads of a thread. -/
@[inline] def tcbHandoffReads (t : TCB) : ThreadIpcState × SchedContextBinding × Option SeLe4n.ReplyId :=
  (t.ipcState, t.schedContextBinding, t.replyObject)

namespace handoffReadsKept
variable {s' s : SystemState}

theorem lookupTcb (h : handoffReadsKept s' s) (t : SeLe4n.ThreadId) :
    (SeLe4n.Kernel.lookupTcb s' t).map tcbHandoffReads = (SeLe4n.Kernel.lookupTcb s t).map tcbHandoffReads := by
  have hx := h t.toObjId
  unfold SeLe4n.Kernel.lookupTcb SystemState.getTcb?
  cases t.isReserved
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : s'.objects[t.toObjId]? with
    | none => rw [h1] at hx; cases h2 : s.objects[t.toObjId]? <;> simp_all
    | some o' =>
      cases h2 : s.objects[t.toObjId]? with
      | none => rw [h1, h2] at hx; cases hx
      | some o =>
        rw [h1, h2] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        cases o' <;> cases o <;> first | rfl | (simp only [handoffView] at hx; cases hx; done) |
          (simp only [handoffView, Sum.inl.injEq] at hx
           simp only [Option.map_some, tcbHandoffReads, hx]) |
          (simp only [handoffView] at hx; cases hx; rfl)
  · rfl

theorem getReply? (h : handoffReadsKept s' s) (id : SeLe4n.ReplyId) :
    s'.getReply? id = s.getReply? id := by
  have hx := h id.toObjId
  unfold SystemState.getReply?
  cases h1 : s'.objects[id.toObjId]? with
  | none => rw [h1] at hx; cases h2 : s.objects[id.toObjId]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[id.toObjId]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o' <;> cases o <;> first | rfl | (simp only [handoffView] at hx; cases hx; done) |
        (simp only [handoffView, Sum.inl.injEq, Sum.inr.injEq] at hx; rw [hx]) |
        (simp only [handoffView] at hx; cases hx; rfl)

end handoffReadsKept

/-- A donation whose dequeued thread is not blocked on a reply refuses nothing. -/
theorem receiveRendezvousDonationRefusal?_of_notReply {sF : SystemState}
    {receiver dq : SeLe4n.ThreadId}
    (h : ∀ t, lookupTcb sF dq = some t → ∀ e o, t.ipcState ≠ .blockedOnReply e o) :
    receiveRendezvousDonationRefusal? sF receiver dq = none := by
  unfold receiveRendezvousDonationRefusal?
  have : rendezvousDequeuedCall sF dq = false := by
    unfold rendezvousDequeuedCall
    cases hT : lookupTcb sF dq with
    | none => rfl
    | some t =>
      dsimp only
      cases hI : t.ipcState with
      | blockedOnReply e o => exact absurd hI (h t hT e o)
      | _ => rfl
  rw [if_neg (by simp [this])]

-- Its closed terms belong to the compiled reader it is inlined into, so the
-- image holds none under this name.
set_option compiler.extract_closed false in
/-- **The hand-off's refusal**, read off the receive's entry state: only a
rendezvous that links a granting caller other than the receiver to the receive's
reply object donates (`linkedDonationRefusal?`); every other receive leaves the
dequeued thread off a reply, and the hand-off refuses nothing. -/
@[inline] def handoffRefusal? (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) (st : SystemState) (unbound : Bool := false) :
    Option KernelError :=
  match st.getEndpoint? endpointId with
  | some ep =>
      match ep.sendQ.head with
      | some sender =>
          match lookupTcb st sender with
          | some senderTcb =>
              if ipcStateIsCall senderTcb.ipcState &&
                  (senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyId.isSome &&
                  sender != receiver then
                match replyId with
                | some rid => linkedDonationRefusal? st sender receiver rid unbound
                | none => none
              else none
          | none => none
      | none => none
  | none => none

/-- `handoffRefusal?` with the reply object as its code (`0` for none). -/
@[inline] def handoffRefusalW? (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyCode : UInt64) (st : SystemState) (unbound : Bool := false) :
    Option KernelError :=
  match st.getEndpoint? endpointId with
  | some ep =>
      match ep.sendQ.head with
      | some sender =>
          match lookupTcb st sender with
          | some senderTcb =>
              if ipcStateIsCall senderTcb.ipcState &&
                  (senderTcb.ipcCanGrant || senderTcb.ipcCanGrantReply) && replyCode != 0 &&
                  sender != receiver then
                linkedDonationRefusal? st sender receiver ⟨replyCode⟩ unbound
              else none
          | none => none
      | none => none
  | none => none

theorem handoffRefusalW?_eq (endpointId : SeLe4n.ObjId) (receiver : SeLe4n.ThreadId)
    (replyCode : UInt64) (st : SystemState) (unbound : Bool) :
    handoffRefusalW? endpointId receiver replyCode st unbound =
      handoffRefusal? endpointId receiver (SeLe4n.ReplyId.ofLinkCode replyCode) st unbound := by
  unfold handoffRefusalW? handoffRefusal?
  by_cases h : replyCode = 0
  · simp [h]
  · simp [h, SeLe4n.ReplyId.ofLinkCode]

/-- A thread stored with an IPC state looks up with it. -/
theorem lookupTcb_storedState_self {s : SystemState} {t : SeLe4n.ThreadId} {x y : TCB}
    (h : lookupTcb (storedState t.toObjId (.tcb x) s) t = some y) : y = x := by
  rw [lookupTcb_storedState_tcb] at h
  split at h
  · cases h
  · simp only [↓reduceIte, Option.some.injEq] at h; exact h.symm

/-- **On the receive's block path the hand-off refuses nothing**: the receiver
it hands to is blocked on its receive. -/
theorem donationRefusal_blocked {sF sB : SystemState} {receiver : SeLe4n.ThreadId}
    {c : Concurrency.CoreId} (hF : handoffReadsKept sF (removeRunnableOnCore sB receiver c))
    (hB : ∀ t, lookupTcb sB receiver = some t → ∀ e o, t.ipcState ≠ .blockedOnReply e o) :
    receiveRendezvousDonationRefusal? sF receiver receiver = none := by
  apply receiveRendezvousDonationRefusal?_of_notReply
  intro t hT e o hI
  have k := (hF.trans (handoffReadsKept_of_offRunLinks
    (removeRunnableOnCore_objectsAgreeOffRunLinks sB receiver c))).lookupTcb receiver
  rw [hT] at k
  cases hB' : lookupTcb sB receiver with
  | none => rw [hB'] at k; cases k
  | some u =>
    rw [hB'] at k
    simp only [Option.map_some, Option.some.injEq, tcbHandoffReads, Prod.mk.injEq] at k
    exact hB u hB' e o (k.1 ▸ hI)

/-- A thread off a reply stays off it across states agreeing on what the
hand-off reads. -/
theorem notReply_of_handoffReadsKept {s' s : SystemState} (h : handoffReadsKept s' s)
    {t : SeLe4n.ThreadId}
    (hs : ∀ u, lookupTcb s t = some u → ∀ e o, u.ipcState ≠ .blockedOnReply e o) :
    ∀ u, lookupTcb s' t = some u → ∀ e o, u.ipcState ≠ .blockedOnReply e o := by
  intro u hu e o hI
  have k := h.lookupTcb t
  rw [hu] at k
  cases hv : lookupTcb s t with
  | none => rw [hv] at k; cases k
  | some v =>
    rw [hv] at k
    simp only [Option.map_some, Option.some.injEq, tcbHandoffReads, Prod.mk.injEq] at k
    exact hs v hv e o (k.1 ▸ hI)

/-- After a thread store with a state off a reply, the thread is off a reply. -/
theorem notReply_storedState_self {s : SystemState} {t : SeLe4n.ThreadId} {x : TCB}
    (hx : ∀ e o, x.ipcState ≠ .blockedOnReply e o) :
    ∀ u, lookupTcb (storedState t.toObjId (.tcb x) s) t = some u → ∀ e o,
      u.ipcState ≠ .blockedOnReply e o := by
  intro u hu; rw [lookupTcb_storedState_self hu]; exact hx

/-- A thread store elsewhere keeps a thread off a reply. -/
theorem notReply_storedState_other {s : SystemState} {k : SeLe4n.ObjId} {x : TCB}
    {t : SeLe4n.ThreadId} (hk : k ≠ t.toObjId)
    (hs : ∀ u, lookupTcb s t = some u → ∀ e o, u.ipcState ≠ .blockedOnReply e o) :
    ∀ u, lookupTcb (storedState k (.tcb x) s) t = some u → ∀ e o,
      u.ipcState ≠ .blockedOnReply e o := by
  intro u hu
  rw [lookupTcb_storedState_tcb] at hu
  split at hu
  · cases hu
  · exact hs u hu

/-- A thread store keeps a thread off a reply when the stored state is off a
reply, or it stores elsewhere. -/
theorem notReply_storedState {s : SystemState} {k : SeLe4n.ObjId} {x : TCB} {t : SeLe4n.ThreadId}
    (hx : k = t.toObjId → ∀ e o, x.ipcState ≠ .blockedOnReply e o)
    (hs : k ≠ t.toObjId → ∀ u, lookupTcb s t = some u → ∀ e o, u.ipcState ≠ .blockedOnReply e o) :
    ∀ u, lookupTcb (storedState k (.tcb x) s) t = some u → ∀ e o,
      u.ipcState ≠ .blockedOnReply e o := by
  by_cases hk : k = t.toObjId
  · subst hk; exact notReply_storedState_self (hx rfl)
  · exact notReply_storedState_other hk (hs hk)

/-- An IPC-state store with a state off a reply keeps every thread off a reply
that was. -/
theorem storeTcbIpcStateAndMessage_notReply {X Y : SystemState} {r t : SeLe4n.ThreadId}
    {s : ThreadIpcState} {m : Option IpcMessage} (hS : ∀ e o, s ≠ .blockedOnReply e o)
    (h : storeTcbIpcStateAndMessage X r s m = .ok Y)
    (hX : ∀ u, lookupTcb X t = some u → ∀ e o, u.ipcState ≠ .blockedOnReply e o) :
    ∀ u, lookupTcb Y t = some u → ∀ e o, u.ipcState ≠ .blockedOnReply e o := by
  unfold storeTcbIpcStateAndMessage at h
  cases hT : lookupTcb X r with
  | none => unfold modifyTcb at h; rw [hT] at h; cases h
  | some v =>
    rw [modifyTcb_eq_stored _ hT] at h
    cases h
    exact notReply_storedState (fun _ e o => by simpa using hS e o) (fun _ => hX)

/-- Two states agree, id by id, on what `f` reads of each object. -/
abbrev agreeUnder {α : Type} (f : KernelObject → α) (s' s : SystemState) : Prop :=
  ∀ x : SeLe4n.ObjId, (s'.objects[x]?).map f = (s.objects[x]?).map f

theorem agreeUnder.trans {α : Type} {f : KernelObject → α} {a b c : SystemState}
    (h₂ : agreeUnder f c b) (h₁ : agreeUnder f b a) : agreeUnder f c a :=
  fun x => (h₂ x).trans (h₁ x)

theorem agreeUnder_storedState {α : Type} {f : KernelObject → α} {st : SystemState}
    {k : SeLe4n.ObjId} {o o0 : KernelObject} (h0 : st.objects[k]? = some o0) (hV : f o = f o0) :
    agreeUnder f (storedState k o st) st := by
  intro x
  rw [storedState_getElem?]
  by_cases hE : k = x
  · subst hE; simp only [beq_self_eq_true, ↓reduceIte, h0, Option.map_some, hV]
  · simp only [beq_iff_eq, hE, ↓reduceIte]

/-- What a scheduling-context read sees of an object: a context whole, anything
else by kind. -/
noncomputable def scView : KernelObject → SchedContext ⊕ KernelObjectType
  | .schedContext sc => .inl sc
  | o => .inr o.objectType

theorem agreeUnder_scView_of_handoff {s' s : SystemState} (h : handoffReadsKept s' s) :
    agreeUnder scView s' s := by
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
      cases o' <;> cases o <;> first | rfl | (simp only [handoffView] at hx; cases hx; done) |
        (simp only [handoffView, Sum.inl.injEq, Sum.inr.injEq] at hx; rw [hx]) |
        (simp only [handoffView] at hx; cases hx; rfl)

theorem agreeUnder_scView.getSchedContext? {s' s : SystemState} (h : agreeUnder scView s' s)
    (id : SeLe4n.SchedContextId) : s'.getSchedContext? id = s.getSchedContext? id := by
  have hx := h id.toObjId
  unfold SystemState.getSchedContext?
  cases h1 : s'.objects[id.toObjId]? with
  | none => rw [h1] at hx; cases h2 : s.objects[id.toObjId]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[id.toObjId]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o' <;> cases o <;> first | rfl | (simp only [scView] at hx; cases hx; done) |
        (simp only [scView, Sum.inl.injEq] at hx; rw [hx]) |
        (simp only [scView] at hx; cases hx; rfl)

/-- A typed thread write keeps what the hand-off reads when its update does. -/
theorem updateTcb_handoffReadsKept (st : SystemState) (tid : SeLe4n.ThreadId) {f : TCB → TCB}
    (hf : ∀ t, handoffView (.tcb (f t)) = handoffView (.tcb t)) :
    handoffReadsKept (st.updateTcb tid f) st := by
  cases hT : st.getTcb? tid with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact .refl _
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hT]
    intro x
    show ((st.objects.insert tid.toObjId (.tcb (f t)))[x]?).map _ = _
    rw [ObjectStore.getElem?_insert']
    by_cases hE : tid.toObjId = x
    · subst hE
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some,
        (SystemState.getTcb?_eq_some_iff st tid t).mp hT, hf]
    · simp only [beq_iff_eq, hE, ↓reduceIte]

/-- A successful reply link is the two stores it makes: the reply object takes
its caller, then the caller takes the reply. -/
theorem linkCallerReply_ok_eq {X Y : SystemState} {caller : SeLe4n.ThreadId}
    {rid : SeLe4n.ReplyId} (h : SystemState.linkCallerReply caller rid X = .ok ((), Y)) :
    ∃ r t, X.getReply? rid = some r ∧ r.isFree = true ∧ rid.isReserved = false ∧
      X.getTcb? caller = some t ∧
      Y = storedState caller.toObjId (.tcb { t with replyObjectCode := SeLe4n.ReplyId.linkCode (some rid) })
        (storedState rid.toObjId (.reply { r with callerCode := SeLe4n.ThreadId.linkCode (some caller) }) X) := by
  unfold SystemState.linkCallerReply SystemState.linkReply at h
  cases hR : X.getReply? rid with
  | none => rw [hR] at h; cases h
  | some r =>
    have hO := getReply?_some_objects hR
    rw [hR] at h
    dsimp only at h
    by_cases hF : (r.isFree && !rid.isReserved) = true
    · rw [if_pos hF, (storeObject_eq_storedState _ _ _)] at h
      dsimp only at h
      rw [getTcb?_storedState_nonTcb (fun _ e => by cases e) (fun _ e => by cases e) hO] at h
      cases hT : X.getTcb? caller with
      | none => rw [hT] at h; cases h
      | some t =>
        rw [hT] at h
        dsimp only at h
        by_cases hN : t.replyObject.isNone = true
        · rw [if_pos hN, (storeObject_eq_storedState _ _ _)] at h
          cases h
          obtain ⟨hF1, hF2⟩ := (Bool.and_eq_true _ _).mp hF
          exact ⟨r, t, rfl, hF1, by simpa using hF2, rfl, rfl⟩
        · rw [if_neg hN] at h; cases h
    · rw [if_neg hF] at h; cases h

/-- A reply read after storing that reply. -/
theorem getReply?_storedState_self (s : SystemState) (rid : SeLe4n.ReplyId) (r : Reply) :
    (storedState rid.toObjId (.reply r) s).getReply? rid = some r := by
  unfold SystemState.getReply?
  rw [storedState_getElem?]
  simp

/-- A thread that looks up is not a reserved id. -/
theorem isReserved_of_lookupTcb {s : SystemState} {t : SeLe4n.ThreadId} {u : TCB}
    (h : lookupTcb s t = some u) : t.isReserved = false := by
  unfold lookupTcb at h; split at h
  · cases h
  · next hr => simpa using hr

/-- A successful thread store is the store of the updated record. -/
theorem storeTcbIpcStateAndMessage_ok_eq {X Y : SystemState} {r : SeLe4n.ThreadId}
    {s : ThreadIpcState} {m : Option IpcMessage} (h : storeTcbIpcStateAndMessage X r s m = .ok Y) :
    ∃ u, lookupTcb X r = some u ∧
      Y = storedState r.toObjId (.tcb (TCB.setIpcState { u with pendingMessage := m } s)) X := by
  cases hU : lookupTcb X r with
  | none => unfold storeTcbIpcStateAndMessage modifyTcb at h; rw [hU] at h; cases h
  | some u => rw [storeTcbIpcStateAndMessage_eq_stored hU] at h; cases h; exact ⟨u, rfl, rfl⟩

/-- **A granting caller linked by the receive donates as
`linkedDonationRefusal?` reads**, off the receive's entry state. -/
theorem linkedHandoff_donationRefusal {st st1 stL st3 sF : SystemState}
    {sender receiver : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId} {sTcb t1 T1 : TCB}
    {msg : Option IpcMessage}
    (kPop : handoffReadsKept st1 st) (hL : lookupTcb st sender = some sTcb)
    (hT1 : lookupTcb st1 sender = some t1)
    (hT1I : ∃ e o, T1.ipcState = .blockedOnReply e o)
    (hT1B : T1.schedContextBinding = t1.schedContextBinding)
    (hLk : SystemState.linkCallerReply sender rid
      (storedState sender.toObjId (.tcb T1) st1) = .ok ((), stL))
    (h3 : storeTcbIpcStateAndMessage stL receiver .ready msg = .ok st3)
    (hF : handoffReadsKept sF (st3.linkReplyWaiter sender receiver)) (hNe : sender ≠ receiver) :
    receiveRendezvousDonationRefusal? sF receiver sender =
      linkedDonationRefusal? st sender receiver rid := by
  have kL := linkCallerReply_kindsAgree hLk
  have hO1 := lookupTcb_some_objects _ _ _ hT1
  have hSr := isReserved_of_lookupTcb hT1
  obtain ⟨r, t, hR0, hFree, hRidR, hT0, rfl⟩ := linkCallerReply_ok_eq hLk
  have hXs : (storedState sender.toObjId (.tcb T1) st1).objects[sender.toObjId]? = some (.tcb T1) := by
    rw [storedState_getElem?]; simp
  have hTt : t = T1 := by
    have := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT0
    rw [hXs] at this; cases this; rfl
  subst hTt
  have hRO := getReply?_some_objects hR0
  have hIdNe : rid.toObjId ≠ sender.toObjId := by
    intro e; rw [e, hXs] at hRO; cases hRO
  have hRNe : sender.toObjId ≠ receiver.toObjId :=
    fun e => hNe (SeLe4n.ThreadId.toObjId_injective _ _ e)
  obtain ⟨u, hU, rfl⟩ := storeTcbIpcStateAndMessage_ok_eq h3
  have hRr := isReserved_of_lookupTcb hU
  have hUO := lookupTcb_some_objects _ _ _ hU
  have hFW := hF.trans (linkReplyWaiter_handoffReadsKept _ sender receiver)
  have hYs : (storedState rid.toObjId (.reply { r with callerCode := SeLe4n.ThreadId.linkCode (some sender) })
      (storedState sender.toObjId (.tcb t) st1)).objects[sender.toObjId]? = some (.tcb t) := by
    rw [storedState_getElem?]; simp [hIdNe, hXs]
  -- What the donation reads of the caller.
  have eS := hFW.lookupTcb sender
  rw [lookupTcb_storedState_tcb, lookupTcb_storedState_tcb] at eS
  simp only [hSr, Bool.false_eq_true, ↓reduceIte, Ne.symm hRNe, Option.map_some] at eS
  cases hS : lookupTcb sF sender with
  | none => rw [hS] at eS; cases eS
  | some tS =>
  rw [hS] at eS
  simp only [Option.map_some, Option.some.injEq, tcbHandoffReads, Prod.mk.injEq] at eS
  obtain ⟨eI, eB, eR⟩ := eS
  have ePop := kPop.lookupTcb sender
  rw [hT1, hL] at ePop
  simp only [Option.map_some, Option.some.injEq, tcbHandoffReads, Prod.mk.injEq] at ePop
  -- The receiver's binding, read through every write.
  have hRcv : ∀ rT, lookupTcb st receiver = some rT →
      ∃ rT', lookupTcb sF receiver = some rT' ∧ rT'.schedContextBinding = rT.schedContextBinding := by
    intro rT hRst
    have e1 := kPop.lookupTcb receiver
    rw [hRst] at e1
    have eU := hU
    rw [lookupTcb_storedState_tcb, lookupTcb_storedState_nonTcb (fun _ e => by cases e)
      (o0 := .reply r) (fun _ e => by cases e) hRO,
      lookupTcb_storedState_tcb] at eU
    simp only [hRr, Bool.false_eq_true, ↓reduceIte, hRNe] at eU
    rw [eU] at e1
    simp only [Option.map_some, Option.some.injEq, tcbHandoffReads, Prod.mk.injEq] at e1
    have e2 := hFW.lookupTcb receiver
    rw [lookupTcb_storedState_tcb] at e2
    simp only [hRr, Bool.false_eq_true, ↓reduceIte, Option.map_some] at e2
    cases hRF : lookupTcb sF receiver with
    | none => rw [hRF] at e2; cases e2
    | some rT' =>
      rw [hRF] at e2
      simp only [Option.map_some, Option.some.injEq, tcbHandoffReads, Prod.mk.injEq] at e2
      exact ⟨rT', rfl, e2.2.1.trans e1.2.1⟩
  -- Scheduling contexts: only threads and the reply were written.
  have aSC : agreeUnder scView sF st := by
    refine (agreeUnder_scView_of_handoff hFW).trans ?_
    refine (agreeUnder_storedState (f := scView) hUO ?_).trans ?_
    · simp only [scView, KernelObject.objectType]
    refine (agreeUnder_storedState (f := scView) hYs ?_).trans ?_
    · simp only [scView, KernelObject.objectType]
    refine (agreeUnder_storedState (f := scView) hRO ?_).trans ?_
    · simp only [scView, KernelObject.objectType]
    refine (agreeUnder_storedState (f := scView) hO1 ?_).trans (agreeUnder_scView_of_handoff kPop)
    simp only [scView, KernelObject.objectType]
  -- The linked reply.
  have hRid : sF.getReply? rid = some { r with callerCode := SeLe4n.ThreadId.linkCode (some sender) } := by
    rw [hFW.getReply?, getReply?_storedState_nonReply (fun _ e => by cases e) (fun _ e => by cases e) hUO,
      getReply?_storedState_nonReply (fun _ e => by cases e) (fun _ e => by cases e) hYs,
      getReply?_storedState_self]
  obtain ⟨-, hPv, hNx⟩ := (Reply.isFree_iff r).mp hFree
  have kAll : kindsAgree sF st := by
    refine hFW.kinds.trans ((kindsAgree_storedState hUO ?_).trans (kL.trans
      ((kindsAgree_storedState hO1 ?_).trans kPop.kinds))) <;> rfl
  obtain ⟨e, o, hTI⟩ := hT1I
  refine receiveRendezvousDonationRefusal?_of_linked hS hL ⟨e, o, ?_⟩ ?_ ?_ hRcv
    (agreeUnder_scView.getSchedContext? aSC) hRid
    ⟨hPv, hNx, by
      show (SeLe4n.ThreadId.ofLinkCode (SeLe4n.ThreadId.linkCode (some sender))).isSome = true
      rw [SeLe4n.ThreadId.ofLinkCode_linkCode _
        (fun e => by cases e; simp [SeLe4n.ThreadId.isReserved] at hSr)]; rfl⟩
    kAll.getReply? kAll.lookupTcb
  · rw [eI]; exact hTI
  · rw [eB, ← ePop.2.1, ← hT1B]
  · rw [eR]
    exact SeLe4n.ReplyId.ofLinkCode_linkCode (some rid)
      (fun e => by obtain rfl := Option.some.inj e; exact absurd hRidR (by decide))

/-- **The hand-off refuses as `handoffRefusal?` reads**, on any state whose
reads are those the per-core receive left. -/
theorem endpointReceiveDualOnCore_donationRefusal (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId) (replyId : Option SeLe4n.ReplyId) (c : Concurrency.CoreId)
    {st st' : SystemState} {dq : SeLe4n.ThreadId} {sgi : Option (Concurrency.CoreId × Concurrency.SgiKind)}
    (h : endpointReceiveDualOnCore endpointId receiver replyId c st = (st', .ok (dq, sgi)))
    {sF : SystemState} (hF : handoffReadsKept sF st') :
    receiveRendezvousDonationRefusal? sF receiver dq = handoffRefusal? endpointId receiver replyId st := by
  unfold endpointReceiveDualOnCore at h
  unfold handoffRefusal?
  cases hE : st.getEndpoint? endpointId with
  | none => rw [hE] at h; dsimp only at h; split at h <;> cases h
  | some ep =>
    have hEp : st.objects[endpointId]? = some (.endpoint ep) := by
      unfold SystemState.getEndpoint? at hE; split at hE <;> simp_all
    rw [hE] at h
    dsimp only at h ⊢
    cases hH : ep.sendQ.head with
    | some sender =>
      rw [hH] at h
      dsimp only at h ⊢
      cases hPop : endpointQueuePopHead endpointId false st with
      | error e => rw [hPop] at h; cases h
      | ok res =>
        obtain ⟨s', sTcb, st1⟩ := res
        rw [hPop] at h
        have hHd : (if false = true then ep.receiveQ else ep.sendQ).head = some sender := hH
        have hEq := endpointQueuePopHead_popped_eq_head _ _ _ _ _ _ _ _ hEp hHd hPop
        have hL := endpointQueuePopHead_popped_tcb_eq_lookup _ _ _ _ _ _ _ _ hEp hHd hPop
        subst hEq
        have kPop := endpointQueuePopHead_handoffReadsKept hPop
        dsimp only at h
        rw [hL]; dsimp only
        have hS1 : (lookupTcb st1 s').isSome := by rw [kPop.kinds.lookupTcb, hL]; rfl
        obtain ⟨t1, hT1⟩ := Option.isSome_iff_exists.mp hS1
        simp only [storeTcbIpcStateAndMessage_eq_stored hT1] at h
        cases hI : sTcb.ipcState
        case blockedOnCall epc =>
          simp only [hI] at h
          dsimp only [ipcStateIsCall]
          rw [if_pos trivial] at h
          simp only [Bool.true_and]
          split at h
          · next hG =>
            cases replyId with
            | none => simp at hG
            | some rid =>
              dsimp only at h
              split at h
              · cases h
              split at h
              · cases h
              · next stL hLk =>
                split at h
                · next st3 h3 =>
                  simp only [Prod.mk.injEq, Except.ok.injEq] at h
                  obtain ⟨rfl, rfl, -⟩ := h
                  simp only [Option.isSome_some, Bool.and_true] at hG ⊢
                  rw [hG, Bool.true_and]
                  by_cases hNe : s' = receiver
                  · subst hNe
                    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    apply receiveRendezvousDonationRefusal?_of_notReply
                    refine notReply_of_handoffReadsKept hF ?_
                    refine notReply_of_handoffReadsKept (linkReplyWaiter_handoffReadsKept _ _ _) ?_
                    obtain ⟨u, -, rfl⟩ := storeTcbIpcStateAndMessage_ok_eq h3
                    exact notReply_storedState_self (by intro e o h; simp at h)
                  · rw [if_pos (by simpa using hNe)]
                    exact linkedHandoff_donationRefusal (T1 := TCB.setIpcState
                      { t1 with pendingMessage := none } (.blockedOnReply endpointId (some receiver)))
                      kPop hL hT1 ⟨_, _, TCB.ipcState_setIpcState _ _⟩ rfl hLk h3 hF hNe
                · cases h
          · next hG =>
            rw [if_neg (by simp only [Bool.not_eq_true] at hG; simp [hG])]
            split at h
            · next st4 h4 =>
              simp only [Prod.mk.injEq, Except.ok.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              apply receiveRendezvousDonationRefusal?_of_notReply
              refine notReply_of_handoffReadsKept hF ?_
              refine storeTcbIpcStateAndMessage_notReply (by intro e o h; cases h) h4 ?_
              refine notReply_of_handoffReadsKept
                (updateTcb_handoffReadsKept _ s' (f := TCB.inactiveAfterCall true) (fun _ => rfl)) ?_
              exact notReply_storedState_self (by intro e o h; simp at h)
            · cases h
        all_goals
          simp only [hI] at h
          dsimp only [ipcStateIsCall] at h ⊢
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h
          · next st4 h4 =>
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            apply receiveRendezvousDonationRefusal?_of_notReply
            refine notReply_of_handoffReadsKept hF ?_
            refine storeTcbIpcStateAndMessage_notReply (by intro e o h; cases h) h4 ?_
            refine notReply_of_handoffReadsKept (wakeThread_handoffReadsKept_of_ready _ _ _ ?_) ?_
            · intro t ht
              have := (SystemState.getTcb?_eq_some_iff _ _ _).mp ht
              rw [storedState_getElem?] at this
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, KernelObject.tcb.injEq] at this
              subst this; simp
            · exact notReply_storedState_self (by intro e o h; simp at h)
          · cases h
    | none =>
      rw [hH] at h
      dsimp only at h ⊢
      split at h
      · cases h
      · split at h
        · cases h
        · next stQ _ =>
          split at h
          · cases h
          · next stB hB =>
            have hObj : ∃ u : TCB, stB.objects[receiver.toObjId]? = some (.tcb (TCB.setIpcState
                { u with pendingMessage := none } (.blockedOnReceive endpointId))) := by
              unfold storeTcbIpcStateAndMessage at hB
              cases hT : lookupTcb stQ receiver with
              | none => unfold modifyTcb at hB; rw [hT] at hB; cases hB
              | some u =>
                rw [modifyTcb_eq_stored _ hT] at hB
                cases hB
                exact ⟨u, by rw [storedState_getElem?]; simp⟩
            obtain ⟨u, hU⟩ := hObj
            have hNR : ∀ e o, (TCB.setIpcState { u with pendingMessage := none }
                (.blockedOnReceive endpointId)).ipcState ≠ .blockedOnReply e o := by
              intro e o hI; simp at hI
            split at h
            · simp only [Prod.mk.injEq, Except.ok.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              refine donationRefusal_blocked hF (fun t ht => ?_)
              have := lookupTcb_some_objects _ _ _ ht
              rw [hU] at this; cases this; exact hNR
            · next rTcb hG =>
              have hR : rTcb = TCB.setIpcState { u with pendingMessage := none }
                  (.blockedOnReceive endpointId) := by
                have := (SystemState.getTcb?_eq_some_iff _ _ _).mp hG
                rw [hU] at this; cases this; rfl
              split at h
              · rw [storeObject_eq_storedState] at h
                dsimp only at h
                simp only [Prod.mk.injEq, Except.ok.injEq] at h
                obtain ⟨rfl, rfl, -⟩ := h
                refine donationRefusal_blocked hF (fun t ht => ?_)
                have := lookupTcb_storedState_self ht
                subst this; subst hR
                exact hNR
              · cases h

end SeLe4n.Kernel
