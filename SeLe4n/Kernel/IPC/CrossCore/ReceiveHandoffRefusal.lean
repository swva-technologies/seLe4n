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
def handoffView : KernelObject →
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

theorem updateTcbAtCode_handoffReadsKept (st : SystemState) (k : Nat) {g : TCB → TCB}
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
    (f : LinkField) (x w : Nat) : handoffReadsKept (s.setSlotLinkWords o sl f x w) Z := by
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
    (rid : SeLe4n.ReplyId) : Option KernelError :=
  match sender.toValid?, receiver.toValid? with
  | some _, some _ =>
    match lookupTcb st receiver with
    | none => none
    | some rT =>
      match rT.schedContextBinding with
      | .unbound =>
        match lookupTcb st sender with
        | none => none
        | some cT =>
          match cT.schedContextBinding.scId? with
          | some scId =>
            match st.getSchedContext? scId with
            | some sc =>
              if sc.boundThread != some sender then some (.invalidArgument 0)
              else
                match sc.scReply with
                | some old =>
                  if old == rid then some (.invalidArgument 0)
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
        rw [hRF]; dsimp only; rw [hB]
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
              · rw [if_pos hb, if_pos hb]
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
                  · rw [if_pos ho, if_pos ho]
                  · rw [if_neg ho, if_neg ho]
                    have hk := hRk old
                    have hne : (some old == some rid) = false := by simpa using ho
                    cases h1 : st.getReply? old <;> cases h2 : sF.getReply? old <;>
                      simp_all
        | _ => rfl

end SeLe4n.Kernel
