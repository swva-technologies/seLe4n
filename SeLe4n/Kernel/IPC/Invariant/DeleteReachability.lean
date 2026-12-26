-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.CancelAllReachability
import SeLe4n.Kernel.IPC.Invariant.CancelAllPreservation
import SeLe4n.Kernel.IPC.Invariant.RunQueueAgreement.Capability

/-!
# The reachable state along the whole delete chain

STATUS: staged for WS-ZA ZA5.4 part 29: the reachable state (`ipcReachable`)
is carried, with the bundle the delete carries (`finalisingDeleteBundle`),
along every step of a final delete: the slot delete, the page teardown, the
finalisation, the retire, a thread slot's set, the space change, and the
revocation and zombie loops.  Staged because `ipcReachable` lives in the
staged `Reachability` module; it moves to production with it.

Beyond the IPC bundle, the store's invariant and the budgets — which the bundle
the delete carries already holds — the reachable state reads the notification
queues, the donation chains and the run-queue agreement.  The slot delete, the derivation-link writes, the page teardown and a
thread slot's copy write none of what those read (`ReachLinkFrame`); the
finalisation and the retire keep them on their own
(`finaliseFinalObject_preserves_ipcReachable`,
`retireFinalObject_preserves_ipcReachable`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

-- ============================================================================
-- §1  What the reachable state reads beyond the bundle
-- ============================================================================

/-- **What the queue invariants of the reachable state read of an object**: a
thread's IPC state, four wait-ring links, priority and run-queue entry; a
notification; an endpoint; a reply; a scheduling context's reply-stack head. -/
inductive ReachLinkView where
  | tcb (ipc : ThreadIpcState) (ringLinks : UInt64 × UInt64 × UInt64 × UInt64)
      (priority : SeLe4n.Priority) (runCore : Nat) (runLink : RunQueueLink)
  | notification (n : Notification)
  | endpoint (e : Endpoint)
  | reply (r : Reply)
  | schedContext (head : Option SeLe4n.ReplyId)

/-- The view of one slot of the store. -/
noncomputable def reachLinkViewOf : Option KernelObject → Option ReachLinkView
  | some (.tcb t) => some (.tcb t.ipcState t.ringLinks t.priority t.runCoreCode
      (TCB.runLink t))
  | some (.notification n) => some (.notification n)
  | some (.endpoint e) => some (.endpoint e)
  | some (.reply r) => some (.reply r)
  | some (.schedContext sc) => some (.schedContext sc.scReply)
  | _ => none

/-- **A step that writes nothing the queue invariants read**: every key keeps
its view, and the scheduler is untouched. -/
structure ReachLinkFrame (st st' : SystemState) : Prop where
  view : ∀ oid : SeLe4n.ObjId, reachLinkViewOf st'.objects[oid]? = reachLinkViewOf st.objects[oid]?
  scheduler : st'.scheduler = st.scheduler

/-- **The queue invariants of the reachable state**: what it reads beyond the
IPC bundle, the store's invariant and the budgets. -/
def reachQueueInvariant (st : SystemState) : Prop :=
  waitRingsConsistent st ∧ donationChainWellFormed st ∧ st.runQueueRefined

namespace ReachLinkFrame

theorem refl (st : SystemState) : ReachLinkFrame st st := ⟨fun _ => rfl, rfl⟩

theorem trans {a b c : SystemState} (h₁ : ReachLinkFrame a b) (h₂ : ReachLinkFrame b c) :
    ReachLinkFrame a c :=
  ⟨fun o => (h₂.view o).trans (h₁.view o), h₂.scheduler.trans h₁.scheduler⟩

end ReachLinkFrame

-- ============================================================================
-- §2  The frame keeps the queue invariants
-- ============================================================================

theorem reachLinkViewOf_eq_tcb {o : Option KernelObject} {a : ThreadIpcState}
    {b : UInt64 × UInt64 × UInt64 × UInt64} {c : SeLe4n.Priority} {e : Nat} {f : RunQueueLink}
    (h : reachLinkViewOf o = some (.tcb a b c e f)) :
    ∃ t, o = some (.tcb t) ∧ t.ipcState = a ∧ t.ringLinks = b ∧ t.priority = c ∧
      t.runCoreCode = e ∧ TCB.runLink t = f := by
  rcases o with _ | ⟨t | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
    simp only [reachLinkViewOf, reduceCtorEq, Option.some.injEq, ReachLinkView.tcb.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨t, rfl, h1, h2, h3, h4, h5⟩

theorem reachLinkViewOf_eq_notification {o : Option KernelObject} {n : Notification}
    (h : reachLinkViewOf o = some (.notification n)) : o = some (.notification n) := by
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
    simp only [reachLinkViewOf, reduceCtorEq, Option.some.injEq,
      ReachLinkView.notification.injEq] at h
  rw [h]

/-- A ring holder is read back off its view. -/
theorem reachLinkViewOf_eq_holder {o : Option KernelObject} {obj : KernelObject}
    (hH : obj.isRingHolder) (h : reachLinkViewOf o = reachLinkViewOf (some obj)) : o = some obj := by
  cases obj with
  | notification n => exact reachLinkViewOf_eq_notification h
  | endpoint e =>
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
      simp only [reachLinkViewOf, reduceCtorEq, Option.some.injEq,
        ReachLinkView.endpoint.injEq] at h
    rw [h]
  | _ => exact absurd hH id

theorem reachLinkViewOf_eq_reply {o : Option KernelObject} {r : Reply}
    (h : reachLinkViewOf o = some (.reply r)) : o = some (.reply r) := by
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;>
    simp only [reachLinkViewOf, reduceCtorEq, Option.some.injEq, ReachLinkView.reply.injEq] at h
  rw [h]

/-- The reply-stack links of a slot, read off its view. -/
theorem replyStackLinks?_of_view (o : Option KernelObject) :
    replyStackLinks? o = (reachLinkViewOf o).bind fun
      | .reply r => some (r.prev, r.next)
      | _ => none := by
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

/-- A scheduling context's reply-stack head, read off its view. -/
theorem schedContextStackHead?_of_view (o : Option KernelObject) :
    schedContextStackHead? o = (reachLinkViewOf o).bind fun
      | .schedContext h => some h
      | _ => none := by
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

namespace ReachLinkFrame

variable {st st' : SystemState}

theorem tcb_fwd (F : ReachLinkFrame st st') {k : SeLe4n.ObjId} {ty : TCB}
    (h : st.objects[k]? = some (.tcb ty)) :
    ∃ tx, st'.objects[k]? = some (.tcb tx) ∧ tx.ipcState = ty.ipcState ∧
      tx.ringLinks = ty.ringLinks ∧ tx.priority = ty.priority ∧
      tx.runCoreCode = ty.runCoreCode ∧ TCB.runLink tx = TCB.runLink ty :=
  reachLinkViewOf_eq_tcb ((F.view k).trans (by rw [h]; rfl))

theorem tcb_bwd (F : ReachLinkFrame st st') {k : SeLe4n.ObjId} {tx : TCB}
    (h : st'.objects[k]? = some (.tcb tx)) :
    ∃ ty, st.objects[k]? = some (.tcb ty) ∧ ty.ipcState = tx.ipcState ∧
      ty.ringLinks = tx.ringLinks ∧ ty.priority = tx.priority ∧
      ty.runCoreCode = tx.runCoreCode ∧ TCB.runLink ty = TCB.runLink tx :=
  reachLinkViewOf_eq_tcb ((F.view k).symm.trans (by rw [h]; rfl))

theorem runLinkOn (F : ReachLinkFrame st st') (c : CoreId) (t : SeLe4n.ThreadId) :
    st'.runLinkOn c t = st.runLinkOn c t := by
  unfold SystemState.runLinkOn
  cases hG : st.getTcb? t with
  | some ty =>
    obtain ⟨tx, hx, -, -, -, hC, hL⟩ :=
      F.tcb_fwd ((SystemState.getTcb?_eq_some_iff _ _ _).mp hG)
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hx]
    show TCB.runLinkOn tx c = TCB.runLinkOn ty c
    unfold TCB.runLinkOn; rw [hC, hL]
  | none =>
    cases hG' : st'.getTcb? t with
    | none => rfl
    | some tx =>
      obtain ⟨ty, hy, -⟩ := F.tcb_bwd ((SystemState.getTcb?_eq_some_iff _ _ _).mp hG')
      rw [(SystemState.getTcb?_eq_some_iff _ _ _).mpr hy] at hG; cases hG

theorem donationChainFrame (F : ReachLinkFrame st st') :
    SeLe4n.Kernel.donationChainFrame st st' :=
  ⟨fun oid => by rw [replyStackLinks?_of_view, replyStackLinks?_of_view, F.view oid],
   fun oid => by rw [schedContextStackHead?_of_view, schedContextStackHead?_of_view, F.view oid],
   fun oid r' hR hC => ⟨r', reachLinkViewOf_eq_reply ((F.view oid).symm.trans (by rw [hR]; rfl)),
     hC⟩⟩

/-- **The frame keeps the wait rings.** -/
theorem rings (F : ReachLinkFrame st st') (hN : waitRingsConsistent st) :
    waitRingsConsistent st' :=
  waitRingsConsistent_of_tcbLinkFrame hN
    (fun k o hn hH => reachLinkViewOf_eq_holder hH ((F.view k).symm.trans (by rw [hn])))
    (fun k o hn hH => reachLinkViewOf_eq_holder hH ((F.view k).trans (by rw [hn])))
    (fun k ty hy => let ⟨tx, hx, h1, h2, h3, _⟩ := F.tcb_fwd hy
      ⟨tx, hx, h1, WaitRing.SameRingFields.of_ringLinks h2 h3⟩)
    (fun k tx hx => let ⟨ty, hy, h1, h2, _, h4, _⟩ := F.tcb_bwd hx
      ⟨ty, hy, h1.symm, (congrArg (·.1) h2).symm, (congrArg (·.2.1) h2).symm, h4.symm⟩)

/-- **The frame keeps every queue invariant of the reachable state.** -/
theorem preserves (F : ReachLinkFrame st st') (h : reachQueueInvariant st) :
    reachQueueInvariant st' := by
  obtain ⟨hN, hD, hR⟩ := h
  refine ⟨F.rings hN,
    donationChainWellFormed_of_frame F.donationChainFrame hD,
    SystemState.runQueueRefined_of_frame (fun c t => F.runLinkOn c t)
      (by rw [F.scheduler]) (by rw [F.scheduler]) hR⟩

end ReachLinkFrame

-- ============================================================================
-- §3  The steps of the delete that write nothing the queues read
-- ============================================================================

theorem reachLinkViewOf_withoutLinks (o : KernelObject) :
    reachLinkViewOf (some o.withoutLinks) = reachLinkViewOf (some o) := by
  cases o <;> rfl

namespace ReachLinkFrame

/-- A step that writes no object and leaves the scheduler untouched. -/
theorem of_objects_eq {st st' : SystemState} (hO : st'.objects = st.objects)
    (hS : st'.scheduler = st.scheduler) : ReachLinkFrame st st' :=
  ⟨fun _ => by rw [hO], hS⟩

/-- A step that writes derivation links alone. -/
theorem of_agreeOffDerivationLinks {st st' : SystemState}
    (hA : SystemState.objectsAgreeOffDerivationLinks st' st)
    (hS : st'.scheduler = st.scheduler) : ReachLinkFrame st st' :=
  ⟨fun o => proj_eq_of_map_eq _ _ reachLinkViewOf_withoutLinks (hA o).map_withoutLinks, hS⟩

/-- An insert that keeps its key's view. -/
theorem of_insert {st : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hV : reachLinkViewOf (some o) = reachLinkViewOf st.objects[k]?) :
    ReachLinkFrame st { st with objects := st.objects.insert k o } :=
  ⟨proj_insert_eq _ hInv hV, rfl⟩

/-- A store that keeps its key's view. -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hS : SeLe4n.Model.storeObject k o st = .ok ((), st'))
    (hV : reachLinkViewOf (some o) = reachLinkViewOf st.objects[k]?) : ReachLinkFrame st st' := by
  refine ⟨fun oid => ?_, storeObject_scheduler_eq st st' k o hS⟩
  by_cases h : oid = k
  · subst h; rw [storeObject_objects_eq st st' oid o hInv hS]; exact hV
  · rw [storeObject_objects_ne st st' k oid o h hInv hS]

/-- A thread rewritten in its slot keeping its view. -/
theorem updateTcb (st : SystemState) (t : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt)
    (hf : ∀ x, reachLinkViewOf (some (.tcb (f x))) = reachLinkViewOf (some (.tcb x))) :
    ReachLinkFrame st (st.updateTcb t f) := by
  cases hG : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hG]; exact .refl st
  | some x =>
    rw [SystemState.updateTcb_eq_of_some hG]
    exact of_insert hInv (by rw [(SystemState.getTcb?_eq_some_iff st t x).mp hG]; exact hf x)

/-- A run of slot-link writes. -/
theorem linkReach {st₀ st : SystemState} (h : SystemState.linkReach st₀ st)
    (hInv : st₀.objects.invExt) : ReachLinkFrame st₀ st :=
  of_agreeOffDerivationLinks (h.agree hInv) (by rw [h.fields])

/-- A derivation edge. -/
theorem cdtAddChild (st : SystemState) (p c : SlotRef) (op : DerivationOp)
    (hInv : st.objects.invExt) : ReachLinkFrame st (st.cdtAddChild p c op) :=
  (of_objects_eq (st := st) (st' := { st with cdt := st.cdt.addEdge p c op }) rfl rfl).trans
    (linkReach (SystemState.cdtAddChild_reach st p c op) hInv)

/-- The splice of a deleted slot out of the derivation tree. -/
theorem spliceDeletedCdtNode (st : SystemState) (ref : SlotRef) (hInv : st.objects.invExt) :
    ReachLinkFrame st (SeLe4n.Kernel.spliceDeletedCdtNode st ref) :=
  of_agreeOffDerivationLinks (spliceDeletedCdtNode_agree hInv ref).1
    (spliceDeletedCdtNode_scheduler st ref)

/-- `.cspaceDelete`: the core delete empties one slot of a CNode or a thread,
which keeps every view, and the splice writes links alone. -/
theorem cspaceDeleteSlot {st st' : SystemState} {addr : CSpaceAddr} (hInv : st.objects.invExt)
    (hStep : SeLe4n.Kernel.cspaceDeleteSlot addr st = .ok ((), st')) : ReachLinkFrame st st' := by
  obtain ⟨stC, hCore, rfl⟩ := cspaceDeleteSlot_ok_decompose addr st st' hStep
  have hIC := cspaceDeleteSlotCore_invExt _ _ _ hInv hCore
  generalize st.slotFinalObject addr.cnode addr.slot = named
  refine trans ?_ ((of_objects_eq (st := stC) (st' := stC.loseCarve named) rfl rfl).trans
    (spliceDeletedCdtNode (stC.loseCarve named) addr hIC))
  rcases cspaceDeleteSlotCore_ok_cases hCore with ⟨cn, hO, hS⟩ | ⟨t, hO, hS⟩
  · exact storeObject hInv hS (by rw [hO]; rfl)
  · exact storeObject hInv hS (by rw [hO]; rfl)

/-- An exchange of two slots: two slot-holding objects refilled, the tree, then
links. -/
theorem exchangeSlots {st : SystemState} (hInv : st.objects.invExt) (a b : SlotRef) :
    ReachLinkFrame st (st.exchangeSlots a b) :=
  SystemState.exchangeSlots_closed (ReachLinkFrame st)
    (fun s s' r o cap hI F hO _ _ hS =>
      F.trans (storeObject hI hS (by rw [hO]; cases o <;> rfl)))
    (fun s t F => F.trans (of_objects_eq (st := s) (st' := { s with cdt := t }) rfl rfl))
    (fun _ _ hI F hR => F.trans (linkReach hR hI)) hInv a b (.refl st)

/-- The page teardown after a final delete writes VSpace roots and page-table
entries alone. -/
theorem finaliseDestroyedCapabilities {ec : CoreId} {named : List SeLe4n.ObjId}
    {pages : List MappedPage} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : SeLe4n.Kernel.finaliseDestroyedCapabilities ec named pages st = .ok ((), st')) :
    ReachLinkFrame st st' := by
  have hF := finaliseDestroyedCapabilities_ok_frame ec named pages st st' hInv h
  refine ⟨fun oid => ?_, hF.2.2⟩
  rcases hF.2.1 oid with e | ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ | ⟨_, _, hr, hr', -⟩
  · rw [e]
  · rw [hr, hr']; rfl
  · rw [hr, hr']; rfl

/-- A thread slot's copy: the slot's delete, the insert of the copied capability
into the thread's space slot, and the derivation edge. -/
theorem threadSlotCopied {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    ReachLinkFrame st (SeLe4n.Kernel.threadSlotCopied st tid slot srcCNode srcSlot rights data) := by
  have hD := cspaceDeleteSlot hInv (copyIntoThreadSlot_delete hT slot)
  obtain ⟨-, hI⟩ := threadSlotDeleted_tcb hInv hT slot
  rcases threadSlotCopied_cases st tid slot srcCNode srcSlot rights data with ⟨-, e⟩ | ⟨cap, -, e⟩
  · rw [e]; exact hD
  · rw [e]
    have hU := SystemState.updateTcb_preserves_objects_invExt _ tid
      (·.insertSpaceCap slot (TCB.spaceCopyOf cap rights data)) hI
    exact hD.trans ((updateTcb _ tid (·.insertSpaceCap slot (TCB.spaceCopyOf cap rights data)) hI
      fun _ => rfl).trans (cdtAddChild _ _ _ _ hU))

end ReachLinkFrame

-- ============================================================================
-- §4  The reachable state along the delete chain
-- ============================================================================

/-- **The reachable state and the bundle the delete carries**, together: what
every step of a final delete keeps. -/
def reachableDeleteBundle (s : SystemState) : Prop :=
  ipcReachable s ∧ finalisingDeleteBundle s

/-- The reachable state, from the bundle the delete carries and the queues. -/
theorem ipcReachable_of_bundle {s : SystemState} (h : finalisingDeleteBundle s)
    (hQ : reachQueueInvariant s) : ipcReachable s :=
  ⟨h.1.1, h.1.2.1, h.2.budgets, hQ⟩

theorem ipcReachable.reachQueueInvariant {s : SystemState} (h : ipcReachable s) :
    reachQueueInvariant s := h.2.2.2

/-- **The finalisation keeps the reachable state and the bundle.** -/
theorem finaliseFinalObject_preserves_reachableDeleteBundle (target : UInt64) (st : SystemState)
    (h : reachableDeleteBundle st) : reachableDeleteBundle (finaliseFinalObject target st) :=
  ⟨finaliseFinalObject_preserves_ipcReachable target h.1 h.2.1.2.2 h.2.2,
    finaliseFinalObject_preserves_finalisingDeleteBundle target st h.2⟩

/-- **The retire after the finalisation keeps the reachable state and the
bundle.** -/
theorem retireFinalisedObject_preserves_reachableDeleteBundle (ec : CoreId)
    (target finalWord : UInt64) (st : SystemState) (h : reachableDeleteBundle st) :
    reachableDeleteBundle (retireFinalisedObject ec target finalWord st) :=
  ⟨retireFinalisedObject_preserves_ipcReachable ec target finalWord h.1 h.2,
    retireFinalisedObject_preserves_finalisingDeleteBundle ec target finalWord st h.2⟩

/-- **The slot delete and the page teardown keep the reachable state and the
bundle**: the bundle by its own theorem, the queues by the frame. -/
theorem cspaceDeleteSlotTeardown_preserves_reachableDeleteBundle {ec : CoreId}
    {addr : CSpaceAddr} {named : List SeLe4n.ObjId} {pages : List MappedPage}
    {st st1 st2 : SystemState} (h : reachableDeleteBundle st)
    (hD : cspaceDeleteSlot addr st = .ok ((), st1))
    (hF : finaliseDestroyedCapabilities ec named pages st1 = .ok ((), st2)) :
    reachableDeleteBundle st2 := by
  have hB := cspaceDeleteSlotTeardown_preserves_finalisingDeleteBundle h.2 hD hF
  have hI1 := cspaceDeleteSlot_preserves_objects_invExt st st1 addr h.2.1.2.1 hD
  exact ⟨ipcReachable_of_bundle hB (((ReachLinkFrame.cspaceDeleteSlot h.2.1.2.1 hD).trans
    (ReachLinkFrame.finaliseDestroyedCapabilities hI1 hF)).preserves h.1.reachQueueInvariant), hB⟩

/-- **An exchange of two slots keeps the reachable state and the bundle.** -/
theorem exchangeSlots_preserves_reachableDeleteBundle {st : SystemState}
    (h : reachableDeleteBundle st) (a b : SlotRef) :
    reachableDeleteBundle (st.exchangeSlots a b) :=
  have hB := exchangeSlots_preserves_finalisingDeleteBundle h.2 a b
  ⟨ipcReachable_of_bundle hB
    ((ReachLinkFrame.exchangeSlots h.2.1.2.1 a b).preserves h.1.reachQueueInvariant), hB⟩

/-- `.cspaceDelete`: **the finalising delete keeps the reachable state and the
bundle** — the slot delete's and the teardown's, then the finalisation's and
the retire's. -/
theorem cspaceDeleteSlotFinalising_preserves_reachableDeleteBundle (ec : CoreId)
    (addr : CSpaceAddr) (st st' : SystemState) (h : reachableDeleteBundle st)
    (hStep : cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    reachableDeleteBundle st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st st' hStep
  exact retireFinalisedObject_preserves_reachableDeleteBundle ec _ _ st2
    (cspaceDeleteSlotTeardown_preserves_reachableDeleteBundle h hD hF)

/-- `.cspaceRevoke`: **the finalising revocation keeps the reachable state and
the bundle** — through every delete it runs and every finalisation. -/
theorem cspaceRevokeCdtFinalising_preserves_reachableDeleteBundle (ec : CoreId)
    (addr : CSpaceAddr) (st st' : SystemState) (h : reachableDeleteBundle st)
    (hStep : cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    reachableDeleteBundle st' :=
  cspaceRevokeCdtFinalising_closed reachableDeleteBundle
    (fun c s s' hQ hD => cspaceDeleteSlotFinalising_preserves_reachableDeleteBundle ec c s s' hQ hD)
    (fun d s hQ => finaliseFinalObject_preserves_reachableDeleteBundle d s hQ)
    (fun a b _ hQ _ _ => exchangeSlots_preserves_reachableDeleteBundle hQ a b)
    h hStep

/-- `.cspaceDelete`: **the zombie delete keeps the reachable state and the
bundle** — a chain of finalising deletes and finalisations. -/
theorem cspaceDeleteSlotZombie_preserves_reachableDeleteBundle (ec : CoreId)
    (addr : CSpaceAddr) (st st' : SystemState) (h : reachableDeleteBundle st)
    (hStep : cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    reachableDeleteBundle st' :=
  cspaceDeleteSlotZombie_closed reachableDeleteBundle
    (fun c s s' hQ hD => cspaceDeleteSlotFinalising_preserves_reachableDeleteBundle ec c s s' hQ hD)
    (fun d s hQ => finaliseFinalObject_preserves_reachableDeleteBundle d s hQ)
    (fun a b _ hQ _ _ => exchangeSlots_preserves_reachableDeleteBundle hQ a b)
    h hStep

-- ============================================================================
-- §5  The set-space copy
-- ============================================================================

/-- **A thread slot's copy keeps the reachable state**: the IPC bundle by its
own theorem, the budgets by the scheduling-link frame, the queues by this
module's frame. -/
theorem threadSlotCopied_preserves_ipcReachable {st : SystemState} {tid : SeLe4n.ThreadId}
    {t : TCB} (h : ipcReachable st) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    ipcReachable (threadSlotCopied st tid slot srcCNode srcSlot rights data) :=
  ⟨threadSlotCopied_preserves_ipcInvariantFull h.objects_invExt h.ipcInvariantFull hT slot
      srcCNode srcSlot rights data,
    (threadSlotCopied_tcb h.objects_invExt hT slot srcCNode srcSlot rights data).2,
    allTimeoutBudgetsNone_of_aux (SchedLinkFrame.threadSlotCopied h.objects_invExt hT slot
      srcCNode srcSlot rights data).aux h.allTimeoutBudgetsNone,
    (ReachLinkFrame.threadSlotCopied h.objects_invExt hT slot srcCNode srcSlot rights data).preserves
      h.reachQueueInvariant⟩

/-- **A thread space slot's set keeps the reachable state**: the copy, then the
retire after it. -/
theorem threadSlotSet_preserves_ipcReachable (ec : CoreId) {st : SystemState}
    {tid : SeLe4n.ThreadId} {t : TCB} (h : ipcReachable st) (hT : st.getTcb? tid = some t)
    (slot : SeLe4n.Slot) (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (rights : AccessRightSet) (data : UInt64) :
    ipcReachable (threadSlotSet ec st tid slot srcCNode srcSlot rights data) := by
  unfold threadSlotSet
  exact retireFinalObject_preserves_ipcReachable ec _ _
    (threadSlotCopied_preserves_ipcReachable h hT slot srcCNode srcSlot rights data)

/-- **A space change keeps the reachable state** — each slot set does. -/
theorem copyThreadSpaces_preserves_ipcReachable (ec : CoreId) {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (h : ipcReachable st)
    (hStep : copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') : ipcReachable st' := by
  obtain ⟨tcb, t1, t2, hT, -, -, -, hT1, -, hT2, -, rfl⟩ :=
    copyThreadSpaces_ok_steps h.objects_invExt hStep
  exact threadSlotSet_preserves_ipcReachable ec (threadSlotSet_preserves_ipcReachable ec
    (threadSlotSet_preserves_ipcReachable ec h hT _ _ _ _ _) hT1 _ _ _ _ _) hT2 _ _ _ _ _

/-- `.tcbSetSpace` through the zombie delete: **the loop's passes keep the
reachable state and the bundle, and the space change after them keeps the
reachable state and the scheduling links.** -/
theorem copyThreadSpacesZombie_preserves_ipcReachable (ec : CoreId) {st st' : SystemState}
    {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (h : reachableDeleteBundle st)
    (hStep : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    ipcReachable st' ∧ schedContextLinkInvariant st' := by
  have hChain : ∀ s, FinalisingDeleteChain ec st s → reachableDeleteBundle s := fun _ hR =>
    hR.closed reachableDeleteBundle
      (fun c s s' hQ hD => cspaceDeleteSlotFinalising_preserves_reachableDeleteBundle ec c s s' hQ hD)
      (fun d s hQ => finaliseFinalObject_preserves_reachableDeleteBundle d s hQ)
      (fun a b _ hQ _ _ => exchangeSlots_preserves_reachableDeleteBundle hQ a b) h
  have step : ∀ s, reachableDeleteBundle s → copyThreadSpaces ec s vtid cnSrc vrSrc cnData fhSrc = .ok st' →
      ipcReachable st' ∧ schedContextLinkInvariant st' := fun s hs hC =>
    ⟨copyThreadSpaces_preserves_ipcReachable ec hs.1 hC,
      copyThreadSpaces_preserves_schedContextLinkInvariant ec hs.1.objects_invExt hs.2.2 hC⟩
  rcases copyThreadSpacesZombie_cases hStep with h1 | ⟨s, hR, rfl | h2⟩
  · exact step st h h1
  · exact ⟨(hChain _ hR).1, (hChain _ hR).2.2⟩
  · exact step s (hChain s hR) h2


-- ============================================================================
-- §6  The run queues along the delete chain
-- ============================================================================

/-! WS-WQ WQ3.3: a cancel inside a finalisation rewrites its ring neighbours'
shared link pair, which is safe only while the wait rings are consistent (a ring
waiter is on no run queue).  So the delete chain's run-queue stage carries the
rings beside it: each slot delete and exchange keeps them by its link frame
(`ReachLinkFrame.rings`), each finalisation by its own walk
(`finaliseFinalObject_rings_runQueueEntryStage`), each retire by its frame. -/

/-- What a step of the delete chain carries, from the state `st` the chain
started on: the wait rings, and a kernel entry's worth of run-queue steps. -/
def deleteChainRunQueueCarried (st s : SystemState) : Prop :=
  waitRingsConsistent s ∧ SystemState.RunQueueEntryStage st s

namespace deleteChainRunQueueCarried

theorem start {st : SystemState} (hRings : waitRingsConsistent st) :
    deleteChainRunQueueCarried st st :=
  ⟨hRings, SystemState.RunQueueLinkStage.refl st, fun _ _ _ d => d⟩

variable {st : SystemState} (hInv : st.objects.invExt) (hR : st.runQueueRefined)
include hInv hR

/-- The retire after a finalisation: a node's retire writes the tree's issued
lines and the mask alone, any other target's is the finalisation and
`retireFinalObject`. -/
theorem retire (ec : CoreId) (target finalWord : UInt64) {s : SystemState}
    (h : deleteChainRunQueueCarried st s) :
    deleteChainRunQueueCarried st (retireFinalisedObject ec target finalWord s) := by
  obtain ⟨hIs, hRs⟩ := h.2.1 hInv hR
  rcases retireFinalisedObject_cases ec target finalWord s with ⟨-, hE⟩ | ⟨-, hE⟩
  · rw [hE]
    exact ⟨(ReachLinkFrame.of_objects_eq (Architecture.setIrqLineSignal_objects s _ _)
        (Architecture.setIrqLineSignal_scheduler s _ _)).rings h.1,
      h.2.trans (retireIrqNode_runQueueStage s _).entry⟩
  · rw [hE]
    have F := finaliseFinalObject_rings_runQueueEntryStage target s hIs hRs h.1
    exact ⟨retireFinalObject_preserves_waitRingsConsistent ec target finalWord
        (F.2.1 hIs hRs).1 F.1,
      (h.2.trans F.2).trans (retireFinalObject_runQueueStage ec _ _ _).entry⟩

/-- A finalising delete: the slot delete and the page teardown (link frames and
stages), then the retire. -/
theorem delete {ec : CoreId} (c : CSpaceAddr) (s s' : SystemState)
    (h : deleteChainRunQueueCarried st s)
    (hD : cspaceDeleteSlotFinalising ec c s = .ok ((), s')) :
    deleteChainRunQueueCarried st s' := by
  obtain ⟨hIs, hRs⟩ := h.2.1 hInv hR
  obtain ⟨s1, s2, hD1, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec c s s' hD
  have hI1 := cspaceDeleteSlot_preserves_objects_invExt s s1 c hIs hD1
  exact retire hInv hR ec _ _
    ⟨((ReachLinkFrame.cspaceDeleteSlot hIs hD1).trans
        (ReachLinkFrame.finaliseDestroyedCapabilities hI1 hF)).rings h.1,
      h.2.trans ((cspaceDeleteSlot_runQueueStage hD1).trans
        (finaliseDestroyedCapabilities_runQueueStage hF)).entry⟩

theorem finalise (target : UInt64) (s : SystemState) (h : deleteChainRunQueueCarried st s) :
    deleteChainRunQueueCarried st (finaliseFinalObject target s) := by
  obtain ⟨hIs, hRs⟩ := h.2.1 hInv hR
  have F := finaliseFinalObject_rings_runQueueEntryStage target s hIs hRs h.1
  exact ⟨F.1, h.2.trans F.2⟩

theorem exchange (a b : SlotRef) (s : SystemState) (h : deleteChainRunQueueCarried st s) :
    deleteChainRunQueueCarried st (s.exchangeSlots a b) :=
  ⟨(ReachLinkFrame.exchangeSlots (h.2.1 hInv hR).1 a b).rings h.1,
    h.2.trans (exchangeSlots_runQueueStage s a b).entry⟩

end deleteChainRunQueueCarried

theorem cspaceDeleteSlotFinalising_runQueueEntryStage {ec : CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlotFinalising ec addr st = .ok ((), st'))
    (hRings : waitRingsConsistent st) :
    SystemState.RunQueueEntryStage st st' :=
  SystemState.RunQueueEntryStage.of_refined fun hInv hR =>
    (deleteChainRunQueueCarried.delete hInv hR addr st st'
      (deleteChainRunQueueCarried.start hRings) h).2

theorem cspaceRevokeCdtFinalising_runQueueEntryStage {ec : CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceRevokeCdtFinalising ec addr st = .ok ((), st'))
    (hRings : waitRingsConsistent st) :
    SystemState.RunQueueEntryStage st st' :=
  SystemState.RunQueueEntryStage.of_refined fun hInv hR =>
    (cspaceRevokeCdtFinalising_closed (deleteChainRunQueueCarried st)
      (deleteChainRunQueueCarried.delete hInv hR)
      (deleteChainRunQueueCarried.finalise hInv hR)
      (fun a b s h _ _ => deleteChainRunQueueCarried.exchange hInv hR a b s h)
      (deleteChainRunQueueCarried.start hRings) h).2

/-- `.tcbSetSpace` through the zombie delete keeps the run queues in agreement:
the loop's passes are finalising deletes and finalisations, and the plain space
change after them is a run-queue stage (`copyThreadSpaces_runQueueStage`). -/
theorem copyThreadSpacesZombie_runQueueEntryStage {ec : CoreId}
    {st st' : SystemState} {vtid : SeLe4n.ValidThreadId} {cnSrc vrSrc : CSpaceAddr}
    {cnData : UInt64} {fhSrc : CSpaceAddr}
    (h : copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st')
    (hRings : waitRingsConsistent st) :
    SystemState.RunQueueEntryStage st st' := by
  refine SystemState.RunQueueEntryStage.of_refined fun hInv hR => ?_
  have hChain : ∀ s, FinalisingDeleteChain ec st s → deleteChainRunQueueCarried st s :=
    fun _ hC => hC.closed (deleteChainRunQueueCarried st)
      (deleteChainRunQueueCarried.delete hInv hR)
      (deleteChainRunQueueCarried.finalise hInv hR)
      (fun a b s h _ _ => deleteChainRunQueueCarried.exchange hInv hR a b s h)
      (deleteChainRunQueueCarried.start hRings)
  rcases copyThreadSpacesZombie_cases h with h1 | ⟨s, hC, rfl | h2⟩
  · exact (copyThreadSpaces_runQueueStage h1).entry
  · exact (hChain _ hC).2
  · exact (hChain _ hC).2.trans (copyThreadSpaces_runQueueStage h2).entry

theorem cspaceDeleteSlotZombie_runQueueEntryStage {ec : CoreId}
    {addr : CSpaceAddr} {st st' : SystemState}
    (h : cspaceDeleteSlotZombie ec addr st = .ok ((), st'))
    (hRings : waitRingsConsistent st) :
    SystemState.RunQueueEntryStage st st' :=
  SystemState.RunQueueEntryStage.of_refined fun hInv hR =>
    (cspaceDeleteSlotZombie_closed (deleteChainRunQueueCarried st)
      (deleteChainRunQueueCarried.delete hInv hR)
      (deleteChainRunQueueCarried.finalise hInv hR)
      (fun a b s h _ _ => deleteChainRunQueueCarried.exchange hInv hR a b s h)
      (deleteChainRunQueueCarried.start hRings) h).2

end SeLe4n.Kernel
