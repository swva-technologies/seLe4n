-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.Stage

/-! # The notification-queue writes, under one labelling

WS-SX SX21.1 (D46).  The writes a records frame does not keep (SX20's core
frames: the notification stores, the queue links, the bind and the unbind)
keep `notificationLabelsAgree` where each new queue end or link names a thread
of the label the slot asks for.  The two-way gate admits equal labels only
(`twoWayLabelGate_iff_eq`), so those labels come from the pre-state's own
clauses: a queue's head, its tail and a thread's neighbours all carry one
label, the notification's.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

namespace notificationLabelsAgree

variable {ctx : LabelingContext}

/-- **One slot rewritten**, the others kept. -/
theorem of_slot {st st' : SystemState} {k : SeLe4n.ObjId} (H : notificationLabelsAgree ctx st)
    (hNe : ∀ j, j ≠ k → st'.objects[j]? = st.objects[j]?)
    (hSelf : ∀ o', st'.objects[k]? = some o' → notificationEntryLabelsAgree ctx k o') :
    notificationLabelsAgree ctx st' := fun oid obj' hO => by
  by_cases hk : oid = k
  · subst hk; exact hSelf obj' hO
  · rw [hNe _ hk] at hO; exact H oid obj' hO

/-- A raw insert. -/
theorem insert {st : SystemState} {k : SeLe4n.ObjId} {o : KernelObject} (hInv : st.objects.invExt)
    (H : notificationLabelsAgree ctx st) (hSelf : notificationEntryLabelsAgree ctx k o) :
    notificationLabelsAgree ctx { st with objects := st.objects.insert k o } :=
  of_slot H (fun j hj => by
      show (st.objects.insert k o)[j]? = _
      exact ObjectStore.getElem?_insert_ne _ _ hj hInv)
    fun o' hO => by
      have : (st.objects.insert k o)[k]? = some o := by
        exact ObjectStore.getElem?_insert_self _ _ _ hInv
      rw [show ({ st with objects := st.objects.insert k o } : SystemState).objects[k]? = _ from this] at hO
      cases hO; exact hSelf

/-- A store. -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : SeLe4n.Model.storeObject k o st = .ok ((), st'))
    (H : notificationLabelsAgree ctx st) (hSelf : notificationEntryLabelsAgree ctx k o) :
    notificationLabelsAgree ctx st' :=
  of_slot H (fun j hj => storeObject_objects_ne st st' k j o hj hInv h) fun o' hO => by
    rw [storeObject_objects_eq st st' k o hInv h] at hO
    cases hO; exact hSelf

/-- A thread the store holds has a code that fits a ring link. -/
theorem fits_of_lookupTcb {st : SystemState} (H : notificationLabelsAgree ctx st)
    {t : SeLe4n.ThreadId} {tcb : TCB} (hL : lookupTcb st t = some tcb) : WaitRing.Fits t.word :=
  H.fits_tcb ((SystemState.getTcb?_eq_some_iff _ _ _).mp (getTcb?_of_lookupTcb _ _ _ hL))

/-- A thread named by a code that fits is named by a code that fits. -/
theorem fits_linkCode_ofLinkCode {c : UInt64} (h : WaitRing.Fits c) :
    WaitRing.Fits (SeLe4n.ThreadId.linkCode (SeLe4n.ThreadId.ofLinkCode c)) := by
  unfold SeLe4n.ThreadId.ofLinkCode
  split
  · exact WaitRing.fits_zero
  · exact h

/-- A thread's share, with its link labels stated. -/
theorem tcb_entry {oid : SeLe4n.ObjId} {y : TCB}
    (hI : ∀ nid, y.ipcState = .blockedOnNotification nid →
      notificationFlowGate ctx nid (SeLe4n.ThreadId.ofObjId oid) = true)
    (hL : WaitRing.TcbLinksIn (threadWordLabel ctx) oid.word y) (hF : WaitRing.Fits oid.word) :
    notificationEntryLabelsAgree ctx oid (.tcb y) := ⟨hI, hL.ringHeld, hF⟩

/-- **A notification's queue word rewritten**, its first waiter and its bound
thread admitted by the gate. -/
theorem ntfn_entry {oid : SeLe4n.ObjId} {n : Notification}
    (hB : ∀ t, n.boundTCB = some t → notificationFlowGate ctx oid t = true)
    (hH : ∀ t, n.waitHead = some t → notificationFlowGate ctx oid t = true)
    (hF : WaitRing.Fits n.waitHeadCode) :
    notificationEntryLabelsAgree ctx oid (.notification n) := ⟨hB, hH, hF⟩

/-- **A rewrite of ring links alone keeps agreement** when every thread's
links afterwards name threads of its label: the notifications and every
thread's IPC state are the pre-state's. -/
theorem of_linkRewrite {st : SystemState} {o' : ObjectStore} (H : notificationLabelsAgree ctx st)
    (hR : WaitRing.LinkRewrite st.objects o')
    (hL : WaitRing.LinksLabelled (threadWordLabel ctx) o') :
    notificationLabelsAgree ctx { st with objects := o' } := fun oid obj hO => by
  rcases hR.2.2 oid with e | ⟨t, t', h0, h1, np, nn, lp, ln, rfl⟩
  · exact H oid obj (by rw [← e]; exact hO)
  · change o'[oid]? = _ at hO
    rw [h1] at hO; cases hO
    exact ⟨(H oid _ h0).1, hL oid.word _ h1, (H oid _ h0).2.2⟩

/-- The gate at a thread of an admitted thread's label. -/
theorem gate_of_label {oid : SeLe4n.ObjId} {t u : SeLe4n.ThreadId}
    (hG : notificationFlowGate ctx oid t = true) (hL : ctx.threadLabelOf u = ctx.threadLabelOf t) :
    notificationFlowGate ctx oid u = true :=
  (twoWayLabelGate_iff_eq _ _).mpr (((twoWayLabelGate_iff_eq _ _).mp hG).trans hL.symm)

/-- Two threads admitted at one notification carry one label. -/
theorem label_of_gates {oid : SeLe4n.ObjId} {t u : SeLe4n.ThreadId}
    (ht : notificationFlowGate ctx oid t = true) (hu : notificationFlowGate ctx oid u = true) :
    ctx.threadLabelOf u = ctx.threadLabelOf t :=
  ((twoWayLabelGate_iff_eq _ _).mp hu).symm.trans ((twoWayLabelGate_iff_eq _ _).mp ht)

end notificationLabelsAgree

/-! ### The ring writes -/

namespace NtfnLabelsKept

/-- **The first waiter's detach**: the rings close over it, every link
rewritten to a thread of its holder's label. -/
theorem detachNtfnHead (st : SystemState) (h : SeLe4n.ThreadId)
    (hH : WaitRing.HeldAt st.objects h.word) :
    NtfnLabelsKept st (_root_.SeLe4n.Kernel.detachNtfnHead st h) := fun _ H =>
  notificationLabelsAgree.of_linkRewrite H (WaitRing.LinkRewrite.removeLinks _ _ _)
    (H.linksLabelled.removeLinks _ _ hH)

end NtfnLabelsKept

namespace notificationLabelsAgree

variable {ctx : LabelingContext}

/-- **A parked waiter linked into its ring**, whose first waiter carries its
label: the insertion point the walk finds carries the first waiter's. -/
theorem linkNtfnWaiter {st : SystemState} {w : SeLe4n.ThreadId} {headCode : UInt64}
    (H : notificationLabelsAgree ctx st)
    (hh : headCode ≠ 0 → threadWordLabel ctx headCode = ctx.threadLabelOf w)
    (hhH : headCode ≠ 0 → WaitRing.HeldAt st.objects headCode)
    (hbH : headCode ≠ 0 → WaitRing.insertPoint st.objects headCode w.word ≠ 0 →
      WaitRing.HeldAt st.objects (WaitRing.insertPoint st.objects headCode w.word))
    (hwF : WaitRing.Fits w.word) (hhF : WaitRing.Fits headCode) :
    notificationLabelsAgree ctx (_root_.SeLe4n.Kernel.linkNtfnWaiter st w headCode) :=
  of_linkRewrite H (WaitRing.LinkRewrite.insertLinks _ _ _ _)
    (H.linksLabelled.insertLinks hh (fun h0 hb =>
      (WaitRing.label_insertPoint H.linksLabelled hb).trans (hh h0)) hhH hbH hwF hhF
      (WaitRing.insertPoint_fits _ _ hhF))

/-- **The parked waiter's own links name threads of its label**, as its record
holds them: the insertion writes both of its wait links, and the run-leader
links are labelled for every thread.  The waiter is not yet waiting on the
ring, so the coherence above reads its pair as cleared; the block that follows
makes the ring hold it, and needs this. -/
theorem linkNtfnWaiter_own {st : SystemState} {w : SeLe4n.ThreadId} {headCode : UInt64}
    (H : notificationLabelsAgree ctx st) (hw0 : w.word ≠ 0)
    (hh : headCode ≠ 0 → threadWordLabel ctx headCode = ctx.threadLabelOf w)
    (hhH : headCode ≠ 0 → WaitRing.HeldAt st.objects headCode)
    (hbH : headCode ≠ 0 → WaitRing.insertPoint st.objects headCode w.word ≠ 0 →
      WaitRing.HeldAt st.objects (WaitRing.insertPoint st.objects headCode w.word))
    (hwF : WaitRing.Fits w.word) (hhF : WaitRing.Fits headCode) (x : TCB)
    (hx : (_root_.SeLe4n.Kernel.linkNtfnWaiter st w headCode).objects[w.toObjId]? = some (.tcb x)) :
    WaitRing.TcbLinksIn (threadWordLabel ctx) w.toObjId.word x := by
  obtain ⟨-, hL, -⟩ := linkNtfnWaiter H hh hhH hbH hwF hhF _ _ hx
  have own := WaitRing.ownLinks_insertLinks H.linksLabelled hw0 hwF hh
    (fun h0 hb => (WaitRing.label_insertPoint H.linksLabelled hb).trans (hh h0)) hhH hbH hhF
    (WaitRing.insertPoint_fits _ _ hhF)
  have e : ∀ f : TCB → UInt64, WaitRing.tcbWordAt
      (_root_.SeLe4n.Kernel.linkNtfnWaiter st w headCode).objects f w.word = f x := fun f => by
    unfold WaitRing.tcbWordAt; rw [show WaitRing.keyOf w.word = w.toObjId from rfl, hx]
  unfold _root_.SeLe4n.Kernel.linkNtfnWaiter at e
  dsimp only at e
  rw [e, e] at own
  exact ⟨own.1, own.2, by simpa using hL.2.2.1, by simpa using hL.2.2.2⟩

end notificationLabelsAgree

namespace NtfnLabelsKept

open notificationLabelsAgree in
/-- **A thread taken out of its notification's ring** (`tcbEPDequeue`): the
rings close over it, and the queue's new first waiter is its successor (of its
label, the notification's) or the old first waiter. -/
theorem removeFromNotificationWaitQueue (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) :
    NtfnLabelsKept st (_root_.SeLe4n.Kernel.removeFromNotificationWaitQueue st t) := fun ctx H => by
  unfold _root_.SeLe4n.Kernel.removeFromNotificationWaitQueue
  split
  · rename_i tcb hT
    split
    · rename_i oid hI
      split
      · rename_i notif hN hW
        dsimp only
        have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
        have hNo := (SystemState.getNotification?_eq_some_iff _ _ _).mp hN
        have hHt : tcb.Holds :=
          ⟨by rw [hI]; rfl, hRings.unqueued hTo (by rw [hI]; rfl)⟩
        obtain ⟨hSelf, hL, -⟩ := H _ _ hTo
        rw [TCB.ringHeld_of_holds hHt] at hL
        obtain ⟨hNx, -, -, -⟩ := hL
        have hG : notificationFlowGate ctx oid t = true := hSelf oid hI
        obtain ⟨hB, hH, hHF⟩ := H _ _ hNo
        have H1 := of_linkRewrite H (WaitRing.LinkRewrite.removeLinks st.objects notif.waitHeadCode t.word)
          (H.linksLabelled.removeLinks _ _ fun x hx => by
            rw [show WaitRing.keyOf t.word = t.toObjId from rfl, hTo] at hx
            cases hx; exact hHt)
        have hI1 : (WaitRing.removeLinks st.objects notif.waitHeadCode t.word).invExt :=
          (WaitRing.LinkRewrite.removeLinks _ _ _).1 hInv
        refine notificationLabelsAgree.insert (st := { st with
            objects := WaitRing.removeLinks st.objects notif.waitHeadCode t.word }) hI1 H1
          (ntfn_entry hB (fun u hu => ?_) (WaitRing.removeHead_fits _ _ hHF))
        change SeLe4n.ThreadId.ofLinkCode (WaitRing.removeHead st.objects notif.waitHeadCode t.word)
          = some u at hu
        unfold WaitRing.removeHead at hu
        by_cases h0 : notif.waitHeadCode = 0
        · simp [h0, SeLe4n.ThreadId.ofLinkCode] at hu
        · by_cases ht : t.word = notif.waitHeadCode
          · have h0' : ¬ t.word = 0 := ht ▸ h0
            rw [← ht] at hu
            by_cases hn : WaitRing.tcbWordAt st.objects TCB.waitNextCode t.word = t.word
            · simp [h0', hn, SeLe4n.ThreadId.ofLinkCode] at hu
            · simp only [h0', hn, ↓reduceIte] at hu
              have hw : WaitRing.tcbWordAt st.objects TCB.waitNextCode t.word = tcb.waitNextCode := by
                unfold WaitRing.tcbWordAt
                rw [show WaitRing.keyOf t.word = t.toObjId from rfl, hTo]
              rw [hw] at hu
              exact gate_of_label hG (LinkIn.label hNx hu)
          · simp only [h0, ht, ↓reduceIte] at hu
            exact hH u hu
      · exact H
    · exact H
  · exact H

end NtfnLabelsKept

end SeLe4n.Kernel
