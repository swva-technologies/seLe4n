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

/-- **The unchecked TCB write.** -/
theorem updateTcb {st : SystemState} {t : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (H : notificationLabelsAgree ctx st)
    (hSelf : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      notificationEntryLabelsAgree ctx t.toObjId (.tcb (f x))) :
    notificationLabelsAgree ctx (st.updateTcb t f) := by
  cases hT : st.getTcb? t with
  | none => rw [SystemState.updateTcb_eq_self_of_none hT]; exact H
  | some x =>
    rw [SystemState.updateTcb_eq_of_some hT]
    exact insert hInv H (hSelf x ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT))

/-- **The checked TCB write.** -/
theorem modifyTcb {st st' : SystemState} {t : SeLe4n.ThreadId} {f : TCB → TCB}
    (hInv : st.objects.invExt) (h : _root_.SeLe4n.Kernel.modifyTcb st t f = .ok st')
    (H : notificationLabelsAgree ctx st)
    (hSelf : ∀ x, st.objects[t.toObjId]? = some (.tcb x) →
      notificationEntryLabelsAgree ctx t.toObjId (.tcb (f x))) :
    notificationLabelsAgree ctx st' := by
  obtain ⟨tcb, hL, hSt⟩ := modifyTcb_ok_decompose h
  exact storeObject hInv hSt H (hSelf tcb (lookupTcb_some_objects st t tcb hL))

/-- A thread's share, with its link labels stated. -/
theorem tcb_entry {oid : SeLe4n.ObjId} {y : TCB}
    (hI : ∀ nid, y.ipcState = .blockedOnNotification nid →
      notificationFlowGate ctx nid (SeLe4n.ThreadId.ofObjId oid) = true)
    (hL : WaitRing.TcbLinksIn (threadWordLabel ctx) oid.word y) :
    notificationEntryLabelsAgree ctx oid (.tcb y) := ⟨hI, hL⟩

/-- **A notification's queue word rewritten**, its first waiter and its bound
thread admitted by the gate. -/
theorem ntfn_entry {oid : SeLe4n.ObjId} {n : Notification}
    (hB : ∀ t, n.boundTCB = some t → notificationFlowGate ctx oid t = true)
    (hH : ∀ t, n.waitHead = some t → notificationFlowGate ctx oid t = true) :
    notificationEntryLabelsAgree ctx oid (.notification n) := ⟨hB, hH⟩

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
    exact ⟨(H oid _ h0).1, hL oid.word _ h1⟩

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
theorem detachNtfnHead (st : SystemState) (h : SeLe4n.ThreadId) :
    NtfnLabelsKept st (_root_.SeLe4n.Kernel.detachNtfnHead st h) := fun _ H =>
  notificationLabelsAgree.of_linkRewrite H (WaitRing.LinkRewrite.removeLinks _ _ _)
    (H.linksLabelled.removeLinks _ _)

end NtfnLabelsKept

namespace notificationLabelsAgree

variable {ctx : LabelingContext}

/-- **A parked waiter linked into its ring**, whose first waiter carries its
label: the insertion point the walk finds carries the first waiter's. -/
theorem linkNtfnWaiter {st : SystemState} {w : SeLe4n.ThreadId} {headCode : UInt64}
    (H : notificationLabelsAgree ctx st)
    (hh : headCode ≠ 0 → threadWordLabel ctx headCode = ctx.threadLabelOf w) :
    notificationLabelsAgree ctx (_root_.SeLe4n.Kernel.linkNtfnWaiter st w headCode) :=
  of_linkRewrite H (WaitRing.LinkRewrite.insertLinks _ _ _ _)
    (H.linksLabelled.insertLinks hh fun h0 hb =>
      (WaitRing.label_insertPoint H.linksLabelled hb).trans (hh h0))

end notificationLabelsAgree

namespace NtfnLabelsKept

open notificationLabelsAgree in
/-- **A thread taken out of its notification's ring** (`tcbEPDequeue`): the
rings close over it, and the queue's new first waiter is its successor (of its
label, the notification's) or the old first waiter. -/
theorem removeFromNotificationWaitQueue (st : SystemState) (t : SeLe4n.ThreadId)
    (hInv : st.objects.invExt) :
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
        obtain ⟨hSelf, hNx, -, -, -⟩ := H _ _ hTo
        have hG : notificationFlowGate ctx oid t = true := hSelf oid hI
        obtain ⟨hB, hH⟩ := H _ _ hNo
        have H1 := of_linkRewrite H (WaitRing.LinkRewrite.removeLinks st.objects notif.waitHeadCode t.word)
          (H.linksLabelled.removeLinks _ _)
        have hI1 : (WaitRing.removeLinks st.objects notif.waitHeadCode t.word).invExt :=
          (WaitRing.LinkRewrite.removeLinks _ _ _).1 hInv
        refine notificationLabelsAgree.insert (st := { st with
            objects := WaitRing.removeLinks st.objects notif.waitHeadCode t.word }) hI1 H1
          (ntfn_entry hB fun u hu => ?_)
        change SeLe4n.ThreadId.ofLinkCode (WaitRing.removeHead st.objects notif.waitHeadCode t.word)
          = some u at hu
        unfold WaitRing.removeHead at hu
        by_cases h0 : notif.waitHeadCode = 0
        · simp [h0, SeLe4n.ThreadId.ofLinkCode] at hu
        · rw [ite_eq_right_iff.mpr (fun e => absurd e h0)] at hu
          by_cases hn : WaitRing.tcbWordAt st.objects TCB.waitNextCode t.word = t.word
          · simp [hn, SeLe4n.ThreadId.ofLinkCode] at hu
          · rw [ite_eq_right_iff.mpr (fun e => absurd e hn)] at hu
            by_cases ht : t.word = notif.waitHeadCode
            · rw [ite_eq_left_iff.mpr (fun e => absurd ht e)] at hu
              have hw : WaitRing.tcbWordAt st.objects TCB.waitNextCode t.word = tcb.waitNextCode := by
                unfold WaitRing.tcbWordAt
                rw [show WaitRing.keyOf t.word = t.toObjId from rfl, hTo]
              rw [hw] at hu
              exact gate_of_label hG (LinkIn.label hNx hu)
            · rw [ite_eq_right_iff.mpr (fun e => absurd e ht)] at hu
              exact hH u hu
      · exact H
    · exact H
  · exact H

end NtfnLabelsKept

end SeLe4n.Kernel
