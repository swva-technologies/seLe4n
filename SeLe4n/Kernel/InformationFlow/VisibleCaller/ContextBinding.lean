-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.NotificationBinding
import SeLe4n.Kernel.InformationFlow.VisibleCaller.ObjectReads
import SeLe4n.Kernel.RefusalReads.Thread

/-!
# The scheduling context's binds, for a caller the observer sees

`SchedContext_Bind` on a thread and on a notification, and
`SchedContext_UnbindObject` on a notification.  A context's links carry their
holder's label (`bindingLabelsEqual`) and agree in both directions
(`notificationLinksAgree`), so a visible context's are visible, though the view
erases the context's end of the notification link.

The bind reads the clock, which the view leaves out: two runs are taken at the
same time.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section ContextBinding

variable {ctx : LabelingContext} {observer : IfObserver}

/-- **A visible context**, read in two runs: none in both, or one in each that
project the same. -/
theorem lowEquivalent_smp.contextCases {s₁ s₂ : SystemState} {s : SeLe4n.SchedContextId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer s.toObjId = true) :
    (s₁.getSchedContext? s = none ∧ s₂.getSchedContext? s = none) ∨
      ∃ x y, s₁.getSchedContext? s = some x ∧ s₂.getSchedContext? s = some y ∧
        projectKernelObject ctx observer (.schedContext x) =
          projectKernelObject ctx observer (.schedContext y) := by
  unfold SystemState.getSchedContext?
  rcases hL.slotCases hS with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]; exact .inl ⟨rfl, rfl⟩
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp [KernelObject.objectType] at hT <;>
      first
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr ⟨_, _, rfl, rfl, hP⟩

/-- **A visible context's bound thread** is the same in both runs: it has the
context's label, so its word is shown. -/
theorem boundThread_pair {s₁ s₂ : SystemState} {s : SeLe4n.SchedContextId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer s.toObjId = true)
    (hB₁ : bindingLabelsEqual ctx s₁) (hB₂ : bindingLabelsEqual ctx s₂) :
    (s₁.getSchedContext? s).map (·.boundThread) = (s₂.getSchedContext? s).map (·.boundThread) := by
  have shown : ∀ {st : SystemState} {x : SchedContext}, bindingLabelsEqual ctx st →
      st.objects[s.toObjId]? = some (.schedContext x) → x.boundThreadCode ≠ 0 →
      threadWordShown ctx observer x.boundThreadCode = true := by
    intro st x hB h hne
    have e := hB.2.1 _ x ⟨x.boundThreadCode⟩ h (by simp [SeLe4n.ThreadId.linkIs, hne])
    rw [show x.boundThreadCode = (SeLe4n.ThreadId.mk x.boundThreadCode).word from rfl,
      threadWordShown_word _ _ _ hne]
    unfold threadObservable; rw [e]; exact hS
  rcases hL.contextCases hS with ⟨h₁, h₂⟩ | ⟨x, y, h₁, h₂, hP⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    have e := shownWord_eq (sc_boundWord_of_project hP)
      (shown hB₁ ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp h₁))
      (shown hB₂ ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp h₂))
    show some x.boundThread = some y.boundThread
    unfold SchedContext.boundThread; rw [e]

/-- **`SchedContext_Bind` on a thread tells a visible caller nothing outside
the view.** -/
theorem schedContextBind_answersAlike {vS : SeLe4n.ValidObjId} {vT : SeLe4n.ValidThreadId}
    {s₁ s₂ : SystemState} (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hR₁ : s₁.runQueueRefined) (hR₂ : s₂.runQueueRefined)
    (hB₁ : bindingLabelsEqual ctx s₁) (hB₂ : bindingLabelsEqual ctx s₂)
    (hτ : s₁.machine.timer = s₂.machine.timer)
    (hS : objectObservable ctx observer vS.val = true)
    (hT : threadObservable ctx observer vT.val = true)
    (hTo : objectObservable ctx observer vT.val.toObjId = true) :
    answersAlike ctx observer (stateOf (SchedContextOps.schedContextBind vS vT s₁))
      (stateOf (SchedContextOps.schedContextBind vS vT s₂)) := by
  have hA := schedContextDonateAdmitted_pair vS vT hL hB₁ hB₂ hS hT hTo
  cases h₁ : SchedContextOps.schedContextDonateAdmitted s₁ vS vT with
  | true =>
    have h₂ := hA.symm.trans h₁
    rw [SchedContextOps.schedContextBind_of_admitted _ _ _ h₁,
      SchedContextOps.schedContextBind_of_admitted _ _ _ h₂]
    exact schedContextBindPerform_lowEquivalent_pair vS vT hL hI₁ hI₂ hR₁ hR₂ hτ hS hT hTo h₁ h₂
  | false =>
    rw [schedContextBind_of_refused h₁, schedContextBind_of_refused (hA.symm.trans h₁)]
    show schedContextBindRefusal s₁ vS vT = schedContextBindRefusal s₂ vS vT
    have hW := boundThread_pair (s := SeLe4n.SchedContextId.ofObjId vS.val) hL hS hB₁ hB₂
    have hTc := getTcb?_isSome_pair vT.val hL hTo
    unfold schedContextBindRefusal
    rcases hL.contextCases (s := SeLe4n.SchedContextId.ofObjId vS.val) hS with
      ⟨g₁, g₂⟩ | ⟨x, y, g₁, g₂, -⟩
    · rw [SystemState.getSchedContextWitnessed?_eq_none g₁,
        SystemState.getSchedContextWitnessed?_eq_none g₂]
    · rw [g₁, g₂] at hW
      have e : x.boundThread = y.boundThread := Option.some.inj hW
      rw [SystemState.getSchedContextWitnessed?_eq_some g₁,
        SystemState.getSchedContextWitnessed?_eq_some g₂]
      dsimp only
      rw [e]
      split
      · rfl
      · cases t₁ : s₁.getTcb? vT.val <;> cases t₂ : s₂.getTcb? vT.val <;>
          simp [t₁, t₂] at hTc ⊢

/-- A slot modified in place keeps the other slots and maps its own. -/
theorem modifyObject_objects (st : SystemState) (x k : SeLe4n.ObjId)
    (f : KernelObject → KernelObject) :
    (st.modifyObject x f).objects[k]? =
      if x = k then st.objects[k]?.map f else st.objects[k]? := by
  show (st.objects.modify x f)[k]? = _
  cases h : st.objects[x]? with
  | none =>
    rw [ObjectStore.modify_of_getElem?_none h]
    split
    · rename_i e; rw [← e, h]; rfl
    · rfl
  | some o =>
    rw [ObjectStore.modify_of_getElem? h, ObjectStore.getElem?_insert']
    by_cases e : x = k
    · subst e; simp [h]
    · simp [e]

/-- **One slot modified in two runs** by a function that keeps two objects
projecting the same. -/
theorem modifyObject_lowEquivalent_pair {s₁ s₂ : SystemState} (x : SeLe4n.ObjId)
    (f : KernelObject → KernelObject)
    (hf : ∀ a b, projectKernelObject ctx observer a = projectKernelObject ctx observer b →
      projectKernelObject ctx observer (f a) = projectKernelObject ctx observer (f b))
    (hL : lowEquivalent_smp ctx observer s₁ s₂) :
    lowEquivalent_smp ctx observer (s₁.modifyObject x f) (s₂.modifyObject x f) := by
  refine lowEquivalent_smp_pair_of_storeAndQueueWrite hL (storeAndQueueWrite.of_objects rfl)
    (storeAndQueueWrite.of_objects rfl) ?_ (fun c => hL.runnable c)
  funext k
  have hk := congrFun hL.objects k
  unfold projectObjects SystemState.getObject? at hk ⊢
  split
  · rename_i hO
    simp only [hO, ite_true] at hk
    rw [modifyObject_objects, modifyObject_objects]
    split
    · cases h₁ : s₁.objects[k]? with
      | none =>
        cases h₂ : s₂.objects[k]? with
        | none => rfl
        | some b => rw [h₁, h₂] at hk; exact absurd hk (by simp)
      | some a =>
        cases h₂ : s₂.objects[k]? with
        | none => rw [h₁, h₂] at hk; exact absurd hk (by simp)
        | some b => rw [h₁, h₂] at hk; exact congrArg some (hf a b (Option.some.inj hk))
    · exact hk
  · rfl

/-- **A visible context's notification link** is the same in both runs, though
the view erases it: the notification it names has the context's label, and
names the context back. -/
theorem notificationCode_pair {s₁ s₂ : SystemState} {s : SeLe4n.SchedContextId}
    {x y : SchedContext} (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer s.toObjId = true)
    (hB₁ : bindingLabelsEqual ctx s₁) (hB₂ : bindingLabelsEqual ctx s₂)
    (hN₁ : notificationLinksAgree s₁) (hN₂ : notificationLinksAgree s₂)
    (h₁ : s₁.objects[s.toObjId]? = some (.schedContext x))
    (h₂ : s₂.objects[s.toObjId]? = some (.schedContext y)) :
    x.notificationCode = y.notificationCode := by
  have key : ∀ {a b : SystemState} {x y : SchedContext}, lowEquivalent_smp ctx observer a b →
      bindingLabelsEqual ctx a → notificationLinksAgree a → notificationLinksAgree b →
      a.objects[s.toObjId]? = some (.schedContext x) →
      b.objects[s.toObjId]? = some (.schedContext y) →
      x.notificationCode ≠ 0 → y.notificationCode = x.notificationCode := by
    intro a b x y hL hB hA hA' hx hy hne
    have e := (hA ⟨x.notificationCode⟩ s.toObjId).mpr (by
      rw [hx]; simp [objNotificationLinkCodes, SeLe4n.ObjId.ofLinkCode, SeLe4n.ObjId.optCode, hne])
    cases hm : a.objects[(⟨x.notificationCode⟩ : SeLe4n.ObjId)]? with
    | none => rw [hm] at e; simp [objNotificationLinkCodes] at e
    | some o =>
      cases o with
      | notification m =>
        rw [hm] at e
        have l : SeLe4n.SchedContextId.linkIs m.schedContextCode s = true :=
          (SeLe4n.SchedContextId.optCode_ofLinkCode_eq_succ_iff _ _).mp e
        have hV : objectObservable ctx observer ⟨x.notificationCode⟩ = true := by
          have q := hB.2.2.1 _ m s hm l
          unfold objectObservable; rw [q]; exact hS
        obtain ⟨w, w0⟩ := (SeLe4n.SchedContextId.linkIs_iff _ _).mp l
        rcases hL.notificationCases hV with ⟨n₁, -⟩ | ⟨p, q, n₁, n₂, hP⟩
        · rw [(SystemState.getNotification?_eq_some_iff _ _ _).mpr hm] at n₁; cases n₁
        · rw [(SystemState.getNotification?_eq_some_iff _ _ _).mpr hm] at n₁; cases n₁
          have hW := ntfn_word_of_project hP
          have hs : scWordShown ctx observer m.schedContextCode = true := by
            rw [w, scWordShown_word _ _ _ (w ▸ w0)]; exact hS
          rw [ite_eq_left hs] at hW
          have hq : q.schedContextCode = m.schedContextCode := by
            split at hW
            · exact hW.symm
            · exact absurd hW w0
          have b := (hA' ⟨x.notificationCode⟩ s.toObjId).mp (by
            rw [(SystemState.getNotification?_eq_some_iff _ _ _).mp n₂]
            show SeLe4n.SchedContextId.optCode (SeLe4n.SchedContextId.ofLinkCode q.schedContextCode) = _
            rw [hq]; exact e)
          rw [hy] at b
          have b' : SeLe4n.ObjId.optCode (SeLe4n.ObjId.ofLinkCode y.notificationCode) =
            (SeLe4n.ObjId.mk x.notificationCode).val + 1 := b
          unfold SeLe4n.ObjId.ofLinkCode at b'
          split at b'
          · simp at b'
          · have v := Nat.succ.inj b'
            exact UInt32.toNat_inj.mp v
      | _ => rw [hm] at e; simp [objNotificationLinkCodes] at e
  by_cases hx : x.notificationCode = 0
  · by_cases hy : y.notificationCode = 0
    · rw [hx, hy]
    · exact key (lowEquivalent_smp_symm hL) hB₂ hN₂ hN₁ h₂ h₁ hy
  · exact (key hL hB₁ hN₁ hN₂ h₁ h₂ hx).symm

/-- **The notification's context word rewritten in two runs**, to the same
word. -/
theorem notificationContextWrite_lowEquivalent_pair {s₁ s₂ : SystemState} (n : SeLe4n.ObjId)
    (w : UInt32) (hL : lowEquivalent_smp ctx observer s₁ s₂) :
    lowEquivalent_smp ctx observer (s₁.modifyObject n (mapNotificationSchedContext w))
      (s₂.modifyObject n (mapNotificationSchedContext w)) := by
  refine modifyObject_lowEquivalent_pair n _ (fun a b h => ?_) hL
  have hT := congrArg KernelObject.objectType h
  rw [projectKernelObject_objectType, projectKernelObject_objectType] at hT
  cases a <;> cases b <;> simp [KernelObject.objectType] at hT <;>
    simp only [mapNotificationSchedContext] <;> try exact h
  rename_i x y
  simp only [projectKernelObject, KernelObject.notification.injEq] at h ⊢
  exact (congrArg (fun m : Notification => { m with
    schedContextCode := if scWordShown ctx observer w then w else 0 }) h :)

/-- The context's erased notification word rewritten in two runs. -/
theorem contextNotificationWrite_lowEquivalent_pair {s₁ s₂ : SystemState}
    (s : SeLe4n.SchedContextId) (w : UInt32)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂) :
    lowEquivalent_smp ctx observer
      (s₁.updateSchedContext s fun c => { c with notificationCode := w })
      (s₂.updateSchedContext s fun c => { c with notificationCode := w }) :=
  updateSchedContext_lowEquivalent_pair s _ hI₁ hI₂ (fun _ _ h => h) hL

/-- **A visible notification's context word** is the same in both runs. -/
theorem notificationContextWord_pair {s₁ s₂ : SystemState} {n : SeLe4n.ObjId} {x y : Notification}
    (hN : objectObservable ctx observer n = true)
    (hB₁ : bindingLabelsEqual ctx s₁) (hB₂ : bindingLabelsEqual ctx s₂)
    (h₁ : s₁.getNotification? n = some x) (h₂ : s₂.getNotification? n = some y)
    (hP : projectKernelObject ctx observer (.notification x) =
      projectKernelObject ctx observer (.notification y)) :
    x.schedContextCode = y.schedContextCode := by
  have shown : ∀ {st : SystemState} {z : Notification}, bindingLabelsEqual ctx st →
      st.getNotification? n = some z → z.schedContextCode ≠ 0 →
      scWordShown ctx observer z.schedContextCode = true := by
    intro st z hB h hne
    have e := hB.2.2.1 _ z ⟨z.schedContextCode⟩
      ((SystemState.getNotification?_eq_some_iff _ _ _).mp h)
      ((SeLe4n.SchedContextId.linkIs_iff _ _).mpr ⟨rfl, hne⟩)
    rw [show z.schedContextCode = (SeLe4n.SchedContextId.mk z.schedContextCode).word from rfl,
      scWordShown_word _ _ _ hne]
    unfold objectObservable; rw [← e]; exact hN
  exact shownWord_eq (ntfn_word_of_project hP) (shown hB₁ h₁) (shown hB₂ h₂)

/-- **`SchedContext_Bind` on a notification tells a visible caller nothing
outside the view.** -/
theorem schedContextBindNotification_answersAlike {vS : SeLe4n.ValidObjId} {n : SeLe4n.ObjId}
    {s₁ s₂ : SystemState} (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hB₁ : bindingLabelsEqual ctx s₁) (hB₂ : bindingLabelsEqual ctx s₂)
    (hA₁ : notificationLinksAgree s₁) (hA₂ : notificationLinksAgree s₂)
    (hS : objectObservable ctx observer vS.val = true)
    (hN : objectObservable ctx observer n = true) :
    answersAlike ctx observer (stateOf (schedContextBindNotification vS n s₁))
      (stateOf (schedContextBindNotification vS n s₂)) := by
  unfold schedContextBindNotification
  rcases hL.contextCases (s := SeLe4n.SchedContextId.ofObjId vS.val) hS with
    ⟨g₁, g₂⟩ | ⟨x, y, g₁, g₂, -⟩
  · rw [g₁, g₂]; exact rfl
  · rw [g₁, g₂]
    dsimp only
    rw [notificationCode_pair (s := SeLe4n.SchedContextId.ofObjId vS.val) hL hS hB₁ hB₂ hA₁ hA₂
      ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp g₁)
      ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp g₂)]
    split
    · exact rfl
    · rcases hL.notificationCases hN with ⟨n₁, n₂⟩ | ⟨p, q, n₁, n₂, hP⟩
      · rw [n₁, n₂]; exact rfl
      · rw [n₁, n₂]
        dsimp only
        rw [notificationContextWord_pair hN hB₁ hB₂ n₁ n₂ hP]
        split
        · exact rfl
        · exact notificationContextWrite_lowEquivalent_pair n _
            (contextNotificationWrite_lowEquivalent_pair _ _ hI₁ hI₂ hL)

/-- **`SchedContext_UnbindObject` on a notification tells a visible caller
nothing outside the view.** -/
theorem schedContextUnbindNotificationObject_answersAlike {vS : SeLe4n.ValidObjId}
    {n : SeLe4n.ObjId} {s₁ s₂ : SystemState} (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hB₁ : bindingLabelsEqual ctx s₁) (hB₂ : bindingLabelsEqual ctx s₂)
    (hA₁ : notificationLinksAgree s₁) (hA₂ : notificationLinksAgree s₂)
    (hS : objectObservable ctx observer vS.val = true)
    (hN : objectObservable ctx observer n = true) :
    answersAlike ctx observer
      (stateOf (SchedContextOps.schedContextUnbindNotificationObject vS n s₁))
      (stateOf (SchedContextOps.schedContextUnbindNotificationObject vS n s₂)) := by
  unfold SchedContextOps.schedContextUnbindNotificationObject
  rcases hL.contextCases (s := SeLe4n.SchedContextId.ofObjId vS.val) hS with
    ⟨g₁, g₂⟩ | ⟨x, y, g₁, g₂, -⟩
  · rw [g₁, g₂]; exact rfl
  · have hC := notificationCode_pair (s := SeLe4n.SchedContextId.ofObjId vS.val) hL hS hB₁ hB₂
      hA₁ hA₂ ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp g₁)
      ((SystemState.getSchedContext?_eq_some_iff _ _ _).mp g₂)
    unfold unbindSchedContextNotification
    rw [g₁, g₂]
    dsimp only
    rw [hC]
    split
    · rename_i hl
      have hn : n = ⟨y.notificationCode⟩ := by
        unfold SeLe4n.ObjId.linkIs at hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hl
        cases n; rw [hl.2]
      have hV : objectObservable ctx observer ⟨y.notificationCode⟩ = true := hn ▸ hN
      have hNm : notificationNamesSchedContext s₁ ⟨y.notificationCode⟩
          (SeLe4n.SchedContextId.ofObjId vS.val) =
          notificationNamesSchedContext s₂ ⟨y.notificationCode⟩
            (SeLe4n.SchedContextId.ofObjId vS.val) := by
        unfold notificationNamesSchedContext
        rcases hL.notificationCases hV with ⟨n₁, n₂⟩ | ⟨p, q, n₁, n₂, hP⟩
        · rw [n₁, n₂]
        · rw [n₁, n₂]; dsimp only; rw [notificationContextWord_pair hV hB₁ hB₂ n₁ n₂ hP]
      have hU := contextNotificationWrite_lowEquivalent_pair
        (SeLe4n.SchedContextId.ofObjId vS.val) 0 hI₁ hI₂ hL
      show lowEquivalent_smp ctx observer _ _
      rw [hNm]
      split
      · exact hL
      · split
        · exact notificationContextWrite_lowEquivalent_pair _ _ hU
        · exact hU
    · exact rfl

end ContextBinding

end SeLe4n.Kernel
