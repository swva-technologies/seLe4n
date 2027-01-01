-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.VisibleCaller.CNodeWrites
import SeLe4n.Kernel.IPC.Operations.NotificationBind

/-!
# Binding a notification and minting a reply capability, in two runs

`TCB_BindNotification` and `TCB_UnbindNotification` read and write the thread
and the notification, and `CNode_MintReplyCap` two slots and the reply object:
where the observer sees those objects, the answer and the state after are the
same from any two states it cannot tell apart.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

section NotificationBinding

variable {ctx : LabelingContext} {observer : IfObserver}

/-- The thread a visible slot holds, read in two runs: none in both, or two
that look the same. -/
theorem lowEquivalent_smp.tcbCases {s₁ s₂ : SystemState} {t : SeLe4n.ThreadId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer t.toObjId = true) :
    (s₁.getTcb? t = none ∧ s₂.getTcb? t = none) ∨
      ∃ a b, s₁.getTcb? t = some a ∧ s₂.getTcb? t = some b ∧
        projectKernelObject ctx observer (.tcb a) = projectKernelObject ctx observer (.tcb b) := by
  unfold SystemState.getTcb?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]; exact .inl ⟨rfl, rfl⟩
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp only [KernelObject.objectType, reduceCtorEq] at hT <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨_, _, rfl, rfl, hP⟩

/-- The notification a visible slot holds, read in two runs. -/
theorem lowEquivalent_smp.notificationCases {s₁ s₂ : SystemState} {n : SeLe4n.ObjId}
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hk : objectObservable ctx observer n = true) :
    (s₁.getNotification? n = none ∧ s₂.getNotification? n = none) ∨
      ∃ a b, s₁.getNotification? n = some a ∧ s₂.getNotification? n = some b ∧
        projectKernelObject ctx observer (.notification a) =
          projectKernelObject ctx observer (.notification b) := by
  unfold SystemState.getNotification?
  rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hT, hP⟩
  · rw [h₁, h₂]; exact .inl ⟨rfl, rfl⟩
  · rw [h₁, h₂]
    cases o₁ <;> cases o₂ <;> simp only [KernelObject.objectType, reduceCtorEq] at hT <;>
      first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inr ⟨_, _, rfl, rfl, hP⟩

/-- **`CNode_MintReplyCap` tells a visible caller nothing outside the view.** -/
theorem mintReplyCapWithCdt_answersAlike {src dst : CSpaceAddr}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hS : objectObservable ctx observer src.cnode = true)
    (hD : objectObservable ctx observer dst.cnode = true)
    (hS₁ : slotShown ctx observer s₁ src) (hS₂ : slotShown ctx observer s₂ src)
    (hD₁ : slotShown ctx observer s₁ dst) (hD₂ : slotShown ctx observer s₂ dst) :
    answersAlike ctx observer (stateOf (mintReplyCapWithCdt src dst s₁))
      (stateOf (mintReplyCapWithCdt src dst s₂)) := by
  unfold mintReplyCapWithCdt mintReplyCap
  rcases cspaceLookupSlot_pair hL hS hS₁ hS₂ with ⟨e, e₁, e₂⟩ | ⟨cap, e₁, e₂, -, -, hT⟩
  · rw [e₁, e₂]; exact rfl
  · rw [e₁, e₂]
    dsimp only
    cases hO : cap.target <;> dsimp only <;> try exact rfl
    rename_i target
    rw [hO] at hT
    have hR : (s₁.getReply? (SeLe4n.ReplyId.ofObjId target)).isSome =
        (s₂.getReply? (SeLe4n.ReplyId.ofObjId target)).isSome := by
      have hk : objectObservable ctx observer (SeLe4n.ReplyId.ofObjId target).toObjId = true := hT
      unfold SystemState.getReply?
      rcases hL.slotCases hk with ⟨h₁, h₂⟩ | ⟨o₁, o₂, h₁, h₂, hK, -⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂]
        cases o₁ <;> cases o₂ <;> simp only [KernelObject.objectType, reduceCtorEq] at hK <;> rfl
    cases r₁ : s₁.getReply? (SeLe4n.ReplyId.ofObjId target) <;>
      cases r₂ : s₂.getReply? (SeLe4n.ReplyId.ofObjId target) <;>
      rw [r₁, r₂] at hR <;> first | cases hR | skip
    · exact rfl
    · dsimp only
      rcases cspaceInsertSlot_pair (cap := Capability.of (.replyCap (SeLe4n.ReplyId.ofObjId target))
          (replyCapRightsFrom cap.rights)) hI₁ hI₂ hL hD hD₁ hD₂ with
        ⟨e, i₁, i₂⟩ | ⟨t₁, t₂, i₁, i₂, j₁, j₂, hT'⟩
      · rw [i₁, i₂]; exact rfl
      · rw [i₁, i₂]
        exact lowEquivalent_smp_trans (cdtAddChild_lowEquivalent t₁ src dst .mint j₁)
          (lowEquivalent_smp_trans hT'
            (lowEquivalent_smp_symm (cdtAddChild_lowEquivalent t₂ src dst .mint j₂)))

/-- What a bind asks of the thread and the notification. -/
theorem bindWords_eq {a b : TCB} {x y : Notification}
    (hT : projectKernelObject ctx observer (.tcb a) = projectKernelObject ctx observer (.tcb b))
    (hN : projectKernelObject ctx observer (.notification x) =
      projectKernelObject ctx observer (.notification y)) :
    a.boundNotificationCode = b.boundNotificationCode ∧ x.boundTCBCode = y.boundTCBCode ∧
      x.waitHeadCode = y.waitHeadCode := by
  simp only [projectKernelObject, KernelObject.tcb.injEq, KernelObject.notification.injEq] at hT hN
  exact ⟨(congrArg TCB.boundNotificationCode hT :), (congrArg Notification.boundTCBCode hN :),
    (congrArg Notification.waitHeadCode hN :)⟩

/-- A thread's bound notification written alike in two runs. -/
theorem projectTcb_boundNotification_pair {a b : TCB} (w : UInt32)
    (h : projectKernelObject ctx observer (.tcb a) = projectKernelObject ctx observer (.tcb b)) :
    projectKernelObject ctx observer (.tcb { a with boundNotificationCode := w }) =
      projectKernelObject ctx observer (.tcb { b with boundNotificationCode := w }) := by
  simp only [projectKernelObject, KernelObject.tcb.injEq] at h ⊢
  exact (congrArg (fun t : TCB => { t with boundNotificationCode := w }) h :)

/-- A notification's bound thread written alike in two runs. -/
theorem projectNotification_boundTCB_pair {a b : Notification} (w : UInt32)
    (h : projectKernelObject ctx observer (.notification a) =
      projectKernelObject ctx observer (.notification b)) :
    projectKernelObject ctx observer (.notification { a with boundTCBCode := w }) =
      projectKernelObject ctx observer (.notification { b with boundTCBCode := w }) := by
  simp only [projectKernelObject, KernelObject.notification.injEq] at h ⊢
  exact (congrArg (fun t : Notification => { t with boundTCBCode := w }) h :)

/-- A store over a present object keeps every slot's presence. -/
theorem storeObject_present {s s' : SystemState} {x k : SeLe4n.ObjId} {o : KernelObject}
    (hI : s.objects.invExt) (h : storeObject x o s = .ok ((), s'))
    (hk : (s.objects[k]?).isSome = true) : (s'.objects[k]?).isSome = true := by
  by_cases e : k = x
  · subst e; rw [storeObject_objects_eq _ _ _ _ hI h]; rfl
  · rwa [storeObject_objects_ne _ _ _ _ _ e hI h]

/-- A store always answers. -/
theorem storeObject_ok_exists (x : SeLe4n.ObjId) (o : KernelObject) (s : SystemState) :
    ∃ u, storeObject x o s = .ok ((), u) := ⟨_, rfl⟩

/-- **`TCB_BindNotification` tells a visible caller nothing outside the
view.** -/
theorem bindNotificationChecked_answersAlike {n : SeLe4n.ObjId} {t : SeLe4n.ThreadId}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hN : objectObservable ctx observer n = true)
    (hT : objectObservable ctx observer t.toObjId = true) :
    answersAlike ctx observer (stateOf (bindNotificationChecked ctx n t s₁))
      (stateOf (bindNotificationChecked ctx n t s₂)) := by
  unfold bindNotificationChecked bindNotification
  split
  · rcases hL.notificationCases hN with ⟨n₁, n₂⟩ | ⟨x, y, n₁, n₂, hNP⟩
    · rw [n₁, n₂]
      have hP : (s₁.getObject? n).isSome = (s₂.getObject? n).isSome := by
        unfold SystemState.getObject?
        rcases hL.slotCases hN with ⟨h₁, h₂⟩ | ⟨_, _, h₁, h₂, -, -⟩ <;> rw [h₁, h₂] <;> rfl
      dsimp only
      rw [hP]
      split <;> exact rfl
    · rw [n₁, n₂]
      dsimp only
      by_cases hr : t.isReserved = true
      · have hl : ∀ s, lookupTcb s t = none := fun s => by unfold lookupTcb; simp [hr]
        rw [hl, hl]; exact rfl
      · have hl : ∀ s : SystemState, lookupTcb s t = s.getTcb? t := fun s => by
          unfold lookupTcb; simp [hr]
        rw [hl, hl]
        rcases hL.tcbCases hT with ⟨t₁, t₂⟩ | ⟨a, b, t₁, t₂, hTP⟩
        · rw [t₁, t₂]; exact rfl
        · obtain ⟨w₁, w₂, w₃⟩ := bindWords_eq hTP hNP
          have hB : x.boundTCB = y.boundTCB := by unfold Notification.boundTCB; rw [w₂]
          have hA : a.boundNotification = b.boundNotification := by
            unfold TCB.boundNotification; rw [w₁]
          have hG : (n.word == 0 || x.boundTCB.isSome || a.boundNotification.isSome ||
              x.waitHeadCode != 0) = (n.word == 0 || y.boundTCB.isSome ||
              b.boundNotification.isSome || y.waitHeadCode != 0) := by rw [hB, hA, w₃]
          rw [t₁, t₂]
          dsimp only
          rw [hG]
          split
          · exact rfl
          · have o₁ := (SystemState.getNotification?_eq_some_iff _ _ _).mp n₁
            have o₂ := (SystemState.getNotification?_eq_some_iff _ _ _).mp n₂
            have p₁ := (SystemState.getTcb?_eq_some_iff _ _ _).mp t₁
            have p₂ := (SystemState.getTcb?_eq_some_iff _ _ _).mp t₂
            have q₁ : (s₁.objects[t.toObjId]?).isSome = true := by rw [p₁]; rfl
            have q₂ : (s₂.objects[t.toObjId]?).isSome = true := by rw [p₂]; rfl
            have hNW := projectNotification_boundTCB_pair (SeLe4n.ThreadId.linkCode (some t)) hNP
            have hTW := projectTcb_boundNotification_pair n.word hTP
            obtain ⟨u₁, hu₁⟩ := storeObject_ok_exists n
              (.notification { x with boundTCBCode := SeLe4n.ThreadId.linkCode (some t) }) s₁
            obtain ⟨u₂, hu₂⟩ := storeObject_ok_exists n
              (.notification { y with boundTCBCode := SeLe4n.ThreadId.linkCode (some t) }) s₂
            have hU : lowEquivalent_smp ctx observer u₁ u₂ :=
              storeObject_lowEquivalent_pair (by rw [o₁]; rfl) (by rw [o₂]; rfl) (fun _ => hNW)
                hI₁ hI₂ hL hu₁ hu₂
            have j₁ := storeObject_preserves_objects_invExt _ _ _ _ hI₁ hu₁
            have j₂ := storeObject_preserves_objects_invExt _ _ _ _ hI₂ hu₂
            have r₁ := storeObject_present hI₁ hu₁ q₁
            have r₂ := storeObject_present hI₂ hu₂ q₂
            rw [hu₁, hu₂]
            dsimp only
            obtain ⟨v₁, hv₁⟩ := storeObject_ok_exists t.toObjId
              (.tcb { a with boundNotificationCode := n.word }) u₁
            obtain ⟨v₂, hv₂⟩ := storeObject_ok_exists t.toObjId
              (.tcb { b with boundNotificationCode := n.word }) u₂
            rw [hv₁, hv₂]
            exact storeObject_lowEquivalent_pair r₁ r₂ (fun _ => hTW) j₁ j₂ hU hv₁ hv₂
  · exact rfl

/-- **`TCB_UnbindNotification` tells a visible caller nothing outside the
view**, where the bound notification is one the observer sees. -/
theorem unbindNotification_answersAlike {t : SeLe4n.ThreadId}
    {s₁ s₂ : SystemState} (hI₁ : s₁.objects.invExt) (hI₂ : s₂.objects.invExt)
    (hL : lowEquivalent_smp ctx observer s₁ s₂)
    (hT : objectObservable ctx observer t.toObjId = true)
    (hN : ∀ tcb n, s₁.getTcb? t = some tcb → tcb.boundNotification = some n →
      objectObservable ctx observer n = true) :
    answersAlike ctx observer (stateOf (unbindNotification t s₁))
      (stateOf (unbindNotification t s₂)) := by
  unfold unbindNotification
  by_cases hr : t.isReserved = true
  · have hl : ∀ s, lookupTcb s t = none := fun s => by unfold lookupTcb; simp [hr]
    rw [hl, hl]; exact rfl
  · have hl : ∀ s : SystemState, lookupTcb s t = s.getTcb? t := fun s => by
      unfold lookupTcb; simp [hr]
    rw [hl, hl]
    rcases hL.tcbCases hT with ⟨t₁, t₂⟩ | ⟨a, b, t₁, t₂, hTP⟩
    · rw [t₁, t₂]; exact rfl
    · have hA : a.boundNotification = b.boundNotification := by
        have e := hTP
        simp only [projectKernelObject, KernelObject.tcb.injEq] at e
        have e' := (congrArg TCB.boundNotificationCode e :)
        unfold TCB.boundNotification
        dsimp only at e'
        rw [e']
      have p₁ := (SystemState.getTcb?_eq_some_iff _ _ _).mp t₁
      have p₂ := (SystemState.getTcb?_eq_some_iff _ _ _).mp t₂
      have hN' := hN a
      rw [hA] at hN'
      rw [t₁, t₂]
      dsimp only
      rw [hA]
      cases hB : b.boundNotification with
      | none => exact rfl
      | some n =>
        have hNo := hN' n t₁ hB
        have hTW := projectTcb_boundNotification_pair 0 hTP
        obtain ⟨u₁, hu₁⟩ := storeObject_ok_exists t.toObjId
          (.tcb { a with boundNotificationCode := 0 }) s₁
        obtain ⟨u₂, hu₂⟩ := storeObject_ok_exists t.toObjId
          (.tcb { b with boundNotificationCode := 0 }) s₂
        have hU : lowEquivalent_smp ctx observer u₁ u₂ :=
          storeObject_lowEquivalent_pair (by rw [p₁]; rfl) (by rw [p₂]; rfl) (fun _ => hTW)
            hI₁ hI₂ hL hu₁ hu₂
        have j₁ := storeObject_preserves_objects_invExt _ _ _ _ hI₁ hu₁
        have j₂ := storeObject_preserves_objects_invExt _ _ _ _ hI₂ hu₂
        dsimp only
        rw [hu₁, hu₂]
        dsimp only
        rcases hU.notificationCases hNo with ⟨n₁, n₂⟩ | ⟨x, y, n₁, n₂, hNP⟩
        · rw [n₁, n₂]; exact hU
        · rw [n₁, n₂]
          have o₁ := (SystemState.getNotification?_eq_some_iff _ _ _).mp n₁
          have o₂ := (SystemState.getNotification?_eq_some_iff _ _ _).mp n₂
          have hNW := projectNotification_boundTCB_pair 0 hNP
          obtain ⟨v₁, hv₁⟩ := storeObject_ok_exists n (.notification { x with boundTCBCode := 0 }) u₁
          obtain ⟨v₂, hv₂⟩ := storeObject_ok_exists n (.notification { y with boundTCBCode := 0 }) u₂
          dsimp only
          rw [hv₁, hv₂]
          exact storeObject_lowEquivalent_pair (by rw [o₁]; rfl) (by rw [o₂]; rfl) (fun _ => hNW)
            j₁ j₂ hU hv₁ hv₂

end NotificationBinding

end SeLe4n.Kernel
