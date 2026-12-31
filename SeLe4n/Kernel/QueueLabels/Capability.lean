-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.QueueLabels.SchedulingFrames
import SeLe4n.Kernel.KernelRecords.Dispatch

/-! # The capability-only arms keep the endpoint waiters

WS-SX SX11.2 (D38).  The arms the capability table routes write capabilities,
address spaces, contexts and thread records, and none of them blocks a thread
on an endpoint.  Most are records' frames (`QueueLabelsFrame.of_frame`);
the rest write objects that are no thread (a VSpace root, a page table, an
untyped, a CNode), store a fresh thread `.ready` in IPC (the carve), or retire
objects (the delete chain), and every thread after each of them was the same
thread before it (`EndpointWaitersShrink.of_tcb_back`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace EndpointWaitersShrink

/-- **A step after which every thread is one it was before.** -/
theorem of_tcb_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (t : TCB), st'.objects[k]? = some (.tcb t) →
      st.objects[k]? = some (.tcb t)) : EndpointWaitersShrink st st' := fun _ t' _ hT hW =>
  ⟨t', (SystemState.getTcb?_eq_some_iff _ _ _).mpr
    (h _ _ ((SystemState.getTcb?_eq_some_iff _ _ _).mp hT)), hW⟩

/-- A write of VSpace roots and page-table entries alone. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st') :
    EndpointWaitersShrink st st' :=
  of_tcb_back fun k t hT => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨_, _, -, hr', -⟩
    · rw [← e]; exact hT
    · rw [hr'] at hT; cases hT
    · rw [hr'] at hT; cases hT

/-- WS-SX SX53.2 part 8: a write of VSpace roots and ASID pools alone. -/
theorem of_addressSpaceOnlyWrite {st st' : SystemState} (h : addressSpaceOnlyWrite st st') :
    EndpointWaitersShrink st st' :=
  of_tcb_back fun k t hT => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨-, p', hp'⟩
    · rw [← e]; exact hT
    · rw [hr'] at hT; cases hT
    · rw [hp'] at hT; cases hT

end EndpointWaitersShrink

namespace NtfnLabelsKept

/-- **A step after which every thread and every notification is one it was
before.** -/
theorem of_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o →
      (∃ t, o = .tcb t) ∨ (∃ n, o = .notification n) ∨ (∃ e, o = .endpoint e) →
      st.objects[k]? = some o) :
    NtfnLabelsKept st st' := fun _ H k o hO => by
  cases o with
  | tcb t => exact H k _ (h k _ hO (.inl ⟨t, rfl⟩))
  | notification n => exact H k _ (h k _ hO (.inr (.inl ⟨n, rfl⟩)))
  | endpoint e => exact H k _ (h k _ hO (.inr (.inr ⟨e, rfl⟩)))
  | _ => trivial

/-- A write of VSpace roots and page-table entries alone. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st') :
    NtfnLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨_, _, -, hr', -⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- WS-SX SX53.2 part 8: a write of VSpace roots and ASID pools alone. -/
theorem of_addressSpaceOnlyWrite {st st' : SystemState} (h : addressSpaceOnlyWrite st st') :
    NtfnLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨-, p', hp'⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hp'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- **A store of an object whose share holds under every labelling.** -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : SeLe4n.Model.storeObject k o st = .ok ((), st'))
    (hNo : ∀ ctx, notificationEntryLabelsAgree ctx k o) : NtfnLabelsKept st st' :=
  fun ctx H => notificationLabelsAgree.storeObject hInv h H (hNo ctx)

/-- **The unbind** clears the thread's binding and the notification's bound
thread: no share asks anything of either field once it is empty. -/
theorem unbindNotification {st st' : SystemState} {tcbId : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.unbindNotification tcbId st = .ok ((), st')) :
    NtfnLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.unbindNotification at h
  split at h
  · cases h
  · rename_i tcb hT
    split at h
    · cases h
    · rename_i nid hBound
      split at h
      · cases h
      · rename_i st1 hStore1
        have K1 := storeObject_tcb hInv (lookupTcb_some_objects st tcbId tcb hT) hStore1
          (TcbNtfnKept.of_fields rfl rfl rfl)
        have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1
        split at h
        · rename_i ntfn hN1
          split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            have hO := (SystemState.getNotification?_eq_some_iff _ nid ntfn).mp hN1
            exact K1.trans fun ctx H => notificationLabelsAgree.storeObject hInv1 hStore2 H
              ⟨fun _ hb => by simp [Notification.boundTCB] at hb, (H nid _ hO).2⟩
        · cases h; exact K1

end NtfnLabelsKept

/-- **The bind**, admitted by the two-way gate between the notification and the
thread, writes a bound thread of the notification's label. -/
theorem notificationLabelsAgree.bindNotification {ctx : LabelingContext} {st st' : SystemState}
    {nid : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (hG : notificationFlowGate ctx nid tcbId = true)
    (h : _root_.SeLe4n.Kernel.bindNotification nid tcbId st = .ok ((), st'))
    (H : notificationLabelsAgree ctx st) : notificationLabelsAgree ctx st' := by
  unfold _root_.SeLe4n.Kernel.bindNotification at h
  split at h
  · rename_i ntfn hN
    split at h
    · cases h
    · rename_i tcb hT
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st1 hStore1
          split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            have hNraw := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
            have hTraw := lookupTcb_some_objects st tcbId tcb hT
            have hNeIds : tcbId.toObjId ≠ nid := by
              intro hEq
              rw [hEq, hNraw] at hTraw
              exact absurd (Option.some.inj hTraw) (fun hx => KernelObject.noConfusion hx)
            have H1 := notificationLabelsAgree.storeObject hInv hStore1 H
              ⟨fun t hb => by
                  have e := (SeLe4n.ThreadId.ofLinkCode_eq_some_iff _ _).mp hb
                  simp only [SeLe4n.ThreadId.linkCode] at e
                  rw [SeLe4n.ThreadId.eq_of_linkIs_word e]; exact hG,
                (H nid _ hNraw).2⟩
            have hPre1 : st1.objects[tcbId.toObjId]? = some (.tcb tcb) := by
              rw [storeObject_objects_ne st _ nid tcbId.toObjId _ hNeIds hInv hStore1]
              exact hTraw
            exact NtfnLabelsKept.storeObject_tcb
              (storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1) hPre1 hStore2
              (TcbNtfnKept.of_fields rfl rfl rfl) ctx H1
  · split at h <;> cases h

namespace EndpointQueueLabelsKept

/-- **A step after which every thread and every endpoint is one it was
before.** -/
theorem of_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (o : KernelObject), st'.objects[k]? = some o →
      (∃ t, o = .tcb t) ∨ (∃ e, o = .endpoint e) → st.objects[k]? = some o) :
    EndpointQueueLabelsKept st st' := fun _ H k o hO => by
  cases o with
  | tcb t => exact H k _ (h k _ hO (.inl ⟨t, rfl⟩))
  | endpoint e => exact H k _ (h k _ hO (.inr ⟨e, rfl⟩))
  | _ => trivial

/-- A write of VSpace roots and page-table entries alone. -/
theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st') :
    EndpointQueueLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨_, _, -, hr', -⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- WS-SX SX53.2 part 8: a write of VSpace roots and ASID pools alone. -/
theorem of_addressSpaceOnlyWrite {st st' : SystemState} (h : addressSpaceOnlyWrite st st') :
    EndpointQueueLabelsKept st st' :=
  of_back fun k o hO hK => by
    rcases h k with e | ⟨-, r', hr'⟩ | ⟨-, p', hp'⟩
    · rw [← e]; exact hO
    · rw [hr'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · rw [hp'] at hO; cases hO; rcases hK with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e

/-- A write of VSpace roots and page-table entries alone, under labelled links. -/
theorem _root_.SeLe4n.Kernel.EndpointHeadLabelsKept.of_vspaceObjectOnlyWrite {st st' : SystemState}
    (h : vspaceObjectOnlyWrite st st') : EndpointHeadLabelsKept st st' :=
  EndpointQueueLabelsKept.linked (EndpointQueueLabelsKept.of_vspaceObjectOnlyWrite h)

/-- **The unbind** writes a binding code and a notification. -/
theorem unbindNotification {st st' : SystemState} {tcbId : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.unbindNotification tcbId st = .ok ((), st')) :
    EndpointQueueLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.unbindNotification at h
  split at h
  · cases h
  · rename_i tcb hT
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i st1 hStore1
        have K1 := storeObject_tcb hInv hStore1
        have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1
        split at h
        · split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            exact K1.trans (storeObject hInv1 hStore2 fun _ _ => trivial)
        · cases h; exact K1

/-- **The bind** writes a notification and a binding code. -/
theorem bindNotification {st st' : SystemState} {nid : SeLe4n.ObjId} {tcbId : SeLe4n.ThreadId}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.bindNotification nid tcbId st = .ok ((), st')) :
    EndpointQueueLabelsKept st st' := by
  unfold _root_.SeLe4n.Kernel.bindNotification at h
  split at h
  · rename_i ntfn hN
    split at h
    · cases h
    · rename_i tcb hT
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i st1 hStore1
          split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            have hNraw := (SystemState.getNotification?_eq_some_iff st nid ntfn).mp hN
            have hTraw := lookupTcb_some_objects st tcbId tcb hT
            have hNeIds : tcbId.toObjId ≠ nid := by
              intro hEq
              rw [hEq, hNraw] at hTraw
              exact absurd (Option.some.inj hTraw) (fun hx => KernelObject.noConfusion hx)
            have hPre1 : st1.objects[tcbId.toObjId]? = some (.tcb tcb) := by
              rw [storeObject_objects_ne st _ nid tcbId.toObjId _ hNeIds hInv hStore1]
              exact hTraw
            exact (storeObject hInv hStore1 fun _ _ => trivial).trans
              (storeObject_tcb (storeObject_preserves_objects_invExt _ _ _ _ hInv hStore1) hStore2)
  · split at h <;> cases h

end EndpointQueueLabelsKept

/-- **The bind adds at most its thread to its notification**: the bound thread
it writes is the one thread a two-way gate at the notification must admit. -/
theorem QueueLabelsNtfnGrowFrame.bindNotification {st st' : SystemState} {nid : SeLe4n.ObjId}
    {tcbId : SeLe4n.ThreadId} (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.bindNotification nid tcbId st = .ok ((), st')) :
    QueueLabelsNtfnGrowFrame tcbId nid st st' :=
  ⟨.of_coreFrame (RecordsCoreFrame.bindNotification hInv h),
    fun _ hG H => notificationLabelsAgree.bindNotification hInv hG h H,
    (EndpointQueueLabelsKept.bindNotification hInv h).gated _ _,
    (RecordsCoreFrame.bindNotification hInv h).invExt, (RecordsCoreFrame.bindNotification hInv h).bindingsSub⟩

/-- A bind arm that succeeds runs its bind on the state it was handed. -/
theorem tcbBindNotificationArm_ok_bind {bind : SeLe4n.ObjId → SeLe4n.ThreadId → Kernel Unit}
    {tid : SeLe4n.ThreadId} {xc : Nat} {tcbObjId : SeLe4n.ObjId} {st : SystemState}
    {r : Unit × SystemState} (h : tcbBindNotificationArm bind tid xc tcbObjId st = .ok r) :
    ∃ n t, bind n t st = .ok r := by
  unfold tcbBindNotificationArm at h
  cases hA : tcbBindNotificationArgsOf st tid xc with
  | error e => simp [hA] at h
  | ok args =>
    simp only [hA] at h
    cases hT : st.getTcb? tid with
    | none => simp [hT] at h
    | some callerTcb =>
      simp only [hT] at h
      split at h
      · cases h
      · exact ⟨_, _, h⟩

/-- **The checked bind arm keeps the labels under the labelling it checks**:
`bindNotificationChecked` binds only a thread its gate admits. -/
theorem QueueLabelsGatedFrame.tcbBindNotificationArmChecked {ctx : LabelingContext}
    {tid : SeLe4n.ThreadId} {xc : Nat} {tcbObjId : SeLe4n.ObjId} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : tcbBindNotificationArm (bindNotificationChecked ctx) tid xc tcbObjId st = .ok ((), st')) :
    QueueLabelsGatedFrame ctx st st' := by
  obtain ⟨n, t, hb⟩ := tcbBindNotificationArm_ok_bind h
  unfold bindNotificationChecked at hb
  split at hb
  · rename_i hG
    exact (QueueLabelsNtfnGrowFrame.bindNotification hInv hb).gated hG
  · cases hb

/-- WS-SX SX53.2 part 5: **the checked assign keeps the labels under the
labelling its gate checks**: it stores one VSpace root over a root, and binds
that root's new ASID in the pool its gate read labelled as the root
(`asidPoolAssignLabelGate_preserves_asidBindingsLabelled`). -/
theorem QueueLabelsGatedFrame.asidPoolAssignChecked {ctx : LabelingContext} {xc : Nat}
    {tid : SeLe4n.ThreadId} {pool : SeLe4n.ObjId} {k : Kernel Unit} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hK : k st = asidPoolAssignFromCap tid pool (callerExtraCapAddr? st tid xc 0) st)
    (h : asidPoolAssignLabelGate ctx xc tid pool k st = .ok ((), st')) :
    QueueLabelsGatedFrame ctx st st' := by
  have hk := asidPoolAssignLabelGate_ok h
  rw [hK] at hk
  obtain ⟨_, _, _, _, _, hA⟩ := asidPoolAssignFromCap_ok hk
  obtain ⟨hW, hI⟩ := Architecture.asidPoolAssign_addressSpaceOnlyWrite hInv hA
  exact ⟨.of_addressSpaceOnlyWrite hW, NtfnLabelsKept.of_addressSpaceOnlyWrite hW ctx,
    fun _ => EndpointQueueLabelsKept.of_addressSpaceOnlyWrite hW ctx, hI,
    fun hL => asidPoolAssignLabelGate_preserves_asidBindingsLabelled hK hInv hL h⟩

/-- **A store of an object that binds no ASID keeps the bindings or drops
them**: the table is kept, every other object with it, and the object stored is
no pool or a pool with every entry empty (seL4: a pool carved by MakePool binds
no ASID until an assign), so a pool it replaces binds nothing after it. -/
theorem storeObject_asidBindingsSub {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hS : storeObject k o st = .ok ((), st'))
    (hEmpty : ∀ p, o = .asidPool p → ∀ a, p.entries.root? a = none := by intro _ e; cases e) :
    SystemState.asidBindingsSub st st' := by
  have hT := storeObject_asidPools hS
  intro a r hL
  refine ⟨?_, by rw [hT]⟩
  unfold SystemState.asidLookup at hL ⊢
  split at hL
  · cases hL
  rename_i hV
  rw [ite_eq_right hV]
  unfold SystemState.asidPoolView at hL ⊢
  rw [hT] at hL
  cases hW : st.asidPools.poolAt? a.poolSlot with
  | none => rw [hW] at hL; cases hL
  | some oid =>
    rw [hW] at hL
    dsimp only at hL ⊢
    by_cases hk : oid = k
    · subst hk
      have hE : st'.objects[oid]? = some o := storeObject_objects_eq st st' _ _ hInv hS
      unfold SystemState.asidPoolAt? at hL
      rw [hE] at hL
      cases o with
      | asidPool p =>
        dsimp only at hL
        by_cases hs : p.slot = a.poolSlot
        · rw [ite_eq_left hs] at hL; dsimp only at hL; rw [hEmpty p rfl a] at hL; cases hL
        · rw [ite_eq_right hs] at hL; cases hL
      | _ => cases hL
    · have hP : st'.asidPoolAt? oid = st.asidPoolAt? oid := by
        unfold SystemState.asidPoolAt?; rw [storeObject_objects_ne st st' k oid _ hk hInv hS]
      rw [hP] at hL; exact hL

/-! ### WS-WQ WQ3.3: a re-sorted waiter rejoins between held neighbours

The re-sort takes a waiter off its ring, rewrites its priority and puts it
back.  The rejoin writes the links of the ring's first waiter and of the thread
it joins before, and the label invariant reads those links through the ring's
view (`TCB.ringHeld`), so both must be held by the ring.  Both are members of
the ring before the waiter left, other than the waiter, so the rings
(`waitRingsConsistent`) hold them. -/

/-- An insert of an object that is no thread over a slot holding no thread keeps
every ring read. -/
theorem ringFieldsAgree_insert_nonTcb {o : ObjectStore} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hOld : ∀ t, o[id]? ≠ some (.tcb t)) (hNew : ∀ t, obj ≠ .tcb t)
    (hInv : o.invExt) : WaitRing.RingFieldsAgree o (o.insert id obj) := by
  intro k
  by_cases hk : k = id
  · subst hk
    rw [ObjectStore.getElem?_insert_self _ _ _ hInv]
    exact Or.inl ⟨hOld, fun t e => hNew t (Option.some.inj e)⟩
  · rw [ObjectStore.getElem?_insert_ne _ _ hk hInv]
    exact WaitRing.RingFieldsAgree.refl _ k

/-- An insert of an object that is no thread keeps whether a ring holds a
thread's pair. -/
theorem WaitRing.HeldAt.insert_nonTcb {o : ObjectStore} {id : SeLe4n.ObjId}
    {obj : KernelObject} (hNew : ∀ t, obj ≠ .tcb t) (hInv : o.invExt) {w : WaitRing.Word}
    (h : WaitRing.HeldAt o w) : WaitRing.HeldAt (o.insert id obj) w :=
  h.of_tcbAt fun x hx => by
    by_cases hk : WaitRing.keyOf w = id
    · rw [hk, ObjectStore.getElem?_insert_self _ _ _ hInv] at hx
      exact absurd (Option.some.inj hx) (hNew x)
    · rwa [ObjectStore.getElem?_insert_ne _ _ hk hInv] at hx

/-- **A ring a waiter has left still holds its members' pairs**: after `t`
leaves the ring of `nid` (`WaitRing.removeLinks`), the ring's new first waiter
and the point any thread would join it at are members of the ring before other
than `t`, so any table that agrees with the unlinked one off the holder and `t`
holds them, as the rings held them before. -/
theorem waitRingsConsistent.heldAt_afterRemove {st : SystemState}
    (hC : waitRingsConsistent st) {nid : SeLe4n.ObjId} {obj : KernelObject}
    {t : SeLe4n.ThreadId} {tt : TCB}
    (hN : st.objects[nid]? = some obj) (hNH : obj.isRingHolder)
    (hT : st.objects[t.toObjId]? = some (.tcb tt)) (hB : tt.ipcState.ringWait? = some nid)
    {o' : ObjectStore}
    (hA : ∀ k, k ≠ nid → k ≠ t.toObjId →
      o'[k]? = (WaitRing.removeLinks st.objects obj.ringHeadCode t.word)[k]?) :
    (WaitRing.removeHead st.objects obj.ringHeadCode t.word ≠ 0 →
      WaitRing.HeldAt o' (WaitRing.removeHead st.objects obj.ringHeadCode t.word)) ∧
    (∀ w, WaitRing.removeHead st.objects obj.ringHeadCode t.word ≠ 0 →
      WaitRing.insertPoint o' (WaitRing.removeHead st.objects obj.ringHeadCode t.word) w ≠ 0 →
      WaitRing.HeldAt o'
        (WaitRing.insertPoint o' (WaitRing.removeHead st.objects obj.ringHeadCode t.word) w)) := by
  obtain ⟨q, hq⟩ := hC.holderRing hN hNH
  have htq : t.word ∈ q := hq.mem_of_waits hT hB
  obtain ⟨l1, l2, hqe, hI1⟩ := WaitRing.remove_inv hq.1 (fun x hx => hq.live hx) htq
  have hL := WaitRing.LinkRewrite.removeLinks st.objects obj.ringHeadCode t.word
  have hnd : t.word ∉ l1 ++ l2 := by
    have h1 := hq.1.nodup
    rw [hqe] at h1
    exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp h1)).1
  have hKey : ∀ x ∈ l1 ++ l2, x ∈ q ∧ WaitRing.keyOf x ≠ nid ∧ WaitRing.keyOf x ≠ t.toObjId := by
    intro x hx
    have hxq : x ∈ q := by
      rw [hqe]; rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    refine ⟨hxq, fun e => ?_, fun e => hnd (WaitRing.keyOf_eq_toObjId e ▸ hx)⟩
    obtain ⟨-, y, hy⟩ := hq.live hxq
    rw [e, hN] at hy; cases hy
    exact absurd hNH (by simp [KernelObject.isRingHolder])
  have hHeld : ∀ x ∈ l1 ++ l2, WaitRing.HeldAt o' x := by
    intro x hx y hy
    obtain ⟨hxq, hk1, hk2⟩ := hKey x hx
    have hH := hq.heldAt hC hxq
    have hy1 : (WaitRing.removeLinks st.objects obj.ringHeadCode t.word)[WaitRing.keyOf x]? =
        some (.tcb y) := by rw [← hA _ hk1 hk2]; exact hy
    rcases hL.2.2 (WaitRing.keyOf x) with e | ⟨y0, y1, h0, h1, r⟩
    · exact hH y (by rw [← e]; exact hy1)
    · rw [h1] at hy1; cases hy1
      have := hH y0 h0
      unfold TCB.Holds at this ⊢
      rw [tcbNtfnLinkRewrite.ipcState r, tcbNtfnLinkRewrite.runCoreCode r]; exact this
  have hI' : WaitRing.Inv (WaitRing.view o'
      (WaitRing.removeHead st.objects obj.ringHeadCode t.word)) (l1 ++ l2) :=
    hI1.view_congr fun x hx => hA _ (hKey x hx).2.1 (hKey x hx).2.2
  have hMem : WaitRing.removeHead st.objects obj.ringHeadCode t.word ≠ 0 →
      WaitRing.removeHead st.objects obj.ringHeadCode t.word ∈ l1 ++ l2 := by
    intro h0
    have hh : WaitRing.removeHead st.objects obj.ringHeadCode t.word = (l1 ++ l2).headD 0 :=
      hI'.head
    revert hh
    cases l1 ++ l2 with
    | nil => intro hh; exact absurd hh h0
    | cons a r => intro hh; simp only [List.headD_cons] at hh; rw [hh]; exact List.mem_cons_self
  refine ⟨fun h0 => hHeld _ (hMem h0), fun w h0 hb => ?_⟩
  rcases WaitRing.insertPoint_eq_zero_or_mem hI' h0 w with e | hm
  · exact absurd e hb
  · exact hHeld _ hm

/-- WS-WQ: **a notification waiter put back on its ring** by its priority:
every link the walk writes names a thread of the waiter's label, and the
notification's first waiter is the waiter or the old first waiter. -/
theorem QueueLabelsNtfnGrowFrame.requeueNtfnWaiter (st : SystemState) (tid : SeLe4n.ThreadId)
    (n : SeLe4n.ObjId) (hInv : st.objects.invExt) (hwF : WaitRing.Fits tid.word)
    (hHeld : ∀ notif, st.getNotification? n = some notif → notif.waitHeadCode ≠ 0 →
      WaitRing.HeldAt st.objects notif.waitHeadCode ∧
      (WaitRing.insertPoint st.objects notif.waitHeadCode tid.word ≠ 0 →
        WaitRing.HeldAt st.objects (WaitRing.insertPoint st.objects notif.waitHeadCode tid.word))) :
    QueueLabelsNtfnGrowFrame tid n st
      (SchedContext.PriorityManagement.requeueNtfnWaiter st tid n) := by
  have F := RecordsCoreFrame.requeueNtfnWaiter st tid n hInv
  refine ⟨.of_coreFrame F, fun ctx hG H => ?_, EndpointQueueLabelsKept.gated ?_ _ _, F.invExt,
    F.bindingsSub⟩
  · unfold SchedContext.PriorityManagement.requeueNtfnWaiter
    split
    · next notif hN _ =>
      split
      · exact H
      · dsimp only
        obtain ⟨hBd, hHd⟩ := notificationLabelsAgree_notification H hN
        have hhF := H.fits_ntfnHead ((SystemState.getNotification?_eq_some_iff _ _ _).mp hN)
        have hOld : ∀ t, st.objects[n]? ≠ some (.tcb t) := fun t e => by
          rw [(SystemState.getNotification?_eq_some_iff _ _ _).mp hN] at e; cases e
        refine notificationLabelsAgree.linkNtfnWaiter
          (notificationLabelsAgree.insert hInv H (notificationLabelsAgree.ntfn_entry
            (fun u hu => hBd u (by
              simpa [SchedContext.PriorityManagement.notificationRejoined] using hu))
            (fun u hu => ?_) (WaitRing.headAfterInsert_fits _ hhF hwF))) (fun h0 => ?_)
          (fun h0 => (hHeld notif hN h0).1.insert_nonTcb (fun _ e => by cases e) hInv)
          (fun h0 hb => by
            unfold SystemState.rewriteObject at hb ⊢
            rw [(ringFieldsAgree_insert_nonTcb hOld (fun _ e => by cases e) hInv).insertPoint]
              at hb ⊢
            exact ((hHeld notif hN h0).2 hb).insert_nonTcb (fun _ e => by cases e) hInv) hwF hhF
        · simp only [SchedContext.PriorityManagement.notificationRejoined, Notification.waitHead,
            WaitRing.headAfterInsert] at hu
          split at hu
          · obtain rfl : u = tid := by
              simp only [SeLe4n.ThreadId.ofLinkCode] at hu
              split at hu
              · cases hu
              · cases hu; rfl
            exact hG
          · exact hHd u hu
        · have hw : notif.waitHead = some ⟨notif.waitHeadCode⟩ := by
            simp [Notification.waitHead, SeLe4n.ThreadId.ofLinkCode, h0]
          exact notificationLabelsAgree.label_of_gates hG (hHd _ hw)
    · exact H
  · unfold SchedContext.PriorityManagement.requeueNtfnWaiter
    split
    · split
      · exact EndpointQueueLabelsKept.refl _
      · dsimp only
        exact (EndpointQueueLabelsKept.insert (o := .notification _) hInv fun _ _ => trivial).trans
          (EndpointQueueLabelsKept.linkNtfnWaiter _ _ _)
    · exact EndpointQueueLabelsKept.refl _

/-- WS-WQ: **an endpoint waiter put back on its ring** by its priority: a
growth at the waiter and its endpoint, as the block that first queued it. -/
theorem QueueLabelsGrowFrame.requeueEpWaiter (st : SystemState) (tid : SeLe4n.ThreadId)
    (e : SeLe4n.ObjId) (hInv : st.objects.invExt) (hwF : WaitRing.Fits tid.word)
    (hHeld : ∀ ep, st.getEndpoint? e = some ep → ep.waitHeadCode ≠ 0 →
      WaitRing.HeldAt st.objects ep.waitHeadCode ∧
      (WaitRing.insertPoint st.objects ep.waitHeadCode tid.word ≠ 0 →
        WaitRing.HeldAt st.objects (WaitRing.insertPoint st.objects ep.waitHeadCode tid.word))) :
    QueueLabelsGrowFrame tid e st (SchedContext.PriorityManagement.requeueEpWaiter st tid e) := by
  cases hE : st.getEndpoint? e with
  | none =>
    have h0 : SchedContext.PriorityManagement.requeueEpWaiter st tid e = st := by
      unfold SchedContext.PriorityManagement.requeueEpWaiter
      rw [SystemState.getEndpointWitnessed?_eq_none hE]
    rw [h0]; exact QueueLabelsGrowFrame.refl hInv
  | some ep =>
    have hE' := (SystemState.getEndpoint?_eq_some_iff st e ep).mp hE
    have F := RecordsCoreFrame.of_endpointRingWrite
      (SchedContext.PriorityManagement.requeueEpWaiter_ringWrite st tid e hE') hInv
    have hL : ∀ ctx : LabelingContext, ctx.threadLabelOf tid = ctx.endpointLabelOf e →
        notificationLabelsAgree ctx st → endpointQueueLabelsAgree ctx st →
        notificationLabelsAgree ctx (SchedContext.PriorityManagement.requeueEpWaiter st tid e) ∧
          endpointQueueLabelsAgree ctx (SchedContext.PriorityManagement.requeueEpWaiter st tid e) := by
      intro ctx hW HN HQ
      have hh : ∀ u, SeLe4n.ThreadId.ofLinkCode ep.waitHeadCode = some u →
          ctx.threadLabelOf u = ctx.endpointLabelOf e := HQ _ _ hE'
      unfold SchedContext.PriorityManagement.requeueEpWaiter
      rw [SystemState.getEndpointWitnessed?_eq_some hE]
      dsimp only
      have hhF := HN.fits_epHead hE'
      have hOld : ∀ t, st.objects[e]? ≠ some (.tcb t) := fun t h => by rw [hE'] at h; cases h
      refine ⟨notificationLabelsAgree.linkNtfnWaiter (notificationLabelsAgree.insert hInv HN
          (WaitRing.headAfterInsert_fits _ hhF hwF))
        (fun h0 => (hh ⟨ep.waitHeadCode⟩ (by simp [SeLe4n.ThreadId.ofLinkCode, h0])).trans hW.symm)
        (fun h0 => (hHeld ep hE h0).1.insert_nonTcb (fun _ h => by cases h) hInv)
        (fun h0 hb => by
          unfold SystemState.rewriteObject at hb ⊢
          rw [(ringFieldsAgree_insert_nonTcb hOld (fun _ h => by cases h) hInv).insertPoint]
            at hb ⊢
          exact ((hHeld ep hE h0).2 hb).insert_nonTcb (fun _ h => by cases h) hInv)
        hwF hhF, ?_⟩
      refine EndpointQueueLabelsKept.of_linkRewrite (WaitRing.LinkRewrite.insertLinks _ _ _ _) ctx
        (endpointQueueLabelsAgree.insert hInv HQ fun u hu => ?_)
      change SeLe4n.ThreadId.ofLinkCode (WaitRing.headAfterInsert st.objects ep.waitHeadCode tid.word)
        = some u at hu
      unfold WaitRing.headAfterInsert at hu
      split at hu
      · simp only [SeLe4n.ThreadId.ofLinkCode] at hu
        split at hu
        · cases hu
        · cases hu; exact hW
      · exact hh u hu
    exact ⟨(EndpointWaitersShrink.of_coreFrame F).growAt tid e,
      fun ctx hW HQ HN => (hL ctx hW HN HQ).1, fun ctx hW HN HQ => (hL ctx hW HN HQ).2, F.invExt,
      F.bindingsSub⟩

/-- The re-bucket of a queued thread between scheduling points: a queued
thread is runnable (`currentDequeuedUnique`), so ready. -/
theorem RecordsFrame.migrateRunQueueBucketOnCore_of_dequeued (st : SystemState)
    (t : SeLe4n.ThreadId) (p : SeLe4n.Priority) (home : CoreId) (hR : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hInv : st.objects.invExt) :
    RecordsFrame st (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore st t p home) := by
  unfold SchedContext.PriorityManagement.migrateRunQueueBucketOnCore
  split
  · rename_i hq
    refine RecordsFrame.runRequeueOnCore _ _ _ _ hR (fun x hx => ?_) hInv
    obtain ⟨y, hy, hr⟩ := hD.queuedRunnable _ _ hq
    rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hy] at hx; cases hx; exact hr.1
  · exact RecordsFrame.refl hInv

namespace QueueLabelsStage

variable {ctx : LabelingContext}

/-- WS-WQ: **the priority write, a waiter's re-sort included**: the waiter
leaves its ring, takes its priority and rejoins under the label its own wait
carries: a notification's gate, or the endpoint's label, which every endpoint
waiter has (`endpointWaitersLabelsEqual`). -/
theorem reprioritiseThread (st : SystemState) (tid : SeLe4n.ThreadId) (tcb : TCB)
    (p : SeLe4n.Priority) (hInv : st.objects.invExt) (hRings : waitRingsConsistent st)
    (hR : tid.isReserved = false) :
    QueueLabelsStage ctx st (SchedContext.PriorityManagement.reprioritiseThread st tid tcb p) := by
  -- WS-WQ WQ3.3: the rejoin's neighbours are held: members of the ring the
  -- waiter left, which the priority write does not touch.
  have rejoin : ∀ {t : TCB} {n : SeLe4n.ObjId} {obj : KernelObject} {X : SystemState},
      st.objects[tid.toObjId]? = some (.tcb t) → t.ipcState.ringWait? = some n →
      st.objects[n]? = some obj → obj.isRingHolder →
      (∀ k, k ≠ n → k ≠ tid.toObjId →
        X.objects[k]? = (WaitRing.removeLinks st.objects obj.ringHeadCode tid.word)[k]?) →
      ∀ h : UInt64, h = WaitRing.removeHead st.objects obj.ringHeadCode tid.word → h ≠ 0 →
        WaitRing.HeldAt X.objects h ∧ (WaitRing.insertPoint X.objects h tid.word ≠ 0 →
          WaitRing.HeldAt X.objects (WaitRing.insertPoint X.objects h tid.word)) := by
    intro t n obj X hTo hW hO hNH hA h hh h0
    subst hh
    have H := hRings.heldAt_afterRemove hO hNH hTo hW hA
    exact ⟨H.1 h0, H.2 _ h0⟩
  have epArm : ∀ (t : TCB) (e : SeLe4n.ObjId), st.getTcb? tid = some t →
      ipcWaitsOnEndpoint t.ipcState e →
      QueueLabelsStage ctx st (SchedContext.PriorityManagement.requeueEpWaiter
        (SchedContext.PriorityManagement.updatePrioritySource
          (SeLe4n.Kernel.removeFromBlockingEndpoint st tid e) tid tcb p) tid e) := by
    intro t e hT hB H
    have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
    have hW : t.ipcState.ringWait? = some e := by
      rcases hB with h | h | h <;> rw [h] <;> rfl
    obtain ⟨obj, hO, hF⟩ := hRings.holder hTo hW
    obtain ⟨ep0, rfl⟩ : ∃ ep0, obj = .endpoint ep0 := by
      rcases hB with h | h | h <;> rw [h] at hF <;> cases obj <;>
        first | exact ⟨_, rfl⟩ | exact absurd hF (by simp [ThreadIpcState.ringHolderFits])
    have F1 := QueueLabelsFrame.removeFromBlockingEndpoint st tid e hInv hRings
      (hRings.heldAt_of_waits hTo hW)
    have F2 := F1.trans
      (QueueLabelsFrame.of_frame (RecordsFrame.updatePrioritySource _ tid tcb p F1.invExt))
    obtain ⟨⟨ep', hE', hHc⟩, hOff⟩ := removeFromBlockingEndpoint_removed (tid := tid) hInv hO
    have hte : tid.toObjId ≠ e := fun h => by rw [h, hO] at hTo; cases hTo
    have hA : ∀ k, k ≠ e → k ≠ tid.toObjId →
        (SchedContext.PriorityManagement.updatePrioritySource
          (SeLe4n.Kernel.removeFromBlockingEndpoint st tid e) tid tcb p).objects[k]? =
          (WaitRing.removeLinks st.objects ep0.waitHeadCode tid.word)[k]? := fun k hk1 hk2 => by
      unfold SchedContext.PriorityManagement.updatePrioritySource
      rw [SystemState.updateTcb_objects_ne _ _ _ _ (Ne.symm hk2) F1.invExt, hOff k hk1]
    have G := QueueLabelsGrowFrame.requeueEpWaiter _ tid e F2.invExt
      (H.2.1.fits_tcb hTo) fun ep hE h0 => by
        have hEo := (SystemState.getEndpoint?_eq_some_iff _ _ _).mp hE
        unfold SchedContext.PriorityManagement.updatePrioritySource at hEo
        rw [SystemState.updateTcb_objects_ne _ _ _ _ hte F1.invExt, hE'] at hEo
        cases hEo
        exact rejoin hTo hW hO (by simp [KernelObject.isRingHolder]) hA _ hHc h0
    have hL : ctx.threadLabelOf tid = ctx.endpointLabelOf e :=
      H.1.label (lookupTcb_of_objects_of_not_reserved st tid t hTo (by simp [hR])) hB
    exact G.stage hL (F2.stage H)
  unfold SchedContext.PriorityManagement.reprioritiseThread
  split
  · next t hT =>
    split
    · next n hB =>
      have hTo := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
      have hW : t.ipcState.ringWait? = some n := by rw [hB]; rfl
      obtain ⟨obj, hO, hF⟩ := hRings.holder hTo hW
      obtain ⟨n0, rfl⟩ : ∃ n0, obj = .notification n0 := by
        rw [hB] at hF
        cases obj <;>
          first | exact ⟨_, rfl⟩ | exact absurd hF (by simp [ThreadIpcState.ringHolderFits])
      have F1 := QueueLabelsFrame.removeFromNotificationWaitQueue st tid hInv hRings
      have F2 := F1.trans
        (QueueLabelsFrame.of_frame (RecordsFrame.updatePrioritySource _ tid tcb p F1.invExt))
      obtain ⟨⟨n', hN', hHc⟩, hOff⟩ := removeFromNotificationWaitQueue_removed hInv hO hTo hB
      have htn : tid.toObjId ≠ n := fun h => by rw [h, hO] at hTo; cases hTo
      have hA : ∀ k, k ≠ n → k ≠ tid.toObjId →
          (SchedContext.PriorityManagement.updatePrioritySource
            (removeFromNotificationWaitQueue st tid) tid tcb p).objects[k]? =
            (WaitRing.removeLinks st.objects n0.waitHeadCode tid.word)[k]? := fun k hk1 hk2 => by
        unfold SchedContext.PriorityManagement.updatePrioritySource
        rw [SystemState.updateTcb_objects_ne _ _ _ _ (Ne.symm hk2) F1.invExt, hOff k hk1]
      intro H
      have G := QueueLabelsNtfnGrowFrame.requeueNtfnWaiter _ tid n F2.invExt
        (H.2.1.fits_tcb hTo) fun notif hN h0 => by
          have hNo := (SystemState.getNotification?_eq_some_iff _ _ _).mp hN
          unfold SchedContext.PriorityManagement.updatePrioritySource at hNo
          rw [SystemState.updateTcb_objects_ne _ _ _ _ htn F1.invExt, hN'] at hNo
          cases hNo
          exact rejoin hTo hW hO (by simp [KernelObject.isRingHolder]) hA _ hHc h0
      have hG : notificationFlowGate ctx n tid = true := (H.2.1 _ _ hTo).1 n hB
      exact G.stage hG (F2.stage H)
    · next e hB => exact epArm t e hT (by rw [hB]; exact .inl rfl)
    · next e hB => exact epArm t e hT (by rw [hB]; exact .inr (.inr rfl))
    · next e hB => exact epArm t e hT (by rw [hB]; exact .inr (.inl rfl))
    · exact (QueueLabelsFrame.of_frame (RecordsFrame.updatePrioritySource st tid tcb p hInv)).stage
  · exact (QueueLabelsFrame.of_frame (RecordsFrame.updatePrioritySource st tid tcb p hInv)).stage

/-- The priority ops' shared effect: the re-sorting write, then frames.  The
re-bucket moves a queued thread, which is ready between scheduling points
(`currentDequeuedUnique`), and the preemption seam reads the queues agreeing
with the links. -/
theorem applyPriorityChangeOnCore {st st' : SystemState} {t : SeLe4n.ThreadId} {tcb : TCB}
    {p : SeLe4n.Priority} {ec : CoreId} {b : Bool} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRq : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hR : t.isReserved = false)
    (h : SchedContext.PriorityManagement.applyPriorityChangeOnCore st t tcb p ec b =
      .ok (st', sgi?)) : QueueLabelsStage ctx st st' := by
  unfold SchedContext.PriorityManagement.applyPriorityChangeOnCore at h
  have F1 := reprioritiseThread (ctx := ctx) st t tcb p hInv hRings hR
  have hI1 :=
    SchedContext.PriorityManagement.reprioritiseThread_preserves_objects_invExt st t tcb p hInv
  have S1 := reprioritiseThread_runQueueStage st t tcb p hRings
  have hR1 := (S1.1.links hInv hRq).2
  have R2 := RecordsFrame.migrateRunQueueBucketOnCore_of_dequeued _ t p (determineTargetCore st t)
    hR1 (S1.2.1 none hInv hRq hR1 hD) hI1
  have S2 := S1.trans (SchedContext.PriorityManagement.migrateRunQueueBucketOnCore_runQueueStage
    _ t p (determineTargetCore st t))
  have R3 := R2.trans (RecordsFrame.markKeyChangeFor _ t tcb.schedKey R2.invExt)
  have S3 := S2.trans (markKeyChangeFor_runQueueStage _ t tcb.schedKey)
  have hR3 := (S3.1.links hInv hRq).2
  exact F1.trans (QueueLabelsStage.of_frame (R3.trans (RecordsFrame.priorityRescheduleOnCore
    R3.invExt hR3 (currentReadyOn_of_dequeued (S3.2.1 none hInv hRq hR3 hD) ec) h)))

theorem setPriorityOnCore {st st' : SystemState} {vCaller vTarget : SeLe4n.ValidThreadId}
    {p : SeLe4n.Priority} {ec : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRq : st.runQueueRefined)
    (hD : st.currentDequeuedUnique)
    (h : SchedContext.PriorityManagement.setPriorityOnCore st vCaller vTarget p ec =
      .ok (st', sgi?)) : QueueLabelsStage ctx st st' := by
  unfold SchedContext.PriorityManagement.setPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact applyPriorityChangeOnCore hInv hRings hRq hD (ValidThreadId.isReserved_false vTarget) h
      · cases h
  · cases h

theorem setMCPriorityOnCore {st st' : SystemState} {vCaller vTarget : SeLe4n.ValidThreadId}
    {p : SeLe4n.Priority} {ec : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRq : st.runQueueRefined)
    (hD : st.currentDequeuedUnique)
    (h : SchedContext.PriorityManagement.setMCPriorityOnCore st vCaller vTarget p ec =
      .ok (st', sgi?)) : QueueLabelsStage ctx st st' := by
  unfold SchedContext.PriorityManagement.setMCPriorityOnCore at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i targetTcb hTarget _
        dsimp only at h
        have hS := RecordsFrame.rewriteObject (o := .tcb { targetTcb with maxControlledPriority := p })
          (SystemState.rewriteAdmissible_tcb hTarget _) hInv
          (by rw [(SystemState.getTcb?_eq_some_iff _ _ _).mp hTarget]; rfl)
        have S := SystemState.RunQueueStage.rewriteObject_tcb (t' := { targetTcb with maxControlledPriority := p })
          hTarget (fun _ => by rfl) (SystemState.rewriteAdmissible_tcb hTarget _)
        have hR1 := (S.1.links hInv hRq).2
        split at h
        · exact (QueueLabelsStage.of_frame hS).trans
            (applyPriorityChangeOnCore hS.invExt
              (waitRingsConsistent_rewriteObject_tcb_keeping hInv
                ((SystemState.getTcb?_eq_some_iff _ _ _).mp hTarget) _ hRings rfl
                (WaitRing.SameRingFields.refl _) rfl) hR1 (S.2.1 none hInv hRq hR1 hD)
              (ValidThreadId.isReserved_false vTarget) h)
        · rw [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact QueueLabelsStage.of_frame hS
      · cases h
  · cases h

end QueueLabelsStage

namespace QueueLabelsFrame

theorem of_tcb_back {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) (t : TCB), st'.objects[k]? = some (.tcb t) →
      st.objects[k]? = some (.tcb t)) (hN : NtfnLabelsKept st st')
    (hQ : EndpointQueueLabelsKept st st') (hI : st'.objects.invExt)
    (hA : SystemState.asidBindingsSub st st' := by asid_bindings_kept) : QueueLabelsFrame st st' :=
  ⟨.of_tcb_back h, hN, hQ.linked, hI, hA⟩

theorem of_vspaceObjectOnlyWrite {st st' : SystemState} (h : vspaceObjectOnlyWrite st st')
    (hI : st'.objects.invExt) (hA : st'.asidPools = st.asidPools := by asid_pools_kept) :
    QueueLabelsFrame st st' :=
  ⟨.of_vspaceObjectOnlyWrite h, .of_vspaceObjectOnlyWrite h, .of_vspaceObjectOnlyWrite h, hI,
    .of_pools_eq hA (h.asidPoolView hA)⟩

theorem of_objects_eq {st st' : SystemState} (hInv : st.objects.invExt)
    (h : st'.objects = st.objects) (hA : st'.asidPools = st.asidPools := by asid_pools_kept) :
    QueueLabelsFrame st st' :=
  ⟨.of_objects_eq h, .of_objects_eq h, .of_objects_eq h, h ▸ hInv,
    .of_pools_eq hA (SystemState.asidPoolView_of_objects_eq hA h)⟩

/-- **A store of an object that waits on no endpoint**: no thread, or a thread
blocked on none. -/
theorem storeObject_noWait {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : storeObject k o st = .ok ((), st'))
    (hO : ∀ t, o = .tcb t → ∀ e, ¬ ipcWaitsOnEndpoint t.ipcState e)
    (hNo : ∀ ctx, notificationEntryLabelsAgree ctx k o := by intro; trivial)
    (hQo : ∀ ctx, endpointQueueEntryLabelsAgree ctx k o := by intro; trivial)
    (hEmpty : ∀ p, o = .asidPool p → ∀ a, p.entries.root? a = none := by intro _ e; cases e) :
    QueueLabelsFrame st st' := by
  refine ⟨fun u t' e hT hW => ?_, NtfnLabelsKept.storeObject hInv h hNo,
    (EndpointQueueLabelsKept.storeObject hInv h fun ctx _ => hQo ctx).linked,
    storeObject_preserves_objects_invExt _ _ _ _ hInv h, storeObject_asidBindingsSub hInv h hEmpty⟩
  have hO' := (SystemState.getTcb?_eq_some_iff _ _ _).mp hT
  by_cases hk : u.toObjId = k
  · rw [hk, storeObject_objects_eq st st' _ _ hInv h] at hO'
    exact absurd hW (hO t' (Option.some.inj hO') e)
  · rw [storeObject_objects_ne st st' _ _ _ hk hInv h] at hO'
    exact ⟨t', (SystemState.getTcb?_eq_some_iff _ _ _).mpr hO', hW⟩

/-- A store of an object that is no thread. -/
theorem storeObject_other {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (h : storeObject k o st = .ok ((), st'))
    (hO : ∀ t, o ≠ .tcb t) (hNo : ∀ ctx, notificationEntryLabelsAgree ctx k o := by intro; trivial)
    (hQo : ∀ ctx, endpointQueueEntryLabelsAgree ctx k o := by intro; trivial)
    (hEmpty : ∀ p, o = .asidPool p → ∀ a, p.entries.root? a = none := by intro _ e; cases e) :
    QueueLabelsFrame st st' :=
  storeObject_noWait hInv h (fun t e => absurd e (hO t)) hNo hQo hEmpty

/-- The final retire keeps or erases each object, so every thread after it was
there before it. -/
theorem retireFinalObject (ec : CoreId) (target finalWord : UInt64) (st : SystemState)
    (hInv : st.objects.invExt) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.retireFinalObject ec target finalWord st) :=
  of_tcb_back (fun _ _ hT => retireFinalObject_tcb_back ec target finalWord st hInv hT)
    (NtfnLabelsKept.of_back fun _ _ hO hK => retireFinalObject_back ec target finalWord st hInv hO
      (by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro U e <;> cases e))
    (EndpointQueueLabelsKept.of_back fun _ _ hO hK => retireFinalObject_back ec target finalWord st hInv
      hO (by rcases hK with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro U e <;> cases e))
    (retireFinalObject_frame ec target finalWord st hInv).1
    (fun a r hL => ⟨retireFinalObject_asidLookup_sub ec target finalWord st hInv a r hL,
      (retireFinalObject_poolAt?_cases ec target finalWord st a.poolSlot).resolve_right
        (fun hN => by simp [SystemState.asidLookup, SystemState.asidPoolView, hN] at hL)⟩)

end QueueLabelsFrame

/-! ### The address-space arms -/

namespace QueueLabelsFrame

theorem vspaceUnmapPageWithShootdownAndIcacheBroadcast {ec : CoreId}
    {asid : SeLe4n.ASID} {vaddr : SeLe4n.VAddr} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.vspaceUnmapPageWithShootdownAndIcacheBroadcast ec asid vaddr st
      = .ok ((), st')) : QueueLabelsFrame st st' :=
  have hF := vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_frame ec asid vaddr st st' hInv h
  of_vspaceObjectOnlyWrite hF.2.1 hF.1
    (vspaceUnmapPageWithShootdownAndIcacheBroadcast_ok_asidPools ec asid vaddr h)

/-- WS-SX SX53.3 part 3.3: the parent-entry write stores a root or a table. -/
theorem writeSlotEntry {rootId : SeLe4n.ObjId} {level index : Nat} {d e : UInt64}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.writeSlotEntry rootId level index d e st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  Architecture.writeSlotEntry_stage (refl hInv)
    (fun _ _ _ _ hs => storeObject_other hInv hs (fun _ e => by cases e))
    (fun _ _ _ _ hs => storeObject_other hInv hs (fun _ e => by cases e)) h

theorem vspaceMapFromFrameCap {tid : SeLe4n.ThreadId} {ec : CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.vspaceMapFromFrameCap tid ec args st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨_, _, _, st1, _, _, _, _, hMap, epoch, st2, hT, hRec⟩ :=
    vspaceMapFromFrameCap_ok tid ec args st st' h
  obtain ⟨cn, _, -, -, hS⟩ := cspaceRecordFrameMapping_ok_decompose _ _ st2 st' hRec
  have hF := vspaceMapPageCheckedWithShootdownFromStatePerCore_ok_frame ec _ _ _ _ st st1 hInv hMap
  have F1 := of_vspaceObjectOnlyWrite hF.2.1 hF.1
    (vspaceMapPageCheckedWithShootdownFromStatePerCore_asidPools ec _ _ _ _ hMap)
  obtain ⟨f, rootId, root, stR, stW, -, -, -, h1, hW, h2⟩ := tagFrameMapping_ok _ _ _ st1 st2 epoch hT
  have F2 := F1.andThen fun hI => storeObject_other hI h1 (fun _ e => by cases e)
  have F2W := F2.andThen fun hI => writeSlotEntry hI hW
  have F3 := F2W.andThen fun hI => storeObject_other hI h2 (fun _ e => by cases e)
  exact F3.andThen fun hI => storeObject_other hI hS (fun _ e => by cases e)

theorem vspaceMapOrRemapFromFrameCap {tid : SeLe4n.ThreadId} {ec : CoreId}
    {args : Architecture.SyscallArgDecode.VSpaceMapArgs} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.vspaceMapOrRemapFromFrameCap tid ec args st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  vspaceMapOrRemapFromFrameCap_closed (fun a b => a.objects.invExt → QueueLabelsFrame a b)
    (fun _ _ h hI => vspaceMapFromFrameCap hI h)
    (fun _ _ h hI => vspaceUnmapPageWithShootdownAndIcacheBroadcast hI h)
    (fun _ _ _ h₁ h₂ hI => (h₁ hI).andThen h₂) h hInv

theorem vspaceUnmapFrameCap {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : _root_.SeLe4n.Kernel.vspaceUnmapFrameCap ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨st1, hU, hC⟩ := vspaceUnmapFrameCap_cases h
  obtain ⟨cn, _, -, -, hS⟩ := cspaceClearFrameMapping_ok_decompose _ st1 st' hC
  obtain ⟨hI1, hV, -⟩ := unmapLivePages_ok_frame ec _ st st1 hInv hU
  exact (of_vspaceObjectOnlyWrite hV hI1
    (unmapLivePages_ok_asidPools ec _ hU)).andThen fun hI =>
    storeObject_other hI hS (fun _ e => by cases e)

theorem pageTableMap {tableId rootId : SeLe4n.ObjId} {vaddr : SeLe4n.VAddr} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (h : Architecture.pageTableMap tableId rootId vaddr st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨table, root, level, st1, -, -, -, -, -, -, hS1, hW⟩ :=
    Architecture.pageTableMap_ok tableId rootId vaddr st st' h
  have F1 := storeObject_other hInv hS1 (fun _ e => by cases e)
  have F2 : ∀ ws, QueueLabelsFrame st1 (Architecture.recordPhysicalWrites st1 ws) := fun _ =>
    of_objects_eq F1.invExt rfl (Architecture.recordPhysicalWrites_asidPools _ _)
  exact (F1.andThen fun _ => F2 _).andThen fun hI => writeSlotEntry hI hW

theorem pageTableUnmap {tableId : SeLe4n.ObjId} {st st' : SystemState} (hInv : st.objects.invExt)
    (h : Architecture.pageTableUnmap tableId st = .ok ((), st')) : QueueLabelsFrame st st' := by
  unfold Architecture.pageTableUnmap at h
  cases hT : st.getPageTable? tableId with
  | none => rw [hT] at h; cases h
  | some table =>
    have Ft : ∀ {s : SystemState}, storeObject tableId (.pageTable table.uninstalled) st =
        .ok ((), s) → QueueLabelsFrame st s :=
      fun hS => storeObject_other hInv hS (fun _ e => by cases e)
    -- WS-SX SX53.3 part 1: a stale record's unmap records the table's zeroing
    -- first, which writes the ledger only.
    have Fz : ∀ {s : SystemState}, storeObject tableId (.pageTable table.uninstalled)
        (Architecture.recordPhysicalWrites st [.zeroPage table.base]) = .ok ((), s) →
        QueueLabelsFrame st s := fun hS =>
      (of_objects_eq (st' := Architecture.recordPhysicalWrites st [.zeroPage table.base]) hInv rfl
        (Architecture.recordPhysicalWrites_asidPools _ _)).andThen fun hI =>
        storeObject_other hI hS (fun _ e => by cases e)
    rw [hT] at h
    simp only at h
    split at h
    · cases h; exact refl hInv
    · split at h
      · exact Fz h
      · split at h
        · cases hS1 : storeObject tableId (.pageTable table.uninstalled) st with
          | error e => rw [hS1] at h; cases h
          | ok p =>
            obtain ⟨⟨⟩, st1⟩ := p
            rw [hS1] at h
            simp only at h
            have F1 := Ft hS1
            have F2 : ∀ (r : VSpaceRoot) (i : PageTableInstall),
                QueueLabelsFrame st1 (Architecture.performDetachWrites st1 r i tableId) :=
              fun _ _ => of_objects_eq F1.invExt (by
                rw [Architecture.performDetachWrites_objects]) (by
                rw [Architecture.performDetachWrites_asidPools])
            split at h
            · cases h
            next st2 hS2 =>
            exact ((F1.andThen fun _ => F2 _ _).andThen fun hI =>
              storeObject_other hI hS2 (fun _ e => by cases e)).andThen fun hI => writeSlotEntry hI h
        · exact Fz h

end QueueLabelsFrame

/-! ### The carve, the delete chain, the space set and the handler arms -/

/-- A carved thread is born `.ready` in IPC. -/
theorem carvedTcb_ipcState (childId : SeLe4n.ObjId) (d : SeLe4n.DomainId) (c : CoreId) :
    (carvedTcb childId d c).ipcState = .ready := rfl

namespace QueueLabelsFrame

/-- **The carve**: the watermark, the fresh child (a thread is born `.ready` in
IPC, seL4's zeroed TCB), the free index, the scrub, the capability insert and
the derivation edge. -/
theorem untypedRetypeObject {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st st' : SystemState} (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (h : _root_.SeLe4n.Kernel.untypedRetypeObject src childId dst req st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh h
  obtain ⟨_, _, stCh, _, _, _, _, _, _, _, _, _, _, _, hStCh, hOCh, hStIdx⟩ :=
    untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have F2 := storeObject_noWait hInv hStCh (fun t ht e => by
    cases req <;> simp only [CarveRequest.object, KernelObject.tcb.injEq, reduceCtorEq] at ht
    subst ht; simp [carvedTcb_ipcState]) (fun _ => by
    cases req <;> simp only [CarveRequest.object, notificationEntryLabelsAgree] <;>
      first
      | trivial
      | exact WaitRing.fits_zero
      | refine ⟨fun _ h => ?_, ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩, hIdFresh.2.2.2⟩
        rw [carvedTcb_ipcState] at h; cases h
      | refine ⟨fun _ h => ?_, fun _ h => ?_, WaitRing.fits_zero⟩
        · simp [Notification.boundTCB] at h
        · simp at h) (fun _ => by
    cases req <;> simp only [CarveRequest.object, endpointQueueEntryLabelsAgree] <;> try trivial
    · exact fun _ h => by simp at h)
    (fun p hp a => by
      cases req <;> simp only [CarveRequest.object, KernelObject.asidPool.injEq,
        reduceCtorEq] at hp
      subst hp; exact AsidPoolEntries.root?_fresh a)
  have F3 := F2.andThen fun hI => storeObject_other hI hStIdx (fun _ e => by cases e)
  have F4 := F3.trans (of_objects_eq F3.invExt (CarveRequest.scrub_objects st1 ut
    (req.carveIndex ut (retypeFreeIndex st src utCap)) req) (CarveRequest.scrub_asidPools _ _ _ _))
  have F5 := F4.trans (of_frame (RecordsFrame.cspaceInsertSlot F4.invExt hIns))
  have F6 := F5.trans (of_frame (RecordsFrame.cdtAddChild st2 src dst .retype F5.invExt))
  exact F6.trans (of_objects_eq F6.invExt rfl rfl)

/-- The live `.untypedRetype` arm: the carve chain. -/
theorem untypedRetypeFromCap {tid : SeLe4n.ThreadId} {ec : CoreId}
    {srcAddr : SeLe4n.CPtr} {root? : Option SeLe4n.CPtr}
    {args? : Except KernelError SeLe4n.Kernel.Architecture.SyscallArgDecode.UntypedRetypeArgs}
    {st st' : SystemState} (hInv : st.objects.invExt)
    (hReady : st.retypeReady)
    (h : _root_.SeLe4n.Kernel.untypedRetypeFromCap tid ec srcAddr root? args? st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  (untypedRetypeFromCap_chain hReady h).rel (P := fun s => s.objects.invExt)
    (R := fun a b => a.objects.invExt → QueueLabelsFrame a b) (fun _ => refl)
    (fun h1 h2 hI => (h1 hI).andThen h2) (fun _ => RetypeResetKeeps.objects_invExt _)
    (fun _ _ _ _ _ hI => of_frame (RecordsFrame.of_objects_eq hI rfl rfl))
    (fun {s} src _ _ _ _ idx _ _ _ _ _ _ hI => of_frame (RecordsFrame.setCapFreeIndex s src idx hI))
    (fun hP hF hC => untypedRetypeObject_preserves_objects_invExt hP hF hC)
    (fun hP hF hC _ => untypedRetypeObject hP hF hC)
    (fun {s} _ _ hI => { (refl hI : QueueLabelsFrame s s) with }) hInv hInv

/-- WS-SX SX53.2 part 6, part 8: **the MakePool**: its carve of the pool object
is a retype window's, as the `.untypedRetype` arm's, then a fresh pool named in
a free slot of the table, which writes no object and binds no ASID
(`SystemState.asidLookup_of_freshPoolMade`). -/
theorem asidControlMakePool {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState} (hInv : st.objects.invExt)
    (hReady : st.retypeReady)
    (h : Architecture.asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨-, -, -, dst, k, -, -, -, -, -, -, -, -, -, -, hFree, hW, rfl⟩ :=
    Architecture.asidControlMakePool_ok_decompose h
  obtain ⟨hT, -, hMade, -⟩ := Architecture.asidPoolWindow_poolMade hReady hW
  have F : QueueLabelsFrame st (untypedRetypeWindowResult parent dst (.asidPool k) 1 st) :=
    (untypedRetypeWindowResult_steps hReady hW).rel (P := fun s => s.objects.invExt)
      (R := fun a b => a.objects.invExt → QueueLabelsFrame a b) (fun _ => refl)
      (fun h1 h2 hI => (h1 hI).andThen h2)
      (fun hP hF hC => untypedRetypeObject_preserves_objects_invExt hP hF hC)
      (fun hP hF hC _ => untypedRetypeObject hP hF hC)
      (fun {s} _ _ hI => { (refl hI : QueueLabelsFrame s s) with }) hInv hInv
  have hLk := SystemState.asidLookup_of_freshPoolMade
    (st' := Architecture.withAsidPoolMade (untypedRetypeWindowResult parent dst (.asidPool k) 1 st)
      k (Architecture.asidControlPoolObjId st parent))
    (by rw [hT]; exact hFree) rfl rfl hMade
  refine F.trans ⟨.of_objects_eq rfl, .of_objects_eq rfl, .of_objects_eq rfl, F.invExt,
    fun a o hB => ?_⟩
  rw [hLk] at hB
  refine ⟨hB, AsidPoolTable.poolAt?_makePool_ne _ _ fun e => ?_⟩
  have hV := (SystemState.asidPoolView_of_lookup hB).1
  unfold SystemState.asidPoolView at hV
  rw [← e, hT, hFree] at hV
  cases hV

/-- **The retire of what a final delete destroyed**: a node's line, or the
finalisation and the object's retire.  The finalisation reads the rings and the
run queue's refinement off the reachable bundle the delete carries. -/
theorem retireFinalisedObject (ec : CoreId) (target finalWord : UInt64) (st : SystemState)
    (hB : reachableDeleteBundle st) :
    QueueLabelsFrame st (_root_.SeLe4n.Kernel.retireFinalisedObject ec target finalWord st) := by
  have hInv := hB.1.objects_invExt
  rcases retireFinalisedObject_cases ec target finalWord st with ⟨-, hE⟩ | ⟨-, hE⟩ <;> rw [hE]
  · exact of_objects_eq hInv (retireIrqNode_objects _ _) (retireIrqNode_asidPools _ _)
  · exact (finaliseFinalObject target _ hInv hB.1.runQueueRefined hB.1.waitRingsConsistent).andThen
      fun hI => retireFinalObject ec target finalWord _ hI

/-- **The finalising delete**: the slot's delete, the destroyed capabilities'
finalisation (VSpace roots and page-table entries alone), then the retire. -/
theorem cspaceDeleteSlotFinalising {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hB : reachableDeleteBundle st)
    (h : _root_.SeLe4n.Kernel.cspaceDeleteSlotFinalising ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨st1, st2, hD, hF, rfl⟩ := cspaceDeleteSlotFinalising_ok ec addr st _ h
  have hB2 := cspaceDeleteSlotTeardown_preserves_reachableDeleteBundle hB hD hF
  have F1 := of_frame (RecordsFrame.cspaceDeleteSlot hB.1.objects_invExt hD)
  obtain ⟨hI2, hW2, -⟩ := finaliseDestroyedCapabilities_ok_frame ec _ _ st1 st2 F1.invExt hF
  exact (F1.andThen fun _ => of_vspaceObjectOnlyWrite hW2 hI2
    (finaliseDestroyedCapabilities_asidPools ec _ _ hF)).andThen fun _ =>
    retireFinalisedObject ec _ _ st2 hB2

/-- What the finalising delete chains carry: the frame so far and the reachable
bundle at the state reached. -/
def DeleteChainCarried (st s : SystemState) : Prop :=
  QueueLabelsFrame st s ∧ reachableDeleteBundle s

theorem DeleteChainCarried.start {st : SystemState} (hB : reachableDeleteBundle st) :
    DeleteChainCarried st st :=
  ⟨refl hB.1.objects_invExt, hB⟩

theorem DeleteChainCarried.delete {ec : CoreId} {st s s' : SystemState} {c : CSpaceAddr}
    (hQ : DeleteChainCarried st s)
    (hD : _root_.SeLe4n.Kernel.cspaceDeleteSlotFinalising ec c s = .ok ((), s')) :
    DeleteChainCarried st s' :=
  ⟨hQ.1.andThen fun _ => cspaceDeleteSlotFinalising hQ.2 hD,
    cspaceDeleteSlotFinalising_preserves_reachableDeleteBundle ec c s s' hQ.2 hD⟩

theorem DeleteChainCarried.finalise (d : UInt64) {st s : SystemState}
    (hQ : DeleteChainCarried st s) :
    DeleteChainCarried st (_root_.SeLe4n.Kernel.finaliseFinalObject d s) :=
  ⟨hQ.1.andThen fun hI => finaliseFinalObject d _ hI hQ.2.1.runQueueRefined
      hQ.2.1.waitRingsConsistent,
    finaliseFinalObject_preserves_reachableDeleteBundle d s hQ.2⟩

theorem DeleteChainCarried.exchange (a b : SlotRef) {st s : SystemState}
    (hQ : DeleteChainCarried st s) : DeleteChainCarried st (s.exchangeSlots a b) :=
  ⟨hQ.1.andThen fun hI => of_frame (RecordsFrame.exchangeSlots hI a b),
    exchangeSlots_preserves_reachableDeleteBundle hQ.2 a b⟩

theorem cspaceDeleteSlotZombie {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hB : reachableDeleteBundle st)
    (h : _root_.SeLe4n.Kernel.cspaceDeleteSlotZombie ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  (cspaceDeleteSlotZombie_closed (DeleteChainCarried st)
    (fun _ _ _ hQ hD => hQ.delete hD) (fun d _ hQ => hQ.finalise d)
    (fun a b _ hQ _ _ => hQ.exchange a b) (.start hB) h).1

theorem cspaceRevokeCdtFinalising {ec : CoreId} {addr : CSpaceAddr} {st st' : SystemState}
    (hB : reachableDeleteBundle st)
    (h : _root_.SeLe4n.Kernel.cspaceRevokeCdtFinalising ec addr st = .ok ((), st')) :
    QueueLabelsFrame st st' :=
  (cspaceRevokeCdtFinalising_closed (DeleteChainCarried st)
    (fun _ _ _ hQ hD => hQ.delete hD) (fun d _ hQ => hQ.finalise d)
    (fun a b _ hQ _ _ => hQ.exchange a b) (.start hB) h).1

theorem threadSlotSet (ec : CoreId) {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (hInv : st.objects.invExt) (hT : st.getTcb? tid = some t) (slot : SeLe4n.Slot)
    (srcCNode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot) (rights : AccessRightSet) (data : UInt64) :
    QueueLabelsFrame st
      (_root_.SeLe4n.Kernel.threadSlotSet ec st tid slot srcCNode srcSlot rights data) := by
  have F := RecordsFrame.threadSlotCopied hInv hT slot srcCNode srcSlot rights data
  unfold _root_.SeLe4n.Kernel.threadSlotSet
  exact (of_frame F).andThen fun hI => retireFinalObject ec _ _ _ hI

theorem copyThreadSpaces (ec : CoreId) {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.copyThreadSpaces ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    QueueLabelsFrame st st' := by
  obtain ⟨tcb, t1, t2, hT, -, -, -, hT1, hI1, hT2, hI2, rfl⟩ := copyThreadSpaces_ok_steps hInv hStep
  exact ((threadSlotSet ec hInv hT _ _ _ _ _).andThen fun _ => threadSlotSet ec hI1 hT1 _ _ _ _ _).andThen
    fun _ => threadSlotSet ec hI2 hT2 _ _ _ _ _

theorem copyThreadSpacesZombie (ec : CoreId) {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {cnSrc vrSrc : CSpaceAddr} {cnData : UInt64} {fhSrc : CSpaceAddr} (hB : reachableDeleteBundle st)
    (hStep : _root_.SeLe4n.Kernel.copyThreadSpacesZombie ec st vtid cnSrc vrSrc cnData fhSrc = .ok st') :
    QueueLabelsFrame st st' := by
  have hChain : ∀ s, FinalisingDeleteChain ec st s → QueueLabelsFrame st s := fun _ hR =>
    (hR.closed (DeleteChainCarried st)
      (fun _ _ _ hQ hD => hQ.delete hD) (fun d _ hQ => hQ.finalise d)
      (fun a b _ hQ _ _ => hQ.exchange a b) (.start hB)).1
  rcases copyThreadSpacesZombie_cases hStep with h1 | ⟨s, hR, rfl | h2⟩
  · exact copyThreadSpaces ec hB.1.objects_invExt h1
  · exact hChain _ hR
  · exact (hChain s hR).andThen fun hI => copyThreadSpaces ec hI h2

theorem setTimeoutEndpoint (ec : CoreId) {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {src : CSpaceAddr} (hInv : st.objects.invExt)
    (hStep : _root_.SeLe4n.Kernel.setTimeoutEndpoint ec st vtid src = .ok st') :
    QueueLabelsFrame st st' := by
  obtain ⟨t, hT, -, rfl⟩ := setTimeoutEndpoint_ok_perform hStep
  exact threadSlotSet ec hInv hT _ _ _ _ _

theorem setIPCBufferOp (ec : CoreId) {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {callerTid : SeLe4n.ThreadId} {bufferCap? : Option SeLe4n.CPtr} {addr : SeLe4n.VAddr}
    (hInv : st.objects.invExt)
    (hStep : Architecture.IpcBufferValidation.setIPCBufferOp ec st vtid callerTid bufferCap? addr
      = .ok st') : QueueLabelsFrame st st' := by
  obtain ⟨c, s, t, hT, -, rfl⟩ := Architecture.IpcBufferValidation.setIPCBufferOp_ok_perform hStep
  unfold Architecture.IpcBufferValidation.setIPCBufferPerform
  exact (threadSlotSet ec hInv hT _ _ _ _ _).andThen fun hI =>
    updateTcb _ vtid.val (f := fun t => { t with ipcBuffer := addr }) hI fun _ => TcbWaitsKept.of_ipc rfl

theorem irqHandlerSetNotification {ec : CoreId} {line : Nat} {src : CSpaceAddr}
    {st st' : SystemState} (hB : reachableDeleteBundle st)
    (hStep : _root_.SeLe4n.Kernel.irqHandlerSetNotification ec line src st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  obtain ⟨-, st1, -, -, -, hZ, hC⟩ := irqHandlerSetNotification_ok hB.1.objects_invExt hStep
  exact (cspaceDeleteSlotZombie hB hZ).andThen fun hI => of_frame (RecordsFrame.cspaceCopy hI hC)

theorem irqHandlerClear {ec : CoreId} {line : Nat} {st st' : SystemState}
    (hB : reachableDeleteBundle st)
    (hStep : _root_.SeLe4n.Kernel.irqHandlerClear ec line st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  unfold _root_.SeLe4n.Kernel.irqHandlerClear at hStep
  split at hStep
  · cases hStep
  exact cspaceDeleteSlotZombie hB hStep

/-- **The thread restart** (seL4-MCS `restart`): a resume after the fault
retire; or `cancelIPC`, the fault retire and a resume that may decline; or
nothing. -/
theorem restartThreadOnCore {st st' : SystemState} {vtid : SeLe4n.ValidThreadId}
    {executingCore : CoreId} {sgi? : Option (CoreId × Concurrency.SgiKind)}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hHd : holdersNameTheirContexts st)
    (hNI : isIdleThreadId vtid.val = false)
    (h : Lifecycle.Suspend.restartThreadOnCore st vtid executingCore = .ok (st', sgi?)) :
    QueueLabelsFrame st st' := by
  rcases Lifecycle.Suspend.restartThreadOnCore_cases h with
    hRes | ⟨tcb, hT, hA, hB, hRes | ⟨rfl, -⟩⟩ | ⟨rfl, _⟩
  · have S := retirePendingFaultForResume_runQueueStage st vtid.val
    have hR1 := (S.1.links hInv hRQ).2
    exact (retirePendingFaultForResume st vtid.val hInv).andThen fun h' =>
      resumeThreadOnCore h' hR1 (hHd.retirePendingFaultForResume _ hInv)
        (S.2.1 none hInv hRQ hR1 hD) hRes
  · have S1 := restartCancel_runQueueEntryStage hNI hRings hT hA hB
    have F1 := restartCancel hInv hRings hT
    have hR1 := (S1.1.links hInv hRQ).2
    have hD1 := S1.2 hInv hRQ hR1 hD
    have hH1 := restartCancel_holdersNameTheirContexts (vtid := vtid) (tcb := tcb) hInv hHd
    have S2 := retirePendingFaultForResume_runQueueStage (Lifecycle.Suspend.restartCancel st vtid tcb) vtid.val
    have hR2 := (S2.1.links F1.invExt hR1).2
    exact (F1.andThen fun h' => retirePendingFaultForResume _ vtid.val h').andThen fun h' =>
      resumeThreadOnCore h' hR2 (hH1.retirePendingFaultForResume _ F1.invExt)
        (S2.2.1 none F1.invExt hR1 hR2 hD1) hRes
  · have F1 := restartCancel hInv hRings hT
    exact F1.andThen fun h' => retirePendingFaultForResume _ vtid.val h'
  · exact refl hInv

/-! ### The register operations (WS-SX SX74.1) -/

/-- The optional suspend of a register operation blocks no thread on an endpoint. -/
theorem suspendIf (b : Bool) {st : SystemState} {vtid : SeLe4n.ValidThreadId} {c : CoreId}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hNI : isIdleThreadId vtid.val = false) :
    QueueLabelsFrame st (Lifecycle.TcbRegisters.suspendIf b st vtid c) := by
  unfold Lifecycle.TcbRegisters.suspendIf
  split
  · cases hSus : Lifecycle.Suspend.suspendThreadOnCore st vtid c with
    | error e => exact refl hInv
    | ok pair =>
      obtain ⟨stU, sgiU⟩ := pair
      exact suspendThreadOnCore hInv hRings hRQ hD hNI hSus
  · exact refl hInv

/-- ...nor does the optional restart. -/
theorem restartIf (b : Bool) {st : SystemState} {vtid : SeLe4n.ValidThreadId} {c : CoreId}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hHd : holdersNameTheirContexts st)
    (hNI : isIdleThreadId vtid.val = false) :
    QueueLabelsFrame st (Lifecycle.TcbRegisters.restartIf b st vtid c) := by
  unfold Lifecycle.TcbRegisters.restartIf
  split
  · cases hRes : Lifecycle.Suspend.restartThreadOnCore st vtid c with
    | error e => exact refl hInv
    | ok pair =>
      obtain ⟨stU, sgiU⟩ := pair
      exact restartThreadOnCore hInv hRings hRQ hD hHd hNI hRes
  · exact refl hInv

/-- **The three register operations block no thread on an endpoint.** -/
theorem readRegistersOnCore {vtid : SeLe4n.ValidThreadId}
    {args : Architecture.SyscallArgDecode.ReadRegistersArgs} {c : CoreId} {st st' : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hNI : isIdleThreadId vtid.val = false)
    (h : Lifecycle.TcbRegisters.readRegistersOnCore vtid args c st = .ok st') :
    QueueLabelsFrame st st' := by
  unfold Lifecycle.TcbRegisters.readRegistersOnCore at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  exact (suspendIf args.suspendSource hInv hRings hRQ hD hNI).andThen fun hI =>
    of_frame (RecordsFrame.readRegistersReply _ _ _ _ hI)

theorem writeRegistersOnCore {vtid : SeLe4n.ValidThreadId}
    {args : Architecture.SyscallArgDecode.WriteRegistersArgs} {c : CoreId} {st st' : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hHd : holdersNameTheirContexts st)
    (hNI : isIdleThreadId vtid.val = false)
    (h : Lifecycle.TcbRegisters.writeRegistersOnCore vtid args c st = .ok st') :
    QueueLabelsFrame st st' := by
  unfold Lifecycle.TcbRegisters.writeRegistersOnCore at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine (of_frame (RecordsFrame.writeContext _ _ _ hInv)).trans
    (restartIf _ (RecordsFrame.writeContext _ _ _ hInv).invExt ?_ ?_ ?_ ?_ hNI)
  · exact waitRingsConsistent_updateTcb_keeping hInv hRings
      fun _ => ⟨rfl, WaitRing.SameRingFields.refl _, rfl⟩
  · exact ((writeContext_runQueueStage _ _ _).1.links hInv hRQ).2
  · have hR := writeContext_runQueueStage st vtid.val ?f
    exact hR.2.1 none hInv hRQ (hR.1.links hInv hRQ).2 hD
  · exact hHd.updateTcb _ _ hInv fun _ => rfl

theorem copyRegistersOnCore {dest src : SeLe4n.ValidThreadId}
    {args : Architecture.SyscallArgDecode.CopyRegistersArgs} {c : CoreId} {st st' : SystemState}
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRQ : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hHd : holdersNameTheirContexts st)
    (hNId : isIdleThreadId dest.val = false) (hNIs : isIdleThreadId src.val = false)
    (h : Lifecycle.TcbRegisters.copyRegistersOnCore dest src args c st = .ok st') :
    QueueLabelsFrame st st' := by
  unfold Lifecycle.TcbRegisters.copyRegistersOnCore at h
  split at h; · cases h
  split at h <;> try cases h
  split at h; · cases h
  cases h
  have S1 := suspendIf_runQueueEntryStage args.suspendSource (vtid := src) (c := c) hNIs hRings
  have hR1 := (S1.1.links hInv hRQ).2
  have hD1 := S1.2 hInv hRQ hR1 hD
  obtain ⟨hI1, hH1, hRg1⟩ :=
    suspendIf_restartFacts args.suspendSource (c := c) hInv hRQ hD hNIs hHd hRings
  have F2 := (suspendIf args.suspendSource (vtid := src) (c := c) hInv hRings hRQ hD hNIs).trans
    (restartIf args.resumeTarget (vtid := dest) (c := c) hI1 hRg1 hR1 hD1 hH1 hNId)
  have FB := F2.trans (of_frame (RecordsFrame.writeRunningBank _ c dest.val
    (fun rf => Architecture.UserContext.copyUserRegisters
      (Lifecycle.TcbRegisters.contextOf
        (Lifecycle.TcbRegisters.restartIf args.resumeTarget
          (Lifecycle.TcbRegisters.suspendIf args.suspendSource st src c) dest c) src.val)
      rf args.transferFrame args.transferInteger) F2.invExt))
  have F3 := FB.trans (of_frame (RecordsFrame.writeContext _ dest.val
    (fun rf => Architecture.UserContext.copyUserRegisters
      (Lifecycle.TcbRegisters.contextOf
        (Lifecycle.TcbRegisters.restartIf args.resumeTarget
          (Lifecycle.TcbRegisters.suspendIf args.suspendSource st src c) dest c) src.val)
      rf args.transferFrame args.transferInteger) FB.invExt))
  split
  · exact F3.trans (of_frame (RecordsFrame.markReschedulePendingOnCore _ c F3.invExt))
  · exact F3

end QueueLabelsFrame

open Architecture.RegisterDecode
open Architecture.SyscallArgDecode

/-- **Every capability-only arm is a waiters' frame**: none blocks a thread on an
endpoint. -/
theorem dispatchCapabilityOnly_queueLabelsFrame
    (decoded : SyscallDecodeResult) (cap : Capability) (tid : SeLe4n.ThreadId)
    (executingCore : CoreId) (k : Kernel Unit) (st st' : SystemState)
    (hArm : dispatchCapabilityOnly decoded cap tid executingCore = some k)
    (hNB : ∀ o, decoded.operation = .tcbBindNotification → cap.target ≠ .object o)
    (hNA : ∀ pool, decoded.operation = .asidPoolAssign → cap.target ≠ .asidPool pool)
    (hNP : decoded.operation ≠ .tcbSetPriority) (hNM : decoded.operation ≠ .tcbSetMCPriority)
    (hB : reachableDeleteBundle st) (hD : st.currentDequeuedUnique)
    (hHd : holdersNameTheirContexts st) (hReady : st.retypeReady)
    (hStep : k st = .ok ((), st')) :
    QueueLabelsFrame st st' := by
  have hInv := hB.1.objects_invExt
  have hRings := hB.1.waitRingsConsistent
  have hRq := hB.1.runQueueRefined
  unfold dispatchCapabilityOnly at hArm
  cases hSy : decoded.operation <;> simp only [hSy] at hArm <;> try cases hArm
  case cspaceDelete =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeCSpaceDeleteArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact QueueLabelsFrame.cspaceDeleteSlotZombie hB hStep
    all_goals try cases hStep
  case cspaceRevoke =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeCSpaceDeleteArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact QueueLabelsFrame.cspaceRevokeCdtFinalising hB hStep
    all_goals try cases hStep
  case mintReplyCap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object cnodeId =>
      try dsimp only [] at hStep
      cases hDec : decodeMintReplyCapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          split at hStep
          · cases hStep
          exact QueueLabelsFrame.of_frame (RecordsFrame.mintReplyCapWithCdt hInv hStep)
    all_goals try cases hStep
  case untypedRetype =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object _ =>
      exact QueueLabelsFrame.untypedRetypeFromCap hInv hReady hStep
    all_goals try cases hStep
  case vspaceMap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodePageMapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok words =>
          simp only [hDec] at hStep
          cases hX : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with
          | none => simp only [hX] at hStep; cases hStep
          | some rootCPtr =>
            simp only [hX] at hStep
            cases hOps : resolvePageMapOperands tid decoded.capAddr rootCPtr cap words st with
            | error e => simp only [hOps] at hStep; cases hStep
            | ok p =>
              obtain ⟨_, args⟩ := p
              simp only [hOps] at hStep
              exact QueueLabelsFrame.vspaceMapOrRemapFromFrameCap hInv hStep
    all_goals try cases hStep
  case vspaceUnmap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hR : resolveCallerCapSlot tid decoded.capAddr (operationRequiredRight .vspaceUnmap) st with
      | error e => simp only [hR] at hStep; cases hStep
      | ok r =>
          obtain ⟨slot, _, _⟩ := r
          simp only [hR] at hStep
          exact QueueLabelsFrame.vspaceUnmapFrameCap hInv hStep
    all_goals try cases hStep
  case vspaceCleanData | vspaceInvalidateData | vspaceCleanInvalidateData
      | vspaceUnifyInstruction =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodeCacheFlushArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          exact QueueLabelsFrame.of_frame (RecordsFrame.cacheFlushStep hInv (Architecture.vspaceFlush_step hStep))
    all_goals try cases hStep
  case pageCleanData | pageInvalidateData | pageCleanInvalidateData | pageUnifyInstruction =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodeCacheFlushArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          exact QueueLabelsFrame.of_frame (RecordsFrame.cacheFlushStep hInv (Architecture.pageFlush_step hStep))
    all_goals try cases hStep
  case pageGetAddress =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hC : Architecture.pageGetAddressOnCore oid executingCore st with
      | error e => simp only [hC] at hStep; cases hStep
      | ok stC =>
          simp only [hC] at hStep
          cases hStep
          exact QueueLabelsFrame.of_frame (RecordsFrame.pageGetAddressOnCore hInv hC)
    all_goals try cases hStep
  case untypedDescribe =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hC : Lifecycle.ObjectQueries.untypedDescribeOnCore oid cap.freeIndexWord executingCore st with
      | error e => simp only [hC] at hStep; cases hStep
      | ok stC =>
          simp only [hC] at hStep
          cases hStep
          exact QueueLabelsFrame.of_frame (RecordsFrame.untypedDescribeOnCore hInv hC)
    all_goals try cases hStep
  case cnodeSlotOccupied =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object oid =>
      try dsimp only [] at hStep
      cases hDec : decodeCSpaceDeleteArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
        simp only [hDec] at hStep
        cases hC : Lifecycle.ObjectQueries.cnodeSlotOccupiedOnCore oid args.targetSlot executingCore st with
        | error e => simp only [hC] at hStep; cases hStep
        | ok stC =>
            simp only [hC] at hStep
            cases hStep
            exact QueueLabelsFrame.of_frame (RecordsFrame.cnodeSlotOccupiedOnCore hInv hC)
    all_goals try cases hStep
  case schedContextConfigure =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case schedControl core =>
      try dsimp only [] at hStep
      rcases hXc : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with _ | scCPtr
      · simp only [hXc] at hStep; cases hStep
      simp only [hXc] at hStep
      cases hVal : resolveSchedControlConfigureTarget tid core.toNat scCPtr decoded.msgInfo.length st with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hDec : decodeSchedContextConfigureArgsChecked decoded with
          | error e => simp only [hDec] at hStep; cases hStep
          | ok args =>
              simp only [hDec] at hStep
              split at hStep
              · exact QueueLabelsFrame.of_frame (RecordsFrame.schedControlConfigure_of_dequeued hInv hRq hD hStep)
              · cases hStep
    all_goals try cases hStep
  case schedContextBind =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hN : resolveSchedContextBindNotificationCode tid
          (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
      | succ k =>
          simp only [hN] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextBindNotification hInv hStep)
      | zero =>
          simp only [hN] at hStep
          cases hRes : resolveSchedContextBindThread tid (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok vThreadId =>
              simp only [hRes] at hStep
              cases hVal : validateObjIdArg scId with
              | error e => simp only [hVal] at hStep; cases hStep
              | ok vScId =>
                  simp only [hVal] at hStep
                  exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextBind hInv hRq hStep)
    all_goals try cases hStep
  case schedContextUnbind =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hDec : decodeSchedContextUnbindArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              cases hUn : SchedContextOps.schedContextUnbindAllOnCore vScId
                  executingCore st with
              | error e => simp only [hUn] at hStep; cases hStep
              | ok pair =>
                  obtain ⟨stU, sgiU⟩ := pair
                  simp only [hUn] at hStep
                  cases hStep
                  exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextUnbindAllOnCore_of_dequeued hInv hRq hD hUn)
    all_goals try cases hStep
  case schedContextUnbindObject =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hN : resolveSchedContextBindNotificationCode tid
          (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
      | succ k =>
          simp only [hN] at hStep
          cases hVal : validateObjIdArg scId with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vScId =>
              simp only [hVal] at hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextUnbindNotificationObject hInv hStep)
      | zero =>
          simp only [hN] at hStep
          cases hRes : resolveSchedContextBindThread tid (schedContextBindArgsOf st tid decoded.msgInfo.extraCaps) st with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok vThreadId =>
              simp only [hRes] at hStep
              cases hVal : validateObjIdArg scId with
              | error e => simp only [hVal] at hStep; cases hStep
              | ok vScId =>
                  simp only [hVal] at hStep
                  cases hUn : SchedContextOps.schedContextUnbindThreadObjectOnCore vScId
                      vThreadId.val executingCore st with
                  | error e => simp only [hUn] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hUn] at hStep
                      cases hStep
                      exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextUnbindThreadObjectOnCore_of_dequeued hInv hRq hD hUn)
    all_goals try cases hStep
  case schedContextConsumed =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hVal : validateObjIdArg scId with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hC : schedContextConsumedOnCore (SeLe4n.SchedContextId.ofObjId vScId.val)
              executingCore st with
          | error e => simp only [hC] at hStep; cases hStep
          | ok stC =>
              simp only [hC] at hStep
              cases hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextConsumedOnCore hInv hC)
    all_goals try cases hStep
  case schedContextYieldTo =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object scId =>
      try dsimp only [] at hStep
      cases hVal : validateObjIdArg scId with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vScId =>
          simp only [hVal] at hStep
          cases hC : SchedContextOps.schedContextYieldToOnCore
              (SeLe4n.SchedContextId.ofObjId vScId.val) executingCore st with
          | error e => simp only [hC] at hStep; cases hStep
          | ok stC =>
              simp only [hC] at hStep
              cases hStep
              exact QueueLabelsFrame.of_frame (RecordsFrame.schedContextYieldToOnCore_of_dequeued hInv hRq hD hC)
    all_goals try cases hStep
  case irqHandlerAck =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line =>
      rw [Architecture.irqHandlerAck_ok hStep]
      have hO := Architecture.setInterruptLineMask_objects st line.toNat false
      exact QueueLabelsFrame.of_objects_eq hInv hO
    all_goals try cases hStep
  case irqControlGet =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqControl => exact QueueLabelsFrame.of_frame (RecordsFrame.irqControlGetFromCap hInv hStep)
    all_goals try cases hStep
  case asidControlMakePool =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case asidControl =>
      obtain ⟨_, _, _, _, _, -, -, -, -, hA⟩ := asidControlMakePoolFromCap_ok hStep
      exact QueueLabelsFrame.asidControlMakePool hInv hReady hA
    all_goals try cases hStep
  case irqHandlerSetNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line =>
      obtain ⟨_, _, _, hS⟩ := irqHandlerSetNotificationFromCap_ok tid executingCore line.toNat _ st st' hStep
      exact QueueLabelsFrame.irqHandlerSetNotification hB hS
    all_goals try cases hStep
  case irqHandlerClear =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case irqHandler line => exact QueueLabelsFrame.irqHandlerClear hB hStep
    all_goals try cases hStep
  case tcbBindNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object o => exact absurd hTgt (hNB o hSy)
    all_goals try cases hStep
  case tcbUnbindNotification =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object tcbObjId =>
      try dsimp only [] at hStep
      cases hUn : unbindNotification (⟨tcbObjId.word⟩ : SeLe4n.ThreadId) st with
      | error e => simp only [hUn] at hStep; cases hStep
      | ok pair =>
          obtain ⟨u, stU⟩ := pair; cases u
          simp only [hUn] at hStep
          cases hStep
          exact QueueLabelsFrame.of_coreFrame (RecordsCoreFrame.unbindNotification hInv hUn)
            (NtfnLabelsKept.unbindNotification hInv hUn)
            (EndpointQueueLabelsKept.unbindNotification hInv hUn).linked
    all_goals try cases hStep
  case tcbSuspend =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSuspendArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hSus : Lifecycle.Suspend.suspendThreadOnCore st vtid
                  executingCore with
              | error e => simp only [hSus] at hStep; cases hStep
              | ok pair =>
                  obtain ⟨stU, sgiU⟩ := pair
                  simp only [hSus] at hStep
                  cases hStep
                  exact QueueLabelsFrame.suspendThreadOnCore hInv hRings hRq hD
                    (validateThreadIdArg_ok_val_not_idle hVal) hSus
    all_goals try cases hStep
  case tcbResume =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeResumeArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vtid =>
          simp only [hVal] at hStep
          cases hRes : Lifecycle.Suspend.restartThreadOnCore st vtid executingCore with
          | error e => simp only [hRes] at hStep; cases hStep
          | ok pair =>
              obtain ⟨stU, sgiU⟩ := pair
              simp only [hRes] at hStep
              cases hStep
              exact QueueLabelsFrame.restartThreadOnCore hInv hRings hRq hD hHd
                (validateThreadIdArg_ok_val_not_idle hVal) hRes
    all_goals try cases hStep
  case tcbReadRegisters =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      rename_i vtid hVal
      split at hStep
      · rename_i hOp; cases hStep
        exact QueueLabelsFrame.readRegistersOnCore hInv hRings hRq hD
          (validateThreadIdArg_ok_val_not_idle hVal) hOp
      · cases hStep
    all_goals try cases hStep
  case tcbWriteRegisters =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      rename_i vtid hVal
      split at hStep
      · rename_i hOp; cases hStep
        exact QueueLabelsFrame.writeRegistersOnCore hInv hRings hRq hD hHd
          (validateThreadIdArg_ok_val_not_idle hVal) hOp
      · cases hStep
    all_goals try cases hStep
  case tcbCopyRegisters =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep
      · cases hStep
      · cases hStep
      · rename_i dest src hVd hVs
        split at hStep
        · rename_i hOp; cases hStep
          exact QueueLabelsFrame.copyRegistersOnCore hInv hRings hRq hD hHd
            (validateThreadIdArg_ok_val_not_idle hVd) (validateThreadIdArg_ok_val_not_idle hVs) hOp
        · cases hStep
    all_goals try cases hStep
  case tcbSetPriority => exact absurd hSy hNP
  case tcbSetMCPriority => exact absurd hSy hNM
  case tcbSetIPCBuffer =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetIPCBufferArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hSet : Architecture.IpcBufferValidation.setIPCBufferOp executingCore st
                  vtid tid (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0)
                  args.bufferAddr with
              | error e => simp only [hSet] at hStep; cases hStep
              | ok stU =>
                  simp only [hSet] at hStep
                  cases hStep
                  exact QueueLabelsFrame.setIPCBufferOp executingCore hInv hSet
    all_goals try cases hStep
  case tcbSetTimeoutEndpoint =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hVal : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
      | error e => simp only [hVal] at hStep; cases hStep
      | ok vtid =>
          simp only [hVal] at hStep
          cases hR : resolveSetTimeoutEndpoint tid decoded.msgInfo.extraCaps st with
          | error e => simp only [hR] at hStep; cases hStep
          | ok th =>
              simp only [hR] at hStep
              cases hSet : setTimeoutEndpoint executingCore st vtid th with
              | error e => simp only [hSet] at hStep; cases hStep
              | ok stU =>
                  simp only [hSet] at hStep
                  cases hStep
                  exact QueueLabelsFrame.setTimeoutEndpoint executingCore hInv hSet
    all_goals try cases hStep
  case tcbSetAffinity =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodeSetAffinityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hAff : decodeAffinity args.affinityRaw with
              | error e => simp only [hAff] at hStep; cases hStep
              | ok affinity =>
                  simp only [hAff] at hStep
                  cases hSet : setThreadCpuAffinityOnCore st vtid affinity
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsFrame.of_frame (RecordsFrame.setThreadCpuAffinityOnCore_of_dequeued hInv hRq hD hSet)
    all_goals try cases hStep
  case tcbSetSpace =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodeSetSpaceArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hVal : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
          | error e => simp only [hVal] at hStep; cases hStep
          | ok vtid =>
              simp only [hVal] at hStep
              cases hR : resolveSetSpace tid decoded.msgInfo.extraCaps args st with
              | error e => simp only [hR] at hStep; cases hStep
              | ok p =>
                  obtain ⟨cn, vr, fh⟩ := p
                  simp only [hR] at hStep
                  cases hSet : copyThreadSpacesZombie executingCore st vtid cn vr args.cspaceRootData fh with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok stU =>
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsFrame.copyThreadSpacesZombie executingCore hB hSet
    all_goals try cases hStep
  case pageTableMap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : Architecture.SyscallArgDecode.decodePageTableMapArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hX : callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0 with
          | none => simp only [hX] at hStep; cases hStep
          | some rootCPtr =>
            simp only [hX] at hStep
            cases hR : resolveCallerCapObject tid rootCPtr (some .write) st with
            | error e => simp only [hR] at hStep; cases hStep
            | ok p =>
                obtain ⟨_, rootId⟩ := p
                simp only [hR] at hStep
                exact QueueLabelsFrame.pageTableMap hInv hStep
    all_goals try cases hStep
  case pageTableUnmap =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      exact QueueLabelsFrame.pageTableUnmap hInv hStep
    all_goals try cases hStep
  case asidPoolAssign =>
    cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case asidPool pool => exact absurd hTgt (hNA pool hSy)
    all_goals try cases hStep

/-- WS-WQ: **the priority arms keep the queue labels**: a waiter's re-sort
rejoins its ring under the label its wait carries, which the stage's own
pre-state supplies (`QueueLabelsStage.reprioritiseThread`). -/
theorem dispatchCapabilityOnly_priority_queueLabelsStage (ctx : LabelingContext)
    (decoded : SyscallDecodeResult) (cap : Capability) (tid : SeLe4n.ThreadId)
    (executingCore : CoreId) (k : Kernel Unit) (st st' : SystemState)
    (hArm : dispatchCapabilityOnly decoded cap tid executingCore = some k)
    (hP : decoded.operation = .tcbSetPriority ∨ decoded.operation = .tcbSetMCPriority)
    (hInv : st.objects.invExt) (hRings : waitRingsConsistent st) (hRq : st.runQueueRefined)
    (hD : st.currentDequeuedUnique) (hStep : k st = .ok ((), st')) :
    QueueLabelsStage ctx st st' := by
  unfold dispatchCapabilityOnly at hArm
  rcases hP with hSy | hSy <;> simp only [hSy] at hArm <;> cases hArm
  · cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetPriorityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hValC : resolvePriorityAuthority st tid
              (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0) with
          | error e => simp only [hValC] at hStep; cases hStep
          | ok vCallerTid =>
              simp only [hValC] at hStep
              cases hValT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
              | error e => simp only [hValT] at hStep; cases hStep
              | ok vTargetTid =>
                  simp only [hValT] at hStep
                  cases hSet : SchedContext.PriorityManagement.setPriorityOnCore st
                      vCallerTid vTargetTid (Priority.ofNat args.newPriority)
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsStage.setPriorityOnCore hInv hRings hRq hD hSet
    all_goals try cases hStep
  · cases hTgt : cap.target <;> simp only [hTgt] at hStep
    case object objId =>
      try dsimp only [] at hStep
      cases hDec : decodeSetMCPriorityArgs decoded with
      | error e => simp only [hDec] at hStep; cases hStep
      | ok args =>
          simp only [hDec] at hStep
          cases hValC : resolvePriorityAuthority st tid
              (callerExtraCapAddr? st tid decoded.msgInfo.extraCaps 0) with
          | error e => simp only [hValC] at hStep; cases hStep
          | ok vCallerTid =>
              simp only [hValC] at hStep
              cases hValT : validateThreadIdArg (⟨objId.word⟩ : ThreadId) with
              | error e => simp only [hValT] at hStep; cases hStep
              | ok vTargetTid =>
                  simp only [hValT] at hStep
                  cases hSet : SchedContext.PriorityManagement.setMCPriorityOnCore st
                      vCallerTid vTargetTid (Priority.ofNat args.newMCP)
                      executingCore with
                  | error e => simp only [hSet] at hStep; cases hStep
                  | ok pair =>
                      obtain ⟨stU, sgiU⟩ := pair
                      simp only [hSet] at hStep
                      cases hStep
                      exact QueueLabelsStage.setMCPriorityOnCore hInv hRings hRq hD hSet
    all_goals try cases hStep

end SeLe4n.Kernel
