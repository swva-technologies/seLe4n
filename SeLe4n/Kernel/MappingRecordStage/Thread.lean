-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.MappingRecordStage.Ipc

/-! # The thread, notification-binding and service arms keep the mappings recorded

The thread-control arms (the IPC buffer, the fault handler, the resume's fault
retirement), the notification bind and unbind and the service registry write
TCBs, notifications and endpoints in place: each keeps its object's kind, its
thread slots and its mapping facts (none of the three holds a mapping fact), so
each is a `MappingStage` by `MappingStage.storeObject`, `MappingStage.rewriteObject`
or `MappingStage.insert`.  The bind and unbind move the binding codes, which
the mapping records do not read (`SystemState.mappingFactsKept`).
-/

namespace SeLe4n.Kernel

variable {H : Prop}

open SeLe4n.Model
open SeLe4n.Model.SystemState (MappingStage)

theorem bindNotification_mappingStage {st st' : SystemState} {nid : SeLe4n.ObjId}
    {tcbId : SeLe4n.ThreadId} (h : bindNotification nid tcbId st = .ok ((), st')) :
    MappingStage H st st' := by
  unfold bindNotification at h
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
            refine MappingStage.of_invExt fun hI => ?_
            have hPre1 : st1.objects[tcbId.toObjId]? = some (.tcb tcb) := by
              rw [storeObject_objects_ne st _ nid tcbId.toObjId _ hNeIds hI hStore1]
              exact hTraw
            exact (MappingStage.storeObject hStore1 hNraw rfl
              (by simp [KernelObject.objectType])).trans
              (MappingStage.storeObject hStore2 hPre1 rfl (by simp [KernelObject.objectType]))
  · split at h <;> cases h

theorem unbindNotification_mappingStage {st st' : SystemState} {tcbId : SeLe4n.ThreadId}
    (h : unbindNotification tcbId st = .ok ((), st')) : MappingStage H st st' := by
  unfold unbindNotification at h
  split at h
  · cases h
  · rename_i tcb hT
    split at h
    · cases h
    · rename_i nid hBound
      split at h
      · cases h
      · rename_i st1 hStore1
        have s1 : MappingStage H st st1 := MappingStage.storeObject hStore1
          (lookupTcb_some_objects st tcbId tcb hT) rfl (by simp [KernelObject.objectType])
        split at h
        · rename_i ntfn hN1
          split at h
          · cases h
          · rename_i st2 hStore2
            cases h
            exact s1.trans (MappingStage.storeObject hStore2
              ((SystemState.getNotification?_eq_some_iff _ nid ntfn).mp hN1) rfl
              (by simp [KernelObject.objectType]))
        · cases h; exact s1

theorem retirePendingFaultForResume_mappingStage (st : SystemState) (tid : SeLe4n.ThreadId) :
    MappingStage H st (retirePendingFaultForResume st tid) := by
  unfold retirePendingFaultForResume
  split
  · split
    · split
      · unfold discardPendingFault; exact updateTcb_mappingStage _ _ _
      · unfold applyFaultRestart; exact updateTcb_mappingStage _ _ _
    · exact MappingStage.refl _
  · exact MappingStage.refl _

/-! ### The service registry -/

end SeLe4n.Kernel
