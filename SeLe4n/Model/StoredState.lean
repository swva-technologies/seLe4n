/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Model.State

/-! The state an object store leaves.  `storeObject` never refuses, so a
proof can name the state it leaves and rewrite the store to `.ok` of it. -/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- WS-ZA ZA5.4: the state a store leaves — `storeObject` never refuses. -/
@[inline] def storedState (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    SystemState :=
  match storeObject id obj st with
  | .ok ((), st') => st'
  | .error _ => st

theorem storeObject_eq_storedState (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    storeObject id obj st = .ok ((), storedState id obj st) := rfl

/-- **A store over a thread's own record is that thread's rewrite in place**:
the object table takes the new record at the id and every ghost the store
maintains is left as it is, the id already holding a thread. -/
theorem storedState_tcb_eq_updateTcb {st : SystemState} {tid : SeLe4n.ThreadId} {t : TCB}
    (h : st.getTcb? tid = some t) (f : TCB → TCB) :
    storedState tid.toObjId (.tcb (f t)) st = st.updateTcb tid f := by
  have hO := (SystemState.getTcb?_eq_some_iff st tid t).mp h
  rw [SystemState.updateTcb_eq_of_some h]
  unfold storedState storeObject
  simp only [hO, Option.isSome_some, ↓reduceIte, storeKeepsKind, KernelObject.objectType,
    beq_self_eq_true]

/-- A store over a scheduling context's own record is that context's rewrite
in place, as `storedState_tcb_eq_updateTcb` is a thread's. -/
theorem storedState_schedContext_eq_updateSchedContext {st : SystemState}
    {scId : SeLe4n.SchedContextId} {sc : SchedContext} (h : st.getSchedContext? scId = some sc)
    (f : SchedContext → SchedContext) :
    storedState scId.toObjId (.schedContext (f sc)) st = st.updateSchedContext scId f := by
  have hO := (SystemState.getSchedContext?_eq_some_iff st scId sc).mp h
  rw [SystemState.updateSchedContext_eq_of_some h]
  unfold storedState storeObject
  simp only [hO, Option.isSome_some, ↓reduceIte, storeKeepsKind, KernelObject.objectType,
    beq_self_eq_true]

end SeLe4n.Kernel
