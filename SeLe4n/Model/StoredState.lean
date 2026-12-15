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

end SeLe4n.Kernel
