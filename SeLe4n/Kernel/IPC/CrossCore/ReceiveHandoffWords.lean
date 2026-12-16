/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.DeliveredInPlace
import SeLe4n.Kernel.IPC.Operations.DonationInPlace

/-!
# The steps around a receive's take, as words

One compiled take serves the plain receive and the reply-receive's receive leg
(seL4's `handleReplyRecv` runs `receiveIPC` after the reply).  The two differ
only after the take: the reply-receive takes the holder of the context the
reply's pop returned off its core and walks the priority chain from the
reply's recorded server.  The take carries those steps as words: whether it is
a reply-receive's leg (`rr`), whether the pop returned a context (`dn`), its
holder and the recorded server (`rs`).  `receiveCallMidW` is the middle of a
linked caller's take, `receiveOtherPostW` the step after every other take, and
`receiveRendezvousHandoffG` the specification's hand-off they are written
from.  On a plain receive (`rr` false) each is the plain receive's, by `rfl`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency

/-- **The middle of a linked caller's take**, between the take's writes and the
receiver's priority walk: the lend of the caller's context `scId` where
`donating` (migrating its replenishments from `donorHome` to `doneeHome`).
Where the take is a reply-receive's receive leg (`rr`), the holder of the
context the reply's pop returned (`dn`) is first taken off its core unless it
is the receiver, and the chain walk from the reply's recorded server `rs` runs
after the lend, before the receiver's own walk, unless `rs` is the receiver.
On a plain receive (`rr` false) it is the lend alone. -/
@[inline] def receiveCallMidW (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (donating : Bool) : SystemState :=
  let X1 := if rr && dn && !decide (holder = receiver) then descheduleAtPlacement X holder else X
  let Y0 := if donating then
      migrateSchedContextReplenishment (donateSchedContextInPlace X1 s receiver scId) scId
        donorHome doneeHome
    else X1
  if rr && !(rs == receiver) then (PriorityInheritance.propagatePipChainCrossCore Y0 rs core).1
  else Y0

/-- On a plain receive the middle of a take that lends nothing is nothing. -/
theorem receiveCallMidW_false_noLend (dn : Bool) (holder rs : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) :
    receiveCallMidW false dn holder rs X s receiver scId donorHome doneeHome core false = X := rfl

/-- On a plain receive the middle of a take that lends is the lend. -/
theorem receiveCallMidW_false_lend (dn : Bool) (holder rs : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) :
    receiveCallMidW false dn holder rs X s receiver scId donorHome doneeHome core true =
      migrateSchedContextReplenishment (donateSchedContextInPlace X s receiver scId) scId
        donorHome doneeHome := rfl

/-- **The step after a take that dequeued no linked caller**: on a
reply-receive's receive leg (`rr`), the holder of the context the reply's pop
returned (`dn`) taken off its core, then the chain walk from the reply's
recorded server `rs`; nothing on a plain receive. -/
@[inline] def receiveOtherPostW (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (core : CoreId)
    (st : SystemState) : SystemState :=
  if rr then
    (PriorityInheritance.propagatePipChainCrossCore
      (if dn then descheduleAtPlacement st holder else st) rs core).1
  else st

/-- On a plain receive the middle of a linked caller's take is the lend alone. -/
theorem receiveCallMidW_false (dn : Bool) (holder rs : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome core : CoreId) (donating : Bool) :
    receiveCallMidW false dn holder rs X s receiver scId donorHome doneeHome core donating =
      if donating then
        migrateSchedContextReplenishment (donateSchedContextInPlace X s receiver scId) scId
          donorHome doneeHome
      else X := rfl

/-- On a plain receive nothing follows a take that dequeued no linked caller. -/
theorem receiveOtherPostW_false (dn : Bool) (holder rs : SeLe4n.ThreadId) (core : CoreId)
    (st : SystemState) : receiveOtherPostW false dn holder rs core st = st := rfl

/-- **The receive's hand-off after its take, for either receive leg.**  On a
plain receive (`rr` false) it is `applyReceiveRendezvousHandoff`.  On a
reply-receive's receive leg it is the post-receive half and the priority
hand-off (`replyRecvPostReceiveDonation`, `applyReceiveLegPipHandoff`): where
the take dequeued a linked caller, its context lent to the receiver on the
state with the pop's holder taken off its core unless it is the receiver, the
walk from the recorded server `rs`, then the receiver's own walk unless `rs` is
the receiver; otherwise `receiveOtherPostW`. -/
noncomputable def receiveRendezvousHandoffG (rr dn : Bool) (holder rs : SeLe4n.ThreadId) (st : SystemState)
    (receiver dequeued : SeLe4n.ThreadId) (core : CoreId) : Except KernelError SystemState :=
  if rr then
    if rendezvousDequeuedCall st dequeued then
      match applyRendezvousCallDonation
          (if dn && !decide (holder = receiver) then descheduleAtPlacement st holder else st)
          receiver dequeued with
      | .error e => .error e
      | .ok st2 =>
        let Y := (PriorityInheritance.propagatePipChainCrossCore st2 rs core).1
        .ok (if rs == receiver then Y
          else (PriorityInheritance.propagatePipChainCrossCore Y receiver core).1)
    else .ok (receiveOtherPostW true dn holder rs core st)
  else applyReceiveRendezvousHandoff st receiver dequeued core

/-- On a plain receive the hand-off is the receive's. -/
theorem receiveRendezvousHandoffG_false (dn : Bool) (holder rs : SeLe4n.ThreadId)
    (st : SystemState) (receiver dequeued : SeLe4n.ThreadId) (core : CoreId) :
    receiveRendezvousHandoffG false dn holder rs st receiver dequeued core =
      applyReceiveRendezvousHandoff st receiver dequeued core := rfl

/-- **A take that dequeued no linked caller hands off `receiveOtherPostW`.** -/
theorem receiveRendezvousHandoffG_of_no_call (rr dn : Bool) (holder rs : SeLe4n.ThreadId)
    (st : SystemState) (receiver dequeued : SeLe4n.ThreadId) (core : CoreId)
    (h : rendezvousDequeuedCall st dequeued = false) :
    receiveRendezvousHandoffG rr dn holder rs st receiver dequeued core =
      .ok (receiveOtherPostW rr dn holder rs core st) := by
  unfold receiveRendezvousHandoffG
  cases rr
  · rw [if_neg Bool.false_ne_true, applyReceiveRendezvousHandoff_of_no_call _ _ _ _ h]; rfl
  · rw [if_pos rfl, h]; rfl

end SeLe4n.Kernel
