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
reply's pop returned off its core.  The take carries that step as words:
whether it is a reply-receive's leg (`rr`), whether the pop returned a context
(`dn`) and its holder.  `receiveCallMidW` is the middle of a
linked caller's take, `receiveOtherPostW` the step after every other take, and
`receiveRendezvousHandoffG` the specification's hand-off they are written
from.  On a plain receive (`rr` false) each is the plain receive's, by `rfl`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model SeLe4n.Kernel.Concurrency

/-- **The middle of a linked caller's take**, between the take's writes and the
delivery: the lend of the caller's context `scId` where
`donating` (migrating its replenishments from `donorHome` to `doneeHome`).
Where the take is a reply-receive's receive leg (`rr`), the holder of the
context the reply's pop returned (`dn`) is first taken off its core unless it
is the receiver.
On a plain receive (`rr` false) it is the lend alone. -/
@[inline] def receiveCallMidW (rr dn : Bool) (holder : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) (donating : Bool) : SystemState :=
  let X1 := if rr && dn && !decide (holder = receiver) then descheduleAtPlacement X holder else X
  if donating then
    migrateSchedContextReplenishment (donateSchedContextInPlace X1 s receiver scId) scId
      donorHome doneeHome
  else X1

/-- On a plain receive the middle of a take that lends nothing is nothing. -/
theorem receiveCallMidW_false_noLend (dn : Bool) (holder : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) :
    receiveCallMidW false dn holder X s receiver scId donorHome doneeHome false = X := rfl

/-- On a plain receive the middle of a take that lends is the lend. -/
theorem receiveCallMidW_false_lend (dn : Bool) (holder : SeLe4n.ThreadId) (X : SystemState)
    (s receiver : SeLe4n.ThreadId) (scId : SeLe4n.SchedContextId)
    (donorHome doneeHome : CoreId) :
    receiveCallMidW false dn holder X s receiver scId donorHome doneeHome true =
      migrateSchedContextReplenishment (donateSchedContextInPlace X s receiver scId) scId
        donorHome doneeHome := rfl

/-- **The step after a take that dequeued no linked caller**: on a
reply-receive's receive leg (`rr`), the holder of the context the reply's pop
returned (`dn`) taken off its core; nothing on a plain receive. -/
@[inline] def receiveOtherPostW (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (st : SystemState) : SystemState :=
  if rr then
    (if dn then descheduleAtPlacement st holder else st)
  else st

/-- **The receive's hand-off after its take, for either receive leg.**  On a
plain receive (`rr` false) it is `applyReceiveRendezvousDonation`.  On a
reply-receive's receive leg it is the post-receive half
(`replyRecvPostReceiveDonation`): where the take dequeued a linked caller, its
context lent to the receiver on the state with the pop's holder taken off its
core unless it is the receiver; otherwise `receiveOtherPostW`. -/
noncomputable def receiveRendezvousHandoffG (rr dn : Bool) (holder : SeLe4n.ThreadId) (st : SystemState)
    (receiver dequeued : SeLe4n.ThreadId) : Except KernelError SystemState :=
  if rr then
    if rendezvousDequeuedCall st dequeued then
      applyRendezvousCallDonation
        (if dn && !decide (holder = receiver) then descheduleAtPlacement st holder else st)
        receiver dequeued
    else .ok (receiveOtherPostW true dn holder st)
  else applyReceiveRendezvousDonation st receiver dequeued

/-- On a plain receive the hand-off is the receive's. -/
theorem receiveRendezvousHandoffG_false (dn : Bool) (holder : SeLe4n.ThreadId)
    (st : SystemState) (receiver dequeued : SeLe4n.ThreadId) :
    receiveRendezvousHandoffG false dn holder st receiver dequeued =
      applyReceiveRendezvousDonation st receiver dequeued := rfl

/-- **A take that dequeued no linked caller hands off `receiveOtherPostW`.** -/
theorem receiveRendezvousHandoffG_of_no_call (rr dn : Bool) (holder : SeLe4n.ThreadId)
    (st : SystemState) (receiver dequeued : SeLe4n.ThreadId)
    (h : rendezvousDequeuedCall st dequeued = false) :
    receiveRendezvousHandoffG rr dn holder st receiver dequeued =
      .ok (receiveOtherPostW rr dn holder st) := by
  unfold receiveRendezvousHandoffG
  cases rr
  · rw [ite_eq_right Bool.false_ne_true, applyReceiveRendezvousDonation_of_no_call _ _ _ h]; rfl
  · rw [ite_eq_left rfl, h]; rfl

end SeLe4n.Kernel
