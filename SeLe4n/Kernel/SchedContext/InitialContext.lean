-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.SchedContext.Operations
import SeLe4n.Kernel.Scheduler.Operations.InitialThreadStart

/-! # An initial thread's scheduling context (WS-SX SX62.1)

seL4-MCS's boot gives its initial thread a scheduling context before making it
runnable: `create_initial_thread` allocates the context from the root server's
memory (`rootserver.sc`) and `configure_sched_context` configures it with the
boot time slice as both budget and period (`refill_new`) and writes the
thread's `tcbSchedContext` and the context's `scTcb`.  The configuration here
allocates the context (an unbound configured object, the root server's memory
being the configuration's), and the boot's start configures and binds it
(`bindInitialContextOnCore`), so a configuration supplies an id, never a
budget.  The same threads run; their time is charged to the context.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.SchedContextOps

/-- **WS-SX SX62.1**: the context the boot gives initial thread `tid`: `sc`
configured as seL4-MCS's boot configures `rootserver.sc` — the boot time slice
`slice` as both budget and period (a round-robin context, `MIN_REFILLS`), the
whole budget in one refill released at `now` (`refill_new`), no badge, not
sporadic — and bound to `tid`. -/
@[inline] def initialContextOf (slice now : UInt64) (tid : SeLe4n.ThreadId)
    (sc : SchedContext) : SchedContext :=
  { configuredSchedContext slice slice 0 0 0 now false sc with
    boundThreadCode := SeLe4n.ThreadId.linkCode (some tid) }

/-- **WS-SX SX62.1**: may the boot bind context `scId` to initial thread
`tid`?  The context is stored and bound to no thread, the thread is stored and
holds no context, and the boot time slice is positive (a context with no
budget would never run its thread). -/
def initialContextBindable (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : Bool :=
  scId.val != 0 && decide (0 < st.scheduler.configDefaultTimeSlice.toNat) &&
  (match st.getSchedContext? scId with
   | some sc => sc.boundThread.isNone
   | none => false) &&
  (match st.getTcb? tid with
   | some tcb => tcb.schedContextBinding == .unbound
   | none => false)

/-- **WS-SX SX62.1**: configure context `scId` for initial thread `tid` and
bind the two, as `configure_sched_context` does at seL4-MCS's boot: the context
rewritten in its slot (`initialContextOf`), then the thread's binding written.
The slice and the time are read before either write. -/
def bindInitialContextOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : SystemState :=
  let slice := st.scheduler.configDefaultTimeSlice
  let now := st.machine.timer
  (st.updateSchedContext scId (initialContextOf slice now tid)).updateTcb tid fun t =>
    { t with scBindingScCode := scId.word, scBindingOwnerCode := 0 }

/-- **WS-SX SX62.1**: start initial thread `tid` on its context `scId`:
configure and bind the context, then the kernel model's start
(`startInitialThreadOnCore`). -/
def startInitialThreadBoundOnCore (st : SystemState) (tid : SeLe4n.ThreadId)
    (scId : SeLe4n.SchedContextId) : SystemState :=
  startInitialThreadOnCore (bindInitialContextOnCore st tid scId) tid

end SeLe4n.Kernel
