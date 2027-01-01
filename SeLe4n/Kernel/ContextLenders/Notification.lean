-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.ContextLenders.Interrupt
import SeLe4n.Kernel.IPC.CrossCore.NotificationBindDispatch
import SeLe4n.Kernel.IPC.CrossCore.NotificationInvariant
import SeLe4n.Kernel.InformationFlow.Enforcement.Soundness
import SeLe4n.Kernel.Architecture.Invariant
import SeLe4n.Kernel.InformationFlow.Projection
import SeLe4n.Kernel.Architecture.SyscallReturn

/-! # The signal arms keep the lenders' flow

WS-SX SX8.  seL4's `sendSignal`, flow-checked (the syscall's `.notificationSignal`
arm) and declassifying (its `.declassifySignal` arm): the wake writes thread
records, the notification and the woken thread's endpoint queue, and the
donation to the woken thread binds a context without touching its stack head
(`LendersFrame.maybeDonateSchedContext`).  Neither lends a frame.  The woken
thread carries the notification's label (`notificationLabelsAgree`, carried by
every entry), and the notification its context's (`bindingLabelsEqual`), so the
lend is between equal labels; the premises are the store's invariant and that
agreement. -/

namespace SeLe4n.Kernel
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency (CoreId)

namespace LendersStep

/-- The flow-checked signal: a refused gate returns the state; the woken thread
carries the notification's label (`notificationLabelsAgree`). -/
theorem notificationSignalBoundCrossCoreDispatchChecked (ctx : LabelingContext)
    (n : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId) (badge : SeLe4n.Badge) (c : CoreId)
    (st : SystemState) (hInv : st.objects.invExt) (hA : notificationLabelsAgree ctx st) :
    LendersStep ctx st
      (_root_.SeLe4n.Kernel.notificationSignalBoundCrossCoreDispatchChecked ctx n signaler badge c
        st).1 :=
  notificationSignalBoundCrossCoreDispatchChecked_induct (fun s => LendersStep ctx st s) ctx n
    signaler badge c st (refl hInv) (sendSignalOnCore n badge c st hInv hA)

end LendersStep

namespace LendersFrame


end LendersFrame

end SeLe4n.Kernel
