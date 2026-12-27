-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Platform.Boot.InitialThreads
import SeLe4n.Kernel.Lifecycle.Invariant.HardwareRun

/-!
# The boot starts a run with the hardware's cleared bytes zero

The boot hands every untyped capability out full
(`bootFromPlatformCheckedStartedFor_untypedCapsFull`), so the state it installs
requires no byte zero, whatever the hardware's memory holds — firmware scratch,
an earlier boot's data.  A run (`hwCleared_run`) can therefore start from the
installed state on any memory.  It also starts with nothing on the ledger.
-/

namespace SeLe4n.Platform.Boot

open SeLe4n.Model
open SeLe4n.Kernel

/-- **WS-UC UC8.2: the boot's state requires no byte zero**, so the hardware's
cleared fact holds of it on every memory. -/
theorem bootFromPlatformCheckedStartedFor_hwCleared
    (cores : List SeLe4n.Kernel.Concurrency.CoreId) (config : PlatformConfig)
    (ist : IntermediateState) (h : bootFromPlatformCheckedStartedFor cores config = .ok ist)
    (M : SeLe4n.GhostMemory) : hwCleared ist.state M := by
  have hFull := bootFromPlatformCheckedStartedFor_untypedCapsFull cores config ist h
  refine hwCleared_of_capsFull (fun r c oid ut hc ht hO => ?_) M
  have hE := hFull r c oid ut hc ht ((SystemState.getUntyped?_eq_some_iff _ _ _).mpr hO)
  omega

end SeLe4n.Platform.Boot
