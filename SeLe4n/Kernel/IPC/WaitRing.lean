-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.WaitRing.Ring
import SeLe4n.Kernel.IPC.WaitRing.Leaders
import SeLe4n.Kernel.IPC.WaitRing.Model
import SeLe4n.Kernel.IPC.WaitRing.BoundedWait
import SeLe4n.Kernel.IPC.WaitRing.StoreWaits

/-! # Wait rings — re-export hub

The shape every wait queue takes (WS-WQ): one word per queue, a ring of
threads in priority order through one link pair, a ring of run leaders through
a second, a bounded insert walk, constant-time removal, and the bounded-wait
theorem. -/
