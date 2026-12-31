-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.Structural.StoreObjectFrame
import SeLe4n.Kernel.IPC.Invariant.Structural.EndpointQueueMembership
import SeLe4n.Kernel.IPC.Invariant.Structural.PerOperation

/-! # IPC Structural Preservation — Re-Export Hub (AN3-C)

Post-AN3-C, the former 7626-line `Structural.lean` has been split into
three child modules under `SeLe4n.Kernel.IPC.Invariant.Structural.*`
(per WS-AN AN3-C; historical record in CHANGELOG.md):

* `StoreObjectFrame` — per-op `contextMatchesCurrent` and
  `allPendingMessagesBounded` frames
* `EndpointQueueMembership` — composed `ipcInvariantFull` witnesses and
  WithCaps `ipcInvariantFull` (the file keeps its historical name; the
  dual queue it once covered is gone, WS-WQ WQ2.1)
* `PerOperation` — V3-G/V3-G4 per-operation preservation witnesses

All three are re-exported here so every legacy consumer that does
`import SeLe4n.Kernel.IPC.Invariant.Structural` keeps compiling without
changes.  No theorem was renamed, reordered, or reproven; the split is
purely a file-boundary operation.
-/
