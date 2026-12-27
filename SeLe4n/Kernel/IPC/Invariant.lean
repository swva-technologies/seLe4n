-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.Invariant.Defs
import SeLe4n.Kernel.IPC.Invariant.EndpointPreservation
import SeLe4n.Kernel.IPC.Invariant.CallReplyRecv
import SeLe4n.Kernel.IPC.Invariant.NotificationPreservation
import SeLe4n.Kernel.IPC.Invariant.Structural
import SeLe4n.Kernel.IPC.Invariant.QueueSplicePreservation
import SeLe4n.Kernel.IPC.DualQueue.Core
import SeLe4n.Kernel.Scheduler.RunQueueLinkFrame
import SeLe4n.Kernel.Scheduler.Operations.ReschedulePending
import SeLe4n.Kernel.Scheduler.Operations.Selection
import SeLe4n.Kernel.Architecture.SyscallReturn
import SeLe4n.Kernel.SchedContext.Invariant.BindingLabels

/-! # IPC Invariant Preservation — Re-export Hub

Decomposed into:
- **Defs**: Core invariant definitions (ipcInvariant, ipcInvariantFull,
  ipcSchedulerContractPredicates, notification well-formedness, the wait
  rings `waitRingsConsistent`).
- **EndpointPreservation**: endpointReply, endpointSendDual, endpointReceiveDual,
  and endpointQueueRemoveStep invariant preservation proofs.
- **CallReplyRecv**: endpointCall and endpointReplyRecv compound operation
  invariant preservation proofs.
- **NotificationPreservation**: notificationSignal and notificationWait
  invariant preservation proofs.
- **Structural**: contextMatchesCurrent preservation,
  allPendingMessagesBounded preservation, and ipcInvariantFull composition
  theorems.
- **QueueSplicePreservation**: the mid-queue endpoint splice
  (`endpointQueueRemoveStep`) decomposed once as `SpliceShape`, and every
  `ipcInvariantFull` conjunct carried across it.
- **TimeoutAbortPreservation**: `abortPendingIpcOnEndpoint`'s bundle carriage —
  the splice's half composed with the receive-completing store's, plus the
  timeout increment staged on top.  Apart from both because it is the first
  place needing the invariant surface *and* the timeout operation.
-/
