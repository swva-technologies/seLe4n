-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Architecture.TlbShootdown
import SeLe4n.Kernel.Concurrency.Locks.LockSetTransitions
import SeLe4n.Kernel.InformationFlow.AuditRead
import SeLe4n.Kernel.InformationFlow.RefusalRecord
import SeLe4n.Kernel.Scheduler.RunQueue

/-!
# Test-only decisions over kernel records

The kernel reads these records field by field and never compares two of them
whole; only the suites do.  Their equality tests live here, in a testing module
the kernel image does not link, as the test-only `Repr`s do
(`SeLe4n.Testing.ObjectRepr`).
-/

namespace SeLe4n.Testing

deriving instance DecidableEq for SeLe4n.Kernel.Architecture.TlbShootdownState

deriving instance DecidableEq for SeLe4n.Kernel.Concurrency.QueueOwner

deriving instance DecidableEq for SeLe4n.Kernel.AuditReadOp

deriving instance DecidableEq for SeLe4n.Kernel.DeclassificationRefusal

deriving instance DecidableEq for SeLe4n.Model.PageTableInstall

deriving instance DecidableEq for SeLe4n.Kernel.RunQueueLink

deriving instance DecidableEq for SeLe4n.Kernel.BucketEnds

deriving instance Inhabited for SeLe4n.Kernel.SecurityDomain

end SeLe4n.Testing
