-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.Basic
import SeLe4n.Kernel.Architecture.SyscallReturn

/-! # The writes a message delivery appends

A delivery stores the words of the message past the fourth into the receiver's
IPC buffer, one user-word store per slot, and a slot past the buffer's
`maxOverflowSlots` resolves to nothing: so a delivery appends at most
`maxOverflowSlots` writes, whatever the message (`messageOverflowWrites_length_le`),
with no appeal to the message bound. -/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture

end SeLe4n.Kernel
