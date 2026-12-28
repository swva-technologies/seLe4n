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

/-- A delivery from slot `idx` writes at most the slots left past it. -/
theorem overflowDeliveryWrites_length_le_slots (st : SystemState) (tcb : TCB) :
    ∀ (ws : List SeLe4n.RegValue) (idx : Nat),
      (overflowDeliveryWrites st tcb ws idx).length ≤ IpcBufferRead.maxOverflowSlots - idx
  | [], _ => by simp [overflowDeliveryWrites]
  | x :: rest, idx => by
      unfold overflowDeliveryWrites
      split
      · next pa hPa =>
        have hIdx : idx < IpcBufferRead.maxOverflowSlots := by
          unfold IpcBufferRead.ipcBufferSlotPAddr? at hPa
          split at hPa
          · assumption
          · cases hPa
        have := overflowDeliveryWrites_length_le_slots st tcb rest (idx + 1)
        simp only [List.length_cons]
        omega
      · simp

/-- **A delivery appends at most `maxOverflowSlots` writes.** -/
theorem messageOverflowWrites_length_le (st : SystemState) (tcb : TCB) (msg : IpcMessage) :
    (messageOverflowWrites st tcb msg).length ≤ IpcBufferRead.maxOverflowSlots := by
  have := overflowDeliveryWrites_length_le_slots st tcb (msg.registers.toList.drop 4) 0
  unfold messageOverflowWrites
  omega

/-- A thread's control-block write keeps the ledger. -/
theorem WritesStage.updateTcb {P : PhysicalWrite → Prop} {k : Nat} (st : SystemState)
    (tid : SeLe4n.ThreadId) (f : TCB → TCB) : WritesStage P k st (st.updateTcb tid f) := by
  apply WritesStage.of_ledger_eq <;> unfold SystemState.updateTcb <;> split <;> rfl

/-- **Staging a delivered message appends its overflow stores**, at most
`maxOverflowSlots` of them; `P` is asked only of those stores. -/
theorem WritesStage.stageDeliveredMessage {P : PhysicalWrite → Prop} (st : SystemState)
    (tid : SeLe4n.ThreadId) (capInfo : Nat)
    (hP : ∀ tcb msg, st.getTcb? tid = some tcb → tcb.pendingMessage = some msg →
      ∀ w ∈ messageOverflowWrites st tcb msg, P w) :
    WritesStage P IpcBufferRead.maxOverflowSlots st (Architecture.stageDeliveredMessage st tid capInfo) := by
  unfold Architecture.stageDeliveredMessage
  split
  · next tcb hT =>
    split
    · split
      · next msg hM =>
        refine (WritesStage.updateTcb (P := P) (k := 0) st tid _).trans
          (WritesStage.recordPhysicalWrites _ _ (messageOverflowWrites_length_le st tcb msg)
            (hP tcb msg hT hM)) |>.mono (by omega)
      · exact WritesStage.refl P _ st
    · exact WritesStage.refl P _ st
  · exact WritesStage.refl P _ st

end SeLe4n.Kernel
