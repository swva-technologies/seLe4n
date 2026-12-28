-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.WritesStage.IpcKept

/-! # The IPC buffer writers outside the message delivery

Three writers store one word into a thread's IPC buffer: an unwrapped badge
(`recordUnwrappedBadge`, `recordBadgeOf`) and an error's fifth payload word
(`recordErrorOverflow`, `recordErrorOverflowWord`).  Each appends exactly the
store its address lookup admits, or nothing; the lemmas state that list, and the
stage lemmas take `P` over it.  The capability unwrap loop appends at most one
badge per turn, so at most its fuel.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture SeLe4n.Kernel.Architecture.IpcBufferRead

/-- The store an unwrapped badge makes: its word at the address the buffer lookup
gives, or nothing. -/
def badgeStores (pa? : Option SeLe4n.PAddr) (b : SeLe4n.Badge) : List PhysicalWrite :=
  pa?.toList.map fun pa => .storeUserWord pa b.word

theorem badgeStores_length_le (pa? : Option SeLe4n.PAddr) (b : SeLe4n.Badge) :
    (badgeStores pa? b).length ≤ 1 := by
  cases pa? <;> simp [badgeStores]

/-- **The badge record appends exactly its store.** -/
theorem recordBadgeOf_pending (st : SystemState) (cell : Option Capability) (buf : SeLe4n.VAddr)
    (i : Nat) (b : SeLe4n.Badge) :
    (recordBadgeOf st cell buf i b).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++
        badgeStores (bufferWordPAddrOf? st cell buf (ipcBufferCapsOrBadgesWord i) true) b := by
  unfold recordBadgeOf badgeStores
  split <;> rename_i h <;> simp [h, recordPhysicalWrites_pending]

/-- **The unwrapped-badge record appends exactly its store.** -/
theorem recordUnwrappedBadge_pending (st : SystemState) (tcb : TCB) (i : Nat) (b : SeLe4n.Badge) :
    (recordUnwrappedBadge st tcb i b).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++
        badgeStores (ipcBufferWordPAddrIn? (lookupIPCBuffer true st tcb)
          (ipcBufferCapsOrBadgesWord i)) b := by
  unfold recordUnwrappedBadge badgeStores
  split <;> rename_i h <;> simp [h, recordPhysicalWrites_pending]

/-- The fifth payload word's store, or nothing. -/
def errorWordStores (pa? : Option SeLe4n.PAddr) (w : UInt64) : List PhysicalWrite :=
  pa?.toList.map fun pa => .storeUserWord pa w

theorem errorWordStores_length_le (pa? : Option SeLe4n.PAddr) (w : UInt64) :
    (errorWordStores pa? w).length ≤ 1 := by
  cases pa? <;> simp [errorWordStores]

/-- **The error-word record appends exactly its store.** -/
theorem recordErrorOverflow_pending (st : SystemState) (tid : SeLe4n.ThreadId) (e : KernelError) :
    (recordErrorOverflow st tid e).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++ errorWordStores (errorOverflowPAddr? st tid e) (e.payloadWord 4) := by
  unfold recordErrorOverflow errorWordStores
  split <;> rename_i h <;> simp [h]

/-- **The out-of-line error-word record appends exactly its store.** -/
theorem recordErrorOverflowWord_pending (st : SystemState) (tid : SeLe4n.ThreadId) (len : Nat)
    (w4 : UInt64) :
    (recordErrorOverflowWord st tid len w4).pendingPhysicalWrites =
      st.pendingPhysicalWrites ++ errorWordStores
        (if len ≤ 4 then none else match st.getTcb? tid with
          | some tcb => IpcBufferRead.ipcBufferSlotPAddr? st tcb 0 true
          | none => none) w4 := by
  unfold recordErrorOverflowWord errorWordStores
  split
  · simp
  · split
    · rename_i tcb hT; split <;> rename_i h <;> simp [hT, h]
    · rename_i hT; simp [hT]

namespace WritesStage

variable {P : PhysicalWrite → Prop} {k : Nat}

/-- A step whose owed list grows by exactly `ws` is a stage of `ws`'s length. -/
theorem of_pending_append {st st' : SystemState} {ws : List PhysicalWrite}
    (h : st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws) (hLen : ws.length ≤ k)
    (hP : ∀ w ∈ ws, P w) : WritesStage P k st st' :=
  ⟨ws, h, hLen, hP⟩

theorem recordBadgeOf (st : SystemState) (cell : Option Capability) (buf : SeLe4n.VAddr)
    (i : Nat) (b : SeLe4n.Badge) (hk : 1 ≤ k)
    (hP : ∀ w ∈ badgeStores (bufferWordPAddrOf? st cell buf (ipcBufferCapsOrBadgesWord i) true) b,
      P w) :
    WritesStage P k st (Kernel.recordBadgeOf st cell buf i b) :=
  of_pending_append (recordBadgeOf_pending st cell buf i b)
    (Nat.le_trans (badgeStores_length_le _ _) hk) hP

theorem recordUnwrappedBadge (st : SystemState) (tcb : TCB) (i : Nat) (b : SeLe4n.Badge)
    (hk : 1 ≤ k)
    (hP : ∀ w ∈ badgeStores (ipcBufferWordPAddrIn? (lookupIPCBuffer true st tcb)
      (ipcBufferCapsOrBadgesWord i)) b, P w) :
    WritesStage P k st (Kernel.recordUnwrappedBadge st tcb i b) :=
  of_pending_append (recordUnwrappedBadge_pending st tcb i b)
    (Nat.le_trans (badgeStores_length_le _ _) hk) hP

theorem recordErrorOverflow (st : SystemState) (tid : SeLe4n.ThreadId) (e : KernelError)
    (hk : 1 ≤ k) (hP : ∀ w ∈ errorWordStores (errorOverflowPAddr? st tid e) (e.payloadWord 4), P w) :
    WritesStage P k st (Architecture.recordErrorOverflow st tid e) :=
  of_pending_append (recordErrorOverflow_pending st tid e)
    (Nat.le_trans (errorWordStores_length_le _ _) hk) hP

/-- **The capability unwrap loop appends at most one badge per turn**, so at most
its fuel; each badge is a stage the caller supplies (`recordUnwrappedBadge`). -/
theorem ipcUnwrapCapsLoop {caps : Array TransferCap} {endpointId : Option SeLe4n.ObjId}
    {rtcb : TCB} (hBadge : ∀ s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b)) :
    ∀ (fuel idx : Nat) (slot? : Option CSpaceAddr) (acc : Array CapTransferResult)
      (st st' : SystemState) (summary : CapTransferSummary),
      Kernel.ipcUnwrapCapsLoop caps endpointId rtcb idx slot? acc fuel st = .ok (summary, st') →
      WritesStage P fuel st st'
  | 0, _, _, _, st, st', _, h => by
    simp only [ipcUnwrapCapsLoop_zero, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact refl P 0 st
  | fuel + 1, idx, slot?, acc, st, st', summary, h => by
    rw [ipcUnwrapCapsLoop_succ] at h
    cases hC : caps[idx]? with
    | none =>
      simp only [hC, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact refl P _ st
    | some tc =>
      simp only [hC] at h
      split at h
      · exact ((hBadge st idx _).trans (ipcUnwrapCapsLoop hBadge fuel _ _ _ _ _ _ h)).mono
          (by omega)
      · cases hS : slot? with
        | none =>
          simp only [hS, Except.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact refl P _ st
        | some dst =>
          simp only [hS] at h
          cases hT : ipcTransferSingleCap tc.cap tc.srcSlot dst st with
          | error e =>
            simp only [hT, Except.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]; exact refl P _ st
          | ok pair =>
            obtain ⟨⟨⟩, sI⟩ := pair
            simp only [hT] at h
            exact ((of_ledger_eq (k := 0)
              (LedgerKept.ipcTransferSingleCap_physicalWrites hT)
              (LedgerKept.ipcTransferSingleCap_physicalWritesDrained hT)).trans
              (ipcUnwrapCapsLoop hBadge fuel _ _ _ _ _ _ h)).mono (by omega)

/-- **The unwrap appends at most one badge per extra capability.** -/
theorem ipcUnwrapCaps {caps : Array TransferCap} {endpointId : Option SeLe4n.ObjId} {rtcb : TCB}
    {slot? : Option CSpaceAddr} {st st' : SystemState} {summary : CapTransferSummary}
    (hBadge : ∀ s i b, WritesStage P 1 s (Kernel.recordUnwrappedBadge s rtcb i b))
    (h : Kernel.ipcUnwrapCaps caps endpointId rtcb slot? st = .ok (summary, st')) :
    WritesStage P caps.size st st' :=
  ipcUnwrapCapsLoop hBadge _ _ _ _ _ _ _ h

end WritesStage

end SeLe4n.Kernel
