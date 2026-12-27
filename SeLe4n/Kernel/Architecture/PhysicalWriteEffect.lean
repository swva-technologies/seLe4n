-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Machine
import SeLe4n.Kernel.Architecture.PhysicalWrite

/-!
# A recorded physical write's effect on the bytes the hardware holds

The physical-write ledger records what a committed transition owes physical
memory; the HAL applies it at the entry's exit (`apply_physical_write`).  This
module states, proof-only, what each write does to the bytes: a zeroing zeroes
its range, a store writes its word's eight bytes little-endian, and the other
writes store nothing (`PhysicalWrite.hwApply`, `hwApplyAll` for a ledger in
record order).  Nothing here is compiled; the hardware memory it describes is
carried by the proofs in `Lifecycle/Invariant/HardwareMemory.lean`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Kernel.Architecture

/-- Byte `k` (`k < 8`) of the little-endian encoding of `v`. -/
def wordByte (v : UInt64) (k : Nat) : UInt8 := (v >>> (8 * k).toUInt64).toUInt8

namespace Architecture.PhysicalWrite

/-- **The bytes a write zeroes**: `[base, base + n)` for a zeroing, nothing for
a store or a write that stores nothing. -/
def zeroes : PhysicalWrite → SeLe4n.PAddr → Prop
  | .zeroPage base, a => base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + SeLe4n.pageBytes
  | .zeroRange base n, a => base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + n.toNat
  | _, _ => False

/-- **The word a write stores and where**: a store's address and value. -/
def storedWord? : PhysicalWrite → Option (SeLe4n.PAddr × UInt64)
  | .storeUserWord a v => some (a, v)
  | .storeDescriptor a v => some (a, v)
  | .storeTableDescriptor a v => some (a, v)
  | _ => none

/-- **The bytes a write stores a word into**: `[addr, addr + 8)` for a store. -/
def stores (w : PhysicalWrite) (a : SeLe4n.PAddr) : Prop :=
  ∃ p v, w.storedWord? = some (p, v) ∧ p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8

/-- A write that stores reaches no byte as a zeroing, and the reverse. -/
theorem not_zeroes_of_stores {w : PhysicalWrite} {a : SeLe4n.PAddr} (h : w.stores a) :
    ¬ w.zeroes a := by
  obtain ⟨p, v, hw, -⟩ := h
  cases w <;> simp_all [storedWord?, zeroes]

open Classical in
/-- **A recorded write's effect on the hardware's bytes**, as the HAL applies it:
the bytes it zeroes read 0, a stored word's bytes read its little-endian bytes,
every other byte is kept. -/
noncomputable def hwApply (m : SeLe4n.GhostMemory) (w : PhysicalWrite) : SeLe4n.GhostMemory :=
  SeLe4n.GhostFn.ofFn fun a =>
    if w.zeroes a then 0
    else match w.storedWord? with
      | some (p, v) =>
          if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then wordByte v (a.toNat - p.toNat)
          else m a
      | none => m a

/-- The writes of a ledger applied in record order. -/
noncomputable def hwApplyAll (m : SeLe4n.GhostMemory) (ws : List PhysicalWrite) :
    SeLe4n.GhostMemory :=
  ws.foldl hwApply m

/-- A byte a write zeroes reads 0 after it. -/
theorem hwApply_zeroes {m : SeLe4n.GhostMemory} {w : PhysicalWrite} {a : SeLe4n.PAddr}
    (h : w.zeroes a) : hwApply m w a = 0 := by
  simp only [hwApply, SeLe4n.GhostFn.read_ofFn, h, ite_true]

/-- A byte a write neither zeroes nor stores into is kept. -/
theorem hwApply_kept {m : SeLe4n.GhostMemory} {w : PhysicalWrite} {a : SeLe4n.PAddr}
    (hz : ¬ w.zeroes a) (hs : ¬ w.stores a) : hwApply m w a = m a := by
  simp only [hwApply, SeLe4n.GhostFn.read_ofFn, hz, ite_false]
  split
  · rename_i p v hw
    have hr : ¬ (p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8) := fun hr => hs ⟨p, v, hw, hr⟩
    simp only [hr, ite_false]
  · rfl

end Architecture.PhysicalWrite

open Architecture.PhysicalWrite

/-- **The last write of `ws` that reaches `a` is a zeroing**: some write of
`ws` zeroes `a`, and no write after it stores into `a`. -/
def lastReachZeroes (ws : List PhysicalWrite) (a : SeLe4n.PAddr) : Prop :=
  ∃ pre w post, ws = pre ++ w :: post ∧ w.zeroes a ∧ ∀ w' ∈ post, ¬ w'.stores a

/-- Writes none of which stores into `a` keep a zero byte at `a` zero. -/
theorem hwApplyAll_zero_of_noStore {m : SeLe4n.GhostMemory} {ws : List PhysicalWrite}
    {a : SeLe4n.PAddr} (h0 : m a = 0) (hs : ∀ w ∈ ws, ¬ w.stores a) :
    hwApplyAll m ws a = 0 := by
  induction ws generalizing m with
  | nil => exact h0
  | cons w rest ih =>
    simp only [hwApplyAll, List.foldl_cons] at ih ⊢
    apply ih _ (fun w' hw' => hs w' (List.mem_cons_of_mem _ hw'))
    by_cases hz : w.zeroes a
    · exact hwApply_zeroes hz
    · rw [hwApply_kept hz (hs w List.mem_cons_self)]; exact h0

/-- A byte the last write reaching it zeroes reads 0 after all of them. -/
theorem hwApplyAll_zero_of_lastReachZeroes {m : SeLe4n.GhostMemory}
    {ws : List PhysicalWrite} {a : SeLe4n.PAddr} (h : lastReachZeroes ws a) :
    hwApplyAll m ws a = 0 := by
  obtain ⟨pre, w, post, rfl, hz, hpost⟩ := h
  simp only [hwApplyAll, List.foldl_append, List.foldl_cons]
  exact hwApplyAll_zero_of_noStore (hwApply_zeroes hz) hpost

end SeLe4n.Kernel
