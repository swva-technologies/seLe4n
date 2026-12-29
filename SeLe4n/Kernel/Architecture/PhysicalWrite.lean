-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Prelude
import SeLe4n.Kernel.Architecture.CacheInvalidation
import SeLe4n.Kernel.Architecture.LittleEndianWords
import SeLe4n.Model.Erased

/-!
# WS-BP BP7.2 — the physical writes a committed transition owes

Kernel transitions are pure functions of `SystemState`, so a transition that
changes an address space's translation — a mapping, an installed table, a page
carved for a thread — describes the change and does not perform it.  The
hardware walker reads **physical memory**, so each such change owes a store to
RAM: a descriptor in a table page, or a scrub of a page a thread is about to be
handed.  `PhysicalWrite` is that store, recorded in the order the transition
made the change (`SystemState.pendingPhysicalWrites`) and emitted by the syscall
seam after the commit and **before** the shootdown round, so a translation the
transition retired is gone from memory before any core is told to drop it from
its TLB.

This is the ledger shape `pendingIcacheMaintenance` established (SM7.D.1), and
it is extracted to this pure module for that ledger's reason: a state-layer field
must not pull the architecture layer's import closure.

## Encoding contract

The tag/operand encoding **must** stay in lockstep with
`rust/sele4n-hal/src/user_translation.rs::apply_physical_write`:

  tag 0 = zero one 4 KiB page at `addr`, then clean it to the Point of
          Unification and invalidate every instruction cache in the domain
          (`PhysicalWrite.icacheMaintenance`)  (`value` ignored)
  tag 1 = store the **level-3 page** descriptor `value` at `addr`
  tag 2 = invalidate every translation tagged `addr` as an ASID (`value` ignored)
  tag 3 = store the user word `value` at `addr`, in a thread's RAM page (WS-BP BP7.8)
  tag 4 = store the **table** descriptor `value` at `addr`, an entry of a level
          0–2 table page (PR #904, `v0.36.41`)
  tag 5 = mask interrupt line `addr` at the interrupt controller when `value`
          is `1`, unmask it when `value` is `0` (WS-ZA ZA6.32)
  tag 6 = make the instruction side coherent with the data side for the page
          at `addr` (`value` ignored)
  tag 7 = zero the `value` bytes at `addr`, inside one page
  tag 8 = clean the `value` bytes at `addr`, inside one page, to the Point of
          Coherency (`DC CVAC`; WS-SX SX77.1)
  tag 9 = clean and invalidate the `value` bytes at `addr`, inside one page,
          to the Point of Coherency (`DC CIVAC`; WS-SX SX77.1)

The two descriptor tags are distinct because the walker reads a descriptor by
the **level** of the table it sits in, and bits `[1:0] = 0b11` mean a page at
level 3 and a table at levels 0–2.  The HAL validates what a descriptor
*says* — a page's output address is a thread's frame or the device window, a
table's is a thread table page — and it can do that only if it knows which
reading the walker will apply.
-/

namespace SeLe4n.Kernel.Architecture

/-- **WS-BP BP7.2: one physical write a committed transition owes.** -/
inductive PhysicalWrite where
  /-- Zero the 4 KiB page at `base` — a page carved for a thread (a frame, a
      table, an address space's top-level table), scrubbed before any
      capability to it exists.  The model performs the same write on
      `MachineState.memory` (`zeroMemoryRange`). -/
  | zeroPage (base : SeLe4n.PAddr)
  /-- Store the 64-bit **level-3 page** descriptor `value` at `entry`, the
      address of one entry of a level-3 table page — a thread's mapping, or its
      clear (`0`). -/
  | storeDescriptor (entry : SeLe4n.PAddr) (value : UInt64)
  /-- Invalidate every translation cached under `asid`, on every PE — owed
      when a table descriptor is cleared (the walk caches intermediate levels,
      and a leaf TLBI names one address) and when an ASID is handed to a new
      address space. -/
  | invalidateAsid (asid : SeLe4n.ASID)
  /-- **WS-BP BP7.8**: store the 64-bit word `value` at `addr`, an eight-byte
      aligned address in a page of RAM a thread maps — a delivered message
      register past the four the return frame carries, written into the
      receiver's IPC buffer.  Distinct from `storeDescriptor` because the two
      name different memory: a descriptor lives in a table page (the boot pool
      or a carved table), a user word in a thread's own frame.  The HAL refuses
      a user word in the **pool**; a *carved* table is RAM past the kernel's
      extent like a frame, which the HAL cannot tell apart, so what keeps a
      user word out of it is this model — the address is resolved through the
      thread's own VSpace (`IpcBufferRead.ipcBufferSlotPAddr?`), which maps
      only frames, and carves are disjoint, so no mapped page is a table
      page. -/
  | storeUserWord (addr : SeLe4n.PAddr) (value : UInt64)
  /-- **PR #904 (`v0.36.41`)**: store the 64-bit **table** descriptor `value`
      at `entry`, the address of one entry of a level 0–2 table page — an
      installed table, or its clear (`0`).  Distinct from `storeDescriptor`
      because the walker reads a `0b11` descriptor as a table at these levels
      and as a page at level 3, and the HAL validates the output address
      against the reading the walker will apply. -/
  | storeTableDescriptor (entry : SeLe4n.PAddr) (value : UInt64)
  /-- **WS-ZA ZA6.32**: disable (`masked`) or enable interrupt line `line` at
      the interrupt controller — the distributor's clear-enable or set-enable
      register, an MMIO store, as seL4's `maskInterrupt` performs it.  Recorded
      by the interrupt entry when it delivers a line or meets one no handler is
      bound to, and by the acknowledge (`seL4_IRQHandler_Ack`); the model
      performs the same write on `MachineState.setIrqLineMask`. -/
  | setInterruptMask (line : Nat) (masked : Bool)
  /-- Make the instruction side coherent with the data side for the page at
      `page` — `seL4_ARM_Page_Unify_Instruction`'s maintenance (the full
      data-to-instruction sequence of `ICacheInvalidation.unifyPage`).  It
      **stores nothing**: no byte of memory changes, and the model performs no
      memory write for it (`MachineState` is untouched).  It rides the physical
      write ledger only so that its operand is emitted exactly, in record
      order, alongside the writes; the instruction-cache ledger holds only
      invalidations (`SystemState.icacheOwedCode`), whose merge into `IC
      IALLUIS` cannot discharge a clean to the Point of Unification. -/
  | unifyPage (page : SeLe4n.PAddr)
  /-- Zero the `bytes` bytes at `base`, all inside one 4 KiB page — one chunk of
      an untyped's reset (WS-UC UC8, seL4's `resetUntypedCap`, which clears its
      region a chunk at a time with a preemption point between).  A data-side
      store only: the region it clears holds no object and no frame until a
      later carve, and a frame's carve owes the instruction-side maintenance
      itself (`unifyPage`).  The model performs the same write on
      `MachineState.memory` (`zeroMemoryRange`). -/
  | zeroRange (base : SeLe4n.PAddr) (bytes : UInt64)
  /-- **WS-SX SX77.1**: clean the `bytes` bytes at `base`, all inside one page,
      to the Point of Coherency — `seL4_ARM_Page_Clean_Data` and
      `seL4_ARM_VSpace_Clean_Data` (seL4's `cleanCacheRange_RAM`).  It **stores
      nothing**: a clean writes a dirty line's bytes back to memory, which
      already reads as those bytes, so no byte any reader sees changes and the
      model performs no memory write for it. -/
  | cleanDataRange (base : SeLe4n.PAddr) (bytes : UInt64)
  /-- **WS-SX SX77.1**: clean and invalidate the `bytes` bytes at `base`, all
      inside one page, to the Point of Coherency — `CleanInvalidate_Data`, and
      `Invalidate_Data` too (`CacheFlushOp.dataWrite`).  It stores nothing, for
      the clean's reason: the clean writes every dirty byte back before the
      line is dropped, so the next read sees the same bytes from memory. -/
  | cleanInvalidateDataRange (base : SeLe4n.PAddr) (bytes : UInt64)

namespace PhysicalWrite

/-- The FFI tag (see the module's encoding contract). -/
@[inline] def tag : PhysicalWrite → UInt64
  | .zeroPage _ => 0
  | .storeDescriptor _ _ => 1
  | .invalidateAsid _ => 2
  | .storeUserWord _ _ => 3
  | .storeTableDescriptor _ _ => 4
  | .setInterruptMask _ _ => 5
  | .unifyPage _ => 6
  | .zeroRange _ _ => 7
  | .cleanDataRange _ _ => 8
  | .cleanInvalidateDataRange _ _ => 9

/-- The FFI address operand. -/
@[inline] def addr : PhysicalWrite → UInt64
  | .zeroPage base => base.word
  | .storeDescriptor entry _ => entry.word
  | .invalidateAsid asid => asid.toNat.toUInt64
  | .storeUserWord a _ => a.word
  | .storeTableDescriptor entry _ => entry.word
  | .setInterruptMask line _ => line.toUInt64
  | .unifyPage page => page.word
  | .zeroRange base _ => base.word
  | .cleanDataRange base _ => base.word
  | .cleanInvalidateDataRange base _ => base.word

/-- The FFI value operand. -/
@[inline] def value : PhysicalWrite → UInt64
  | .zeroPage _ => 0
  | .storeDescriptor _ v => v
  | .invalidateAsid _ => 0
  | .storeUserWord _ v => v
  | .storeTableDescriptor _ v => v
  | .setInterruptMask _ masked => if masked then 1 else 0
  | .unifyPage _ => 0
  | .zeroRange _ bytes => bytes
  | .cleanDataRange _ bytes => bytes
  | .cleanInvalidateDataRange _ bytes => bytes

/-- Every tag is one of the ten the HAL decodes. -/
theorem tag_le_nine (w : PhysicalWrite) : w.tag ≤ 9 := by
  cases w <;> simp [tag]

/-- **WS-BP post-landing audit (`v0.36.32`): the instruction-cache maintenance a
physical write owes after its store**, which the HAL performs as the last step
of the write itself (`user_translation::apply_physical_write`, through
`user_translation::icache_maintenance`).

A zeroing is the only write that needs it.  It scrubs a page the kernel is about
to hand out — a frame a thread may map **executable** — through the kernel's
data cache, and an instruction fetch reads at the Point of Unification: until a
clean pushes the zeroes there, a fetch of the page can still read the bytes its
**previous owner** left (Cortex-A76 reports `CTR_EL0.IDC = 0`, so the data side
is not coherent with instruction fetch without that clean).  The operand is the
re-type's own (`ICacheInvalidation.cleanRangeIallu`, whose docstring states the
hazard for the in-place re-type's scrub and cites seL4's `clearMemory`): clean
the page, then invalidate every instruction cache in the domain, so no core
keeps a line of the page fetched before the carve.  The carve's scrub is a
kernel code-write site for that reason (`KernelCodeWriteSite.carveScrub`), and
this is its emission — carried by the write, so the clean can never be separated
from the zero it follows or reordered before it.

A descriptor store needs none (the table walk is coherent with the data cache
under `TCR_EL1`'s write-back, inner-shareable walk attributes), nor an ASID
invalidation, nor a user word (a thread's own buffer: a thread that executes
what it or the kernel wrote there unifies it itself, through
`.vspaceUnifyInstruction`). -/
noncomputable def icacheMaintenance : PhysicalWrite → Option ICacheInvalidation
  | .zeroPage base => some (.cleanRangeIallu base SeLe4n.pageBytes)
  | .storeDescriptor _ _ => none
  | .invalidateAsid _ => none
  | .storeUserWord _ _ => none
  | .storeTableDescriptor _ _ => none
  | .setInterruptMask _ _ => none
  | .unifyPage page => some (.unifyPage page)
  | .zeroRange _ _ => none
  | .cleanDataRange _ _ => none
  | .cleanInvalidateDataRange _ _ => none

/-- **WS-BP post-landing audit (`v0.36.32`)**: a zeroing owes the clean of exactly
the page it zeroes, then the domain-wide invalidate. -/
@[simp] theorem icacheMaintenance_zeroPage (base : SeLe4n.PAddr) :
    (zeroPage base).icacheMaintenance = some (.cleanRangeIallu base SeLe4n.pageBytes) := rfl

/-- A unify owes exactly its page's unify, and stores nothing. -/
@[simp] theorem icacheMaintenance_unifyPage (page : SeLe4n.PAddr) :
    (unifyPage page).icacheMaintenance = some (.unifyPage page) := rfl

/-- **WS-BP post-landing audit (`v0.36.32`)**: exactly the zeroings and the
unifies owe instruction-cache maintenance. -/
theorem icacheMaintenance_isSome_iff (w : PhysicalWrite) :
    w.icacheMaintenance.isSome ↔ (∃ base, w = zeroPage base) ∨ ∃ page, w = unifyPage page := by
  cases w <;> simp [icacheMaintenance]

/-- The three words the HAL is handed for a write. -/
@[inline] def words (w : PhysicalWrite) : UInt64 × UInt64 × UInt64 := (w.tag, w.addr, w.value)

end PhysicalWrite

-- ============================================================================
-- WS-ZA ZA5.4: the ledger as a word buffer
-- ============================================================================

/-- The bytes one ledger entry takes: its tag, address and value words. -/
def ledgerEntryBytes : Nat := 24

/-- WS-SX SX53.3 part 3.7.1: **the entries the per-syscall ledger is
provisioned with at boot** — its one allocation (`PhysicalWriteLedger.empty`,
copied once into the installed state by `PhysicalWriteLedger.fresh`).  The
delete loop plans against it (`deletePreemptAfter`): it stops before a unit
when fewer than `deleteUnitLedgerMargin` entries remain.  A write recorded
is stored where the buffer lies, whose size is in its type (`PhysicalWriteLedger.size_eq`).
Noncomputable, so compiled code holds no constant for it: the buffer's size is
the literal (`ledgerCapacity_eq`). -/
noncomputable def ledgerCapacity : Nat := 1024

theorem ledgerCapacity_eq : ledgerCapacity = 1024 := rfl

/-- The bytes the provisioned buffer takes: `ledgerCapacity` entries. -/
noncomputable def ledgerCapacityBytes : Nat := ledgerEntryBytes * ledgerCapacity

theorem ledgerCapacityBytes_eq : ledgerCapacityBytes = 24576 := rfl

/-- The first `n` entries of a ledger buffer, as the HAL reads them. -/
noncomputable def decodeLedger (b : ByteArray) : Nat → List (UInt64 × UInt64 × UInt64)
  | 0 => []
  | n + 1 => decodeLedger b n ++
      [(le64At b (ledgerEntryBytes * n), le64At b (ledgerEntryBytes * n + 8),
        le64At b (ledgerEntryBytes * n + 16))]

/-- Entry `i` of a ledger buffer: its tag, address and value words. -/
@[inline] def ledgerEntryAt (b : ByteArray) (i : Nat) : UInt64 × UInt64 × UInt64 :=
  (le64At b (ledgerEntryBytes * i), le64At b (ledgerEntryBytes * i + 8),
    le64At b (ledgerEntryBytes * i + 16))

/-- The `k` entries of a ledger buffer from entry `i`, in order. -/
noncomputable def decodeLedgerFrom (b : ByteArray) : Nat → Nat → List (UInt64 × UInt64 × UInt64)
  | _, 0 => []
  | i, k + 1 => ledgerEntryAt b i :: decodeLedgerFrom b (i + 1) k

theorem decodeLedgerFrom_succ (b : ByteArray) :
    ∀ (i k : Nat), decodeLedgerFrom b i (k + 1) =
      decodeLedgerFrom b i k ++ [ledgerEntryAt b (i + k)]
  | _, 0 => rfl
  | i, k + 1 => by
    rw [decodeLedgerFrom, decodeLedgerFrom_succ b (i + 1) k, decodeLedgerFrom,
      show i + 1 + k = i + (k + 1) from by omega]
    rfl

/-- The ledger's entries read from the first. -/
theorem decodeLedger_eq_from (b : ByteArray) : ∀ n, decodeLedger b n = decodeLedgerFrom b 0 n
  | 0 => rfl
  | n + 1 => by
    rw [decodeLedger, decodeLedgerFrom_succ, decodeLedger_eq_from b n, Nat.zero_add]
    rfl

theorem length_decodeLedger (b : ByteArray) : ∀ n, (decodeLedger b n).length = n
  | 0 => rfl
  | n + 1 => by rw [decodeLedger, List.length_append, length_decodeLedger b n]; rfl

theorem size_pushZeros (b : ByteArray) (k : UInt64) :
    (SeLe4n.WordArray.pushZeros b k).size = b.size + k.toNat := by
  rw [SeLe4n.WordArray.pushZeros_eq]
  show (b.data ++ Array.replicate k.toNat 0).size = b.data.size + k.toNat
  rw [Array.size_append, Array.size_replicate]

/-- Entries below `n` are words below byte `24 n`: a buffer that agrees below
that byte decodes the same. -/
theorem decodeLedger_congr (b b' : ByteArray) :
    ∀ n, (∀ j, j + 8 ≤ ledgerEntryBytes * n → le64At b' j = le64At b j) →
      decodeLedger b' n = decodeLedger b n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [decodeLedger, ledgerEntryBytes] at h ⊢
    rw [decodeLedger_congr b b' n (fun j hj => h j (by simp only [ledgerEntryBytes] at hj; omega)),
      h _ (by omega), h _ (by omega), h _ (by omega)]

/-! ### Unchecked stores and reads into a ledger buffer

A ledger buffer is `ledgerCapacityBytes` bytes, a fact its type carries
(`PhysicalWriteLedger.size_eq`), and an entry index below `ledgerCapacity`
names bytes inside it, so the compiled kernel stores and reads each byte with
no bounds check (`ByteArray.uset`, `ByteArray.uget`) at a word offset.  Each
is proved equal to the specification's checked store or read at that offset
(`writeEntryU_val`, `ledgerEntryAtU_eq`). -/

/-- Byte `k` of entry `i` sits at word offset `24 i + k`, with no wrap. -/
theorem ledgerSlot_toNat (i : UInt64) (k : Nat) (hi : i.toNat < 1024) (hk : k < 24) :
    (i.toUSize * 24 + USize.ofNat k).toNat = 24 * i.toNat + k := by
  have hb : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq <;> simp_all
  simp [USize.toNat_add, USize.toNat_mul, USize.toNat_ofNat, UInt64.toNat_toUSize]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Byte `k` of entry `i` of a ledger buffer set to `v`, with no bounds check. -/
@[inline] def ledgerSetByte (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024)
    (k : Nat) (hk : k < 24) (v : UInt8) : { b' : ByteArray // b'.size = 24576 } :=
  ⟨b.uset (i.toUSize * 24 + USize.ofNat k) v (by rw [ledgerSlot_toNat i k hi hk]; omega),
    by rw [SeLe4n.WordArray.size_uset, hb]⟩

theorem ledgerSetByte_val (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024)
    (k : Nat) (hk : k < 24) (v : UInt8) :
    (ledgerSetByte b hb i hi k hk v).1 = b.set! (24 * i.toNat + k) v := by
  simp only [ledgerSetByte, SeLe4n.WordArray.uset_eq_set!, ledgerSlot_toNat i k hi hk]

/-- Word `x` stored little-endian at byte `8 j` of entry `i`. -/
@[inline] def ledgerSetWord (b : { b : ByteArray // b.size = 24576 }) (i : UInt64)
    (hi : i.toNat < 1024) (j : Nat) (hj : j < 3) (x : UInt64) :
    { b' : ByteArray // b'.size = 24576 } :=
  let b := ledgerSetByte b.1 b.2 i hi (8 * j) (by omega) x.toUInt8
  let b := ledgerSetByte b.1 b.2 i hi (8 * j + 1) (by omega) (x >>> 8).toUInt8
  let b := ledgerSetByte b.1 b.2 i hi (8 * j + 2) (by omega) (x >>> 16).toUInt8
  let b := ledgerSetByte b.1 b.2 i hi (8 * j + 3) (by omega) (x >>> 24).toUInt8
  let b := ledgerSetByte b.1 b.2 i hi (8 * j + 4) (by omega) (x >>> 32).toUInt8
  let b := ledgerSetByte b.1 b.2 i hi (8 * j + 5) (by omega) (x >>> 40).toUInt8
  let b := ledgerSetByte b.1 b.2 i hi (8 * j + 6) (by omega) (x >>> 48).toUInt8
  ledgerSetByte b.1 b.2 i hi (8 * j + 7) (by omega) (x >>> 56).toUInt8

theorem ledgerSetWord_val (b : { b : ByteArray // b.size = 24576 }) (i : UInt64)
    (hi : i.toNat < 1024) (j : Nat) (hj : j < 3) (x : UInt64) :
    (ledgerSetWord b i hi j hj x).1 = setLe64 b.1 (24 * i.toNat + 8 * j) x := by
  simp only [ledgerSetWord, ledgerSetByte_val, setLe64, Nat.add_assoc]

/-- The entry `n` of `b` written with `t`, `a`, `v`. -/
@[inline] def writeEntry (b : ByteArray) (n : Nat) (t a v : UInt64) : ByteArray :=
  setLe64 (setLe64 (setLe64 b (ledgerEntryBytes * n) t) (ledgerEntryBytes * n + 8) a)
    (ledgerEntryBytes * n + 16) v

theorem decodeLedger_writeEntry (b : ByteArray) (n : Nat) (t a v : UInt64)
    (hSize : ledgerEntryBytes * n + ledgerEntryBytes ≤ b.size) :
    decodeLedger (writeEntry b n t a v) (n + 1) = decodeLedger b n ++ [(t, a, v)] := by
  simp only [ledgerEntryBytes] at hSize
  simp only [decodeLedger, writeEntry, ledgerEntryBytes]
  have hLow : decodeLedger (writeEntry b n t a v) n = decodeLedger b n := by
    apply decodeLedger_congr
    intro j hj
    simp only [ledgerEntryBytes] at hj
    simp only [writeEntry, ledgerEntryBytes]
    rw [le64At_setLe64_of_disjoint _ _ _ _ (by omega), le64At_setLe64_of_disjoint _ _ _ _ (by omega),
      le64At_setLe64_of_disjoint _ _ _ _ (by omega)]
  simp only [writeEntry, ledgerEntryBytes] at hLow
  rw [hLow]
  simp only [List.append_cancel_left_eq, List.cons.injEq, and_true, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [le64At_setLe64_of_disjoint _ _ _ _ (by omega), le64At_setLe64_of_disjoint _ _ _ _ (by omega),
      le64At_setLe64_same _ _ _ (by omega)]
  · rw [le64At_setLe64_of_disjoint _ _ _ _ (by omega),
      le64At_setLe64_same _ _ _ (by simp only [size_setLe64]; omega)]
  · rw [le64At_setLe64_same _ _ _ (by simp only [size_setLe64]; omega)]

/-- Entry `i` written with `t`, `a`, `v`, with no bounds check. -/
@[inline] def writeEntryU (b : { b : ByteArray // b.size = 24576 }) (i : UInt64)
    (hi : i.toNat < 1024) (t a v : UInt64) : { b' : ByteArray // b'.size = 24576 } :=
  ledgerSetWord (ledgerSetWord (ledgerSetWord b i hi 0 (by decide) t) i hi 1 (by decide) a) i hi 2
    (by decide) v

theorem writeEntryU_val (b : { b : ByteArray // b.size = 24576 }) (i : UInt64)
    (hi : i.toNat < 1024) (t a v : UInt64) :
    (writeEntryU b i hi t a v).1 = writeEntry b.1 i.toNat t a v := by
  simp only [writeEntryU, ledgerSetWord_val, writeEntry, ledgerEntryBytes, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one, show (8 * 2 : Nat) = 16 from rfl]

/-- Byte `k` of entry `i`, read with no bounds check. -/
@[inline] def ledgerByteAt (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024)
    (k : Nat) (hk : k < 24) : UInt8 :=
  b.uget (i.toUSize * 24 + USize.ofNat k) (by rw [ledgerSlot_toNat i k hi hk]; omega)

theorem ledgerByteAt_eq (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024)
    (k : Nat) (hk : k < 24) : ledgerByteAt b hb i hi k hk = b.get! (24 * i.toNat + k) := by
  simp only [ledgerByteAt, SeLe4n.WordArray.uget_eq_get!, ledgerSlot_toNat i k hi hk]

/-- Word `j` of entry `i`, little-endian, read with no bounds check. -/
@[inline] def ledgerWordAt (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024)
    (j : Nat) (hj : j < 3) : UInt64 :=
  (ledgerByteAt b hb i hi (8 * j) (by omega)).toUInt64 |||
  ((ledgerByteAt b hb i hi (8 * j + 1) (by omega)).toUInt64 <<< 8) |||
  ((ledgerByteAt b hb i hi (8 * j + 2) (by omega)).toUInt64 <<< 16) |||
  ((ledgerByteAt b hb i hi (8 * j + 3) (by omega)).toUInt64 <<< 24) |||
  ((ledgerByteAt b hb i hi (8 * j + 4) (by omega)).toUInt64 <<< 32) |||
  ((ledgerByteAt b hb i hi (8 * j + 5) (by omega)).toUInt64 <<< 40) |||
  ((ledgerByteAt b hb i hi (8 * j + 6) (by omega)).toUInt64 <<< 48) |||
  ((ledgerByteAt b hb i hi (8 * j + 7) (by omega)).toUInt64 <<< 56)

theorem ledgerWordAt_eq (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024)
    (j : Nat) (hj : j < 3) : ledgerWordAt b hb i hi j hj = le64At b (24 * i.toNat + 8 * j) := by
  simp only [ledgerWordAt, ledgerByteAt_eq, le64At, Nat.add_assoc]

/-- Entry `i` of a ledger buffer, read with no bounds check. -/
@[inline] def ledgerEntryAtU (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024) :
    UInt64 × UInt64 × UInt64 :=
  (ledgerWordAt b hb i hi 0 (by decide), ledgerWordAt b hb i hi 1 (by decide), ledgerWordAt b hb i hi 2 (by decide))

theorem ledgerEntryAtU_eq (b : ByteArray) (hb : b.size = 24576) (i : UInt64) (hi : i.toNat < 1024) :
    ledgerEntryAtU b hb i hi = ledgerEntryAt b i.toNat := by
  simp only [ledgerEntryAtU, ledgerWordAt_eq, ledgerEntryAt, ledgerEntryBytes, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one, show (8 * 2 : Nat) = 16 from rfl]

/-- An index masked to the buffer's entries. -/
theorem ledgerMask_lt (x : UInt64) : (x &&& 1023).toNat < 1024 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Below the buffer's entries the mask is the index itself. -/
theorem ledgerMask_of_lt {x : UInt64} (h : x.toNat < 1024) : (x &&& 1023).toNat = x.toNat := by
  rw [UInt64.toNat_and, show (1023 : UInt64).toNat = 2 ^ 10 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

/-- **WS-ZA ZA5.4: the physical writes a transition owes, as the HAL reads them**
— a buffer of exactly `ledgerCapacity` three-word entries, its size in its type
(`size_eq`), holding the writes of the list `ghost` while it has at most
`ledgerCapacity` of them (`encodes`); `count` is that list's length as a word.
The list is never built: a write is three words stored where the buffer lies
(`pushWords`), at its index masked to the buffer, so no store is checked and
the buffer never grows.  Every kernel entry records at most `ledgerCapacity`
writes from a drained start (the `WritesStage` entry theorems), so the mask
never wraps on a ledger the HAL reads. -/
structure PhysicalWriteLedger where
  ghost : SeLe4n.Erased (List PhysicalWrite)
  bytes : ByteArray
  size_eq : bytes.size = 24576
  count : UInt64
  count_eq : count.toNat = ghost.out.length % 2 ^ 64
  encodes : ghost.out.length ≤ 1024 →
    decodeLedger bytes ghost.out.length = ghost.out.map PhysicalWrite.words

namespace PhysicalWriteLedger

/-- The writes the ledger holds, in record order. -/
noncomputable def toList (l : PhysicalWriteLedger) : List PhysicalWrite := l.ghost.out

/-- An empty ledger, its buffer provisioned with `ledgerCapacity` entries
(`empty_bytes_size`): the one allocation, made at boot. -/
def empty : PhysicalWriteLedger where
  ghost := SeLe4n.Erased.mk []
  bytes := SeLe4n.WordArray.pushZeros (ByteArray.emptyWithCapacity 24576) 24576
  size_eq := by rw [size_pushZeros]; rfl
  count := 0
  count_eq := by simp
  encodes := by simp [decodeLedger]

@[simp] theorem toList_empty : empty.toList = [] := by simp [toList, empty]

/-- WS-SX SX53.3 part 3.7.1: **every ledger's buffer is `ledgerCapacity`
entries.** -/
theorem bytes_size (l : PhysicalWriteLedger) : l.bytes.size = ledgerCapacityBytes := by
  rw [ledgerCapacityBytes_eq]; exact l.size_eq

theorem empty_bytes_size : empty.bytes.size = ledgerCapacityBytes := bytes_size _

/-- The index a write is stored at: none written when the ledger was `drained`
(its entries handed to the HAL, so the write starts it over), else after all
of them. -/
@[inline] def baseCount (l : PhysicalWriteLedger) (drained : Bool) : UInt64 :=
  if drained then 0 else l.count

/-- The writes a write is recorded after. -/
noncomputable def baseList (l : PhysicalWriteLedger) (drained : Bool) : List PhysicalWrite :=
  if drained then [] else l.ghost.out

theorem baseCount_toNat (l : PhysicalWriteLedger) (drained : Bool) :
    (l.baseCount drained).toNat = (l.baseList drained).length % 2 ^ 64 := by
  unfold baseCount baseList; split
  · rfl
  · exact l.count_eq

theorem decode_baseList (l : PhysicalWriteLedger) (drained : Bool)
    (h : (l.baseList drained).length ≤ 1024) :
    decodeLedger l.bytes (l.baseList drained).length =
      (l.baseList drained).map PhysicalWrite.words := by
  unfold baseList at h ⊢; split
  · rfl
  · next hd => simp only [hd] at h; exact l.encodes h

/-- **Record one write, as its words**: `t`, `a`, `v` stored as entry
`baseCount &&& 1023`, where the buffer lies, with no bounds check; the write
itself is ghost.  Out of line, so a caller's `{ st with physicalWrites := … }`
hands the ledger over and the state is written in its cell rather than
copied. -/
@[noinline] def pushWords (l : PhysicalWriteLedger) (drained : Bool)
    (w : SeLe4n.Erased PhysicalWrite) (t a v : UInt64) (h : w.out.words = (t, a, v)) :
    PhysicalWriteLedger where
  ghost := SeLe4n.Erased.mk (l.baseList drained ++ [w.out])
  bytes := (writeEntryU ⟨l.bytes, l.size_eq⟩ (l.baseCount drained &&& 1023) (ledgerMask_lt _) t a v).1
  size_eq := (writeEntryU ⟨l.bytes, l.size_eq⟩ (l.baseCount drained &&& 1023) (ledgerMask_lt _) t a v).2
  count := l.baseCount drained + 1
  count_eq := by
    rw [SeLe4n.Erased.out_mk, List.length_append, List.length_singleton, UInt64.toNat_add,
      baseCount_toNat, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_add_mod]
  encodes := by
    intro hL
    rw [SeLe4n.Erased.out_mk, List.length_append, List.length_singleton] at hL ⊢
    have hb : (l.baseCount drained).toNat = (l.baseList drained).length := by
      rw [baseCount_toNat, Nat.mod_eq_of_lt (by omega)]
    rw [writeEntryU_val, ledgerMask_of_lt (by omega), hb,
      decodeLedger_writeEntry _ _ _ _ _ (by rw [l.size_eq]; simp only [ledgerEntryBytes]; omega),
      decode_baseList l drained (by omega), List.map_append, List.map_singleton, h]

/-- **Record one write after `baseCount`'s entries**: its three words, through
`pushWords`, so the write is never built. -/
@[inline] def pushAfter (l : PhysicalWriteLedger) (drained : Bool) (w : PhysicalWrite) :
    PhysicalWriteLedger :=
  pushWords l drained (SeLe4n.Erased.mk w) w.tag w.addr w.value
    (by rw [SeLe4n.Erased.out_mk]; rfl)

/-- **Record one write** after every entry. -/
@[inline] def push (l : PhysicalWriteLedger) (w : PhysicalWrite) : PhysicalWriteLedger :=
  l.pushAfter false w

@[simp] theorem toList_pushAfter (l : PhysicalWriteLedger) (drained : Bool) (w : PhysicalWrite) :
    (l.pushAfter drained w).toList = (if drained then [] else l.toList) ++ [w] := by
  simp only [toList, pushAfter, pushWords, SeLe4n.Erased.out_mk, baseList]

@[simp] theorem toList_push (l : PhysicalWriteLedger) (w : PhysicalWrite) :
    (l.push w).toList = l.toList ++ [w] := by
  simp [push]

/-- **Record writes**, in order. -/
@[inline] def pushAll (l : PhysicalWriteLedger) (ws : List PhysicalWrite) : PhysicalWriteLedger :=
  ws.foldl push l

@[simp] theorem toList_pushAll (l : PhysicalWriteLedger) (ws : List PhysicalWrite) :
    (l.pushAll ws).toList = l.toList ++ ws := by
  induction ws generalizing l with
  | nil => simp [pushAll]
  | cons w ws ih =>
    simp only [pushAll, List.foldl_cons] at ih ⊢
    rw [ih, toList_push, List.append_assoc, List.singleton_append]

/-- **Record writes after `baseCount`'s entries**, in order: the first through
`pushAfter`, the rest after it. -/
@[inline] def pushAllAfter (l : PhysicalWriteLedger) (drained : Bool) :
    List PhysicalWrite → PhysicalWriteLedger
  | [] => l
  | w :: rest => (l.pushAfter drained w).pushAll rest

theorem toList_pushAllAfter_cons (l : PhysicalWriteLedger) (drained : Bool) (w : PhysicalWrite)
    (rest : List PhysicalWrite) :
    (l.pushAllAfter drained (w :: rest)).toList =
      (if drained then [] else l.toList) ++ w :: rest := by
  simp [pushAllAfter]

end PhysicalWriteLedger

end SeLe4n.Kernel.Architecture
