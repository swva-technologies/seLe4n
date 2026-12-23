-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Kernel.Architecture.PageTable
import SeLe4n.Kernel.Architecture.PhysicalWrite

/-!
# WS-BP BP7.2 — an address space's translation tables, as the walker reads them

The model holds an address space as a `VSpaceRoot`: its top-level table page
(`tableBase`), the intermediate tables installed under it (`tables`, one
`PageTableSlot` per `(level, index)`), and its mappings.  The ARMv8 walker holds
none of that — it reads **descriptors** out of **table pages**.  This module is
the function between the two: for an address space and a virtual address, which
entry of which page the walker reads at each level, and what that entry must
hold.  A transition that changes a mapping or a slot records the one store that
makes memory agree (`PhysicalWrite.storeDescriptor` for a page,
`PhysicalWrite.storeTableDescriptor` for a table), computed here from the
committed state, and the syscall seam performs it.

## The kernel window

The kernel runs identity-mapped in `TTBR0_EL1`'s half of the address space, so
an address space the kernel installs there must still translate the kernel.  The
top-level entry `0` — virtual addresses `[0, 2^39)` — is therefore the
**kernel's**: the HAL writes it with the kernel's own level-1 table descriptor
(EL1-only, never executable at EL0) when it installs the address space, and no
user mapping or table may use it (`SeLe4n.VAddr.userWindowBase`).  Every other top-level
entry is the address space's.

## Descriptor encoding

A user page is a level-3 page descriptor (`PageTable.descriptorToUInt64`'s
`.page` shape) with **nG** set — the translation is tagged with the address
space's ASID, so it is never shared with another — and **PXN** set, so the
kernel never executes a thread's page.  A cacheable page is Normal
write-back (MAIR index 0); a non-cacheable one is **Device-nGnRnE** (index 1),
never executable, since the memory a thread may map uncached is device memory
and only device memory: `frameMappingAdmissible` gives every mapping its
frame's memory type (`frameMappingAdmissible_cacheable_iff_ram`).  So a page of
RAM is mapped Normal write-back wherever it is mapped, which is the type the
kernel's own identity map gives it, and no thread holds the mismatched-attribute
alias (ARM ARM B2.8) that would let an uncached read see DRAM behind the
kernel's cached writes — the carve's zeroing among them.  (Until the WS-BP
post-landing audit, `v0.36.32`, this sentence was a claim `frameMappingAdmissible`
did not enforce: a RAM frame could be mapped uncached.)
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- The address of entry `index` of the table page at `base`. -/
def tableEntryAddress (base : SeLe4n.PAddr) (index : Nat) : SeLe4n.PAddr :=
  SeLe4n.PAddr.ofWord (base.word + (index.toUInt64 % 512) * 8)

/-- `tableEntryAddress` with the index a word. -/
@[inline] def tableEntryAddressW (base : SeLe4n.PAddr) (index : UInt64) : SeLe4n.PAddr :=
  SeLe4n.PAddr.ofWord (base.word + (index % 512) * 8)

theorem tableEntryAddressW_eq (base : SeLe4n.PAddr) (index : UInt64) :
    tableEntryAddressW base index = tableEntryAddress base index.toNat := by
  unfold tableEntryAddressW tableEntryAddress
  simp

/-- **The table page at `(level, index)` of `root`** — level `0` is the root's
own page, a deeper level the page of the table its slot holds. -/
noncomputable def tablePageAt? (st : SystemState) (root : VSpaceRoot) (level index : Nat) :
    Option SeLe4n.PAddr :=
  if level = 0 then root.tableBase
  else (root.slotAt? level index).bind fun s => (st.getPageTable? s.table).map (·.base)

/-- WS-ZA ZA5.4: `tablePageAt?` with the slot found by first-order loops
(`VSpaceRoot.slotPresentIn`, `slotTableIn`), so no predicate closure or slot
`some` is built (`tablePageAt?_eq_loops`). -/
@[inline] def tablePageAtLoops (st : SystemState) (root : VSpaceRoot) (level index : Nat) :
    Option SeLe4n.PAddr :=
  if level = 0 then root.tableBase
  else if VSpaceRoot.slotPresentIn level index root.tables then
    (st.getPageTable? (VSpaceRoot.slotTableIn level index root.tables)).map (·.base)
  else none

@[csimp] theorem tablePageAt?_eq_loops : @tablePageAt? = @tablePageAtLoops := by
  funext st root level index
  unfold tablePageAt? tablePageAtLoops VSpaceRoot.slotAt?
  split
  · rfl
  · exact VSpaceRoot.find?_bind_eq_slotTableIn level index root.tables
      (fun t => (st.getPageTable? t).map (·.base))

/-- A table descriptor naming the table page at `base`. -/
noncomputable def tableDescriptorValue (base : SeLe4n.PAddr) : UInt64 :=
  descriptorToUInt64 (.table base)

/-- WS-ZA ZA5.4: `tableDescriptorValue` as its word, so the descriptor is not
built to be encoded (`tableDescriptorValue_eq_word`). -/
@[inline] def tableDescriptorWord (base : SeLe4n.PAddr) : UInt64 :=
  (base.word &&& tableAddrMask) ||| 0b11

@[csimp] theorem tableDescriptorValue_eq_word : @tableDescriptorValue = @tableDescriptorWord := rfl

/-- The hardware attributes of a thread's page (see the module docstring). -/
@[inline] def userPageAttributes (perms : PagePermissions) : PageAttributes :=
  { attrIndex  := userPageAttrIndex perms.cacheable
    ap         := if perms.write then (if perms.user && perms.read then .rwAll else .rwEL1)
                  else (if perms.user && perms.read then .roAll else .roEL1)
    sh         := .innerShareable
    af         := true
    pxn        := true
    uxn        := !(perms.execute && perms.user && perms.read && perms.cacheable)
    contiguous := false
    dirty      := false }

/-- The nG bit (ARM ARM D8.3): the translation is tagged with the ASID. -/
def notGlobalBit : UInt64 := (1 : UInt64) <<< 11

-- Extracts no boot-time constants into the kernel image.
set_option compiler.extract_closed false in
/-- **The page's permissions the hardware attributes leave open**, in the
descriptor's software bits (ARM ARM D8.3, bits [58:55], which the walker
ignores): read at 55, user at 56, execute at 57.  The attributes decide what
the walker grants; these keep the permissions the page was mapped with, so the
leaf entry is the whole translation and the kernel keeps no other copy of it
(WS-SX words row), as seL4 keeps none beside its PTEs. -/
@[inline] def softwarePermBits (perms : PagePermissions) : UInt64 :=
  (if perms.read then (1 : UInt64) <<< 55 else 0) |||
    (if perms.user then (1 : UInt64) <<< 56 else 0) |||
    (if perms.execute then (1 : UInt64) <<< 57 else 0)

/-- **The level-3 descriptor of a thread's page.** -/
noncomputable def userPageDescriptorValue (paddr : SeLe4n.PAddr) (perms : PagePermissions) : UInt64 :=
  descriptorToUInt64 (.page paddr (userPageAttributes perms)) ||| notGlobalBit |||
    softwarePermBits perms

/-- WS-ZA ZA5.4: the page descriptor's word computed directly — the page arm of
`descriptorToUInt64` with the attributes encoded in place, so neither the
descriptor nor its attributes record is built (`userPageDescriptorValue_eq_direct`). -/
def userPageDescriptorValueDirect (paddr : SeLe4n.PAddr) (perms : PagePermissions) : UInt64 :=
  (paddr.word &&& outputAddrMask) ||| encodePageAttributes (userPageAttributes perms) |||
    0b11 ||| notGlobalBit ||| softwarePermBits perms

@[csimp] theorem userPageDescriptorValue_eq_direct :
    @userPageDescriptorValue = @userPageDescriptorValueDirect := rfl

/-- The bits a page descriptor's permissions are read from: the memory
attribute index (cacheability, bits [4:2]), AP[2] (write, bit 7) and the
software bits (read, user, execute, bits [57:55]). -/
noncomputable def descriptorPermMask : UInt64 := 0x038000000000009C

/-- **The permissions a page descriptor carries** (`softwarePermBits`): write
where AP[2] is clear, cacheable where the attribute index is 0, read, user and
execute from the software bits. -/
@[inline] def descriptorPermissions (d : UInt64) : PagePermissions :=
  { read := (d >>> 55) &&& 1 == 1
    write := (d >>> 7) &&& 1 == 0
    execute := (d >>> 57) &&& 1 == 1
    user := (d >>> 56) &&& 1 == 1
    cacheable := (d >>> 2) &&& 7 == 0 }

/-- `descriptorPermissions` as compiled: the shared entry of
`PagePermissions.table` its five bits index, so a decode builds no permissions
value (`descriptorPermissions_eq_shared`). -/
@[inline] def descriptorPermissionsShared (d : UInt64) : PagePermissions :=
  PagePermissions.table[PagePermissions.bitsIndex ((d >>> 55) &&& 1 == 1) ((d >>> 7) &&& 1 == 0)
      ((d >>> 57) &&& 1 == 1) ((d >>> 56) &&& 1 == 1) ((d >>> 2) &&& 7 == 0)]'(by
    rw [PagePermissions.table_size]; exact PagePermissions.bitsIndex_lt _ _ _ _ _)

@[csimp] theorem descriptorPermissions_eq_shared :
    @descriptorPermissions = @descriptorPermissionsShared := by
  funext d
  unfold descriptorPermissionsShared
  rw [PagePermissions.table_get, PagePermissions.bitsIndex_eq,
    PagePermissions.ofNat_toNat_roundtrip]
  rfl

/-- The permissions read only the masked bits. -/
theorem descriptorPermissions_mask (d : UInt64) :
    descriptorPermissions d = descriptorPermissions (d &&& descriptorPermMask) := by
  have h : ∀ (k m : UInt64), m &&& (descriptorPermMask >>> k) = m → (d >>> k) &&& m =
      ((d &&& descriptorPermMask) >>> k) &&& m := by
    intro k m hm
    apply UInt64.toBitVec_inj.mp
    have hm' := congrArg UInt64.toBitVec hm
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight] at hm' ⊢
    simp only [BitVec.ushiftRight_eq', BitVec.ushiftRight_and_distrib] at hm' ⊢
    rw [BitVec.and_assoc, BitVec.and_comm (descriptorPermMask.toBitVec >>> _) m.toBitVec, hm']
  unfold descriptorPermissions
  rw [h 55 1 (by decide), h 7 1 (by decide), h 57 1 (by decide), h 56 1 (by decide),
    h 2 7 (by decide)]

private theorem or_and_mask_eq (a c m : UInt64) (h : a &&& m = 0) : (a ||| c) &&& m = c &&& m := by
  have h' := congrArg UInt64.toBitVec h
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_zero] at h' ⊢
  rw [BitVec.and_or_distrib_right, h', BitVec.zero_or]

/-- **A page descriptor is valid**: its type bits are `0b11`, so it is never the
invalid word `0`. -/
theorem userPageDescriptorValue_ne_zero (paddr : SeLe4n.PAddr) (perms : PagePermissions) :
    userPageDescriptorValue paddr perms ≠ 0 := by
  intro h
  have h3 : userPageDescriptorValue paddr perms &&& 3 = 3 := by
    rw [userPageDescriptorValue_eq_direct]
    unfold userPageDescriptorValueDirect
    rw [UInt64.or_assoc, UInt64.or_assoc, UInt64.or_assoc,
      or_and_mask_eq _ _ _ (by rw [UInt64.and_assoc]; exact UInt64.and_zero)]
    rcases perms with ⟨r, w, x, u, c⟩
    cases r <;> cases w <;> cases x <;> cases u <;> cases c <;> decide
  rw [h] at h3
  exact absurd h3 (by decide)

/-- **A page descriptor reads back the permissions it was written with.** -/
theorem descriptorPermissions_userPageDescriptorValue (paddr : SeLe4n.PAddr)
    (perms : PagePermissions) :
    descriptorPermissions (userPageDescriptorValue paddr perms) = perms := by
  rw [descriptorPermissions_mask, userPageDescriptorValue_eq_direct]
  unfold userPageDescriptorValueDirect
  rw [UInt64.or_assoc, UInt64.or_assoc, UInt64.or_assoc,
    or_and_mask_eq _ _ _ (by rw [UInt64.and_assoc]; exact UInt64.and_zero)]
  rcases perms with ⟨r, w, x, u, c⟩
  cases r <;> cases w <;> cases x <;> cases u <;> cases c <;> decide

private theorem natAnd_outputAddrMask (p : Nat) (hA : p % 4096 = 0) (hB : p < 2^48) :
    p &&& 0xFFFFFFFFF000 = p := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k <<< 12 := ⟨p >>> 12, by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega⟩
  have hk : k < 2^36 := by rw [Nat.shiftLeft_eq] at hB; omega
  have hM : (0xFFFFFFFFF000 : Nat) = (2^36 - 1) <<< 12 := by decide
  rw [hM, ← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hk]

/-- **A page descriptor's output address is its page's**, for a page-aligned
address inside the 48-bit output range: what reading a translation back off a
leaf entry decodes (`leafTranslationAt?`). -/
theorem userPageDescriptorValue_outputAddr (paddr : SeLe4n.PAddr) (perms : PagePermissions)
    (hA : paddr.toNat % 4096 = 0) (hB : paddr.toNat < 2^48) :
    (userPageDescriptorValue paddr perms &&& outputAddrMask).toNat = paddr.toNat := by
  have hRest : (encodePageAttributes (userPageAttributes perms) ||| 0b11 ||| notGlobalBit |||
      softwarePermBits perms) &&& outputAddrMask = 0 := by
    rcases perms with ⟨r, w, x, u, c⟩
    cases r <;> cases w <;> cases x <;> cases u <;> cases c <;> decide
  have hP : ((paddr.word &&& outputAddrMask) &&& outputAddrMask) =
      paddr.word &&& outputAddrMask := by
    rw [UInt64.and_assoc, UInt64.and_self]
  rw [userPageDescriptorValue_eq_direct]
  unfold userPageDescriptorValueDirect
  have hD : ∀ a b : UInt64, b &&& outputAddrMask = 0 → (a ||| b) &&& outputAddrMask = a &&& outputAddrMask := by
    intro a b hb
    apply UInt64.toBitVec_inj.mp
    have hb' := congrArg UInt64.toBitVec hb
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_zero] at hb' ⊢
    rw [BitVec.and_or_distrib_right, hb', BitVec.or_zero]
  rw [UInt64.or_assoc, UInt64.or_assoc, UInt64.or_assoc, hD _ _ (by
    rw [← UInt64.or_assoc, ← UInt64.or_assoc]; exact hRest), hP]
  rw [UInt64.toNat_and]
  exact natAnd_outputAddrMask _ hA hB

/-- **The store of descriptor `d` into `vaddr`'s leaf entry**: the level-3
entry the walker reads for `vaddr`.  `none` when the walk to `vaddr` has no
level-3 table — there is no entry the walker could read, so there is nothing to
write.  A map stores its page's descriptor, an unmap the invalid one. -/
@[inline] def descriptorStore? (st : SystemState) (root : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (d : UInt64) : Option PhysicalWrite :=
  if root.tableBase.isNone then none
  else (tablePageAt? st root 3 (PageTableSlot.indexOf 3 vaddr)).map fun l3 =>
    .storeDescriptor (tableEntryAddress l3 (vaddr.toNat >>> 12)) d

/-- `tablePageAt?` with the level and index as words: the level-`0` page is the
root's own, a deeper one the page of the table its slot holds, found by the
word loops (`tablePageAtW_eq`). -/
@[inline] def tablePageAtW (st : SystemState) (root : VSpaceRoot) (level index : UInt64) :
    Option SeLe4n.PAddr :=
  if level == 0 then root.tableBase
  else if VSpaceRoot.slotPresentInW level index root.tables then
    (st.getPageTable? (VSpaceRoot.slotTableInW level index root.tables)).map (·.base)
  else none

theorem tablePageAtW_eq (st : SystemState) (root : VSpaceRoot) (level index : UInt64) :
    tablePageAtW st root level index = tablePageAt? st root level.toNat index.toNat := by
  rw [tablePageAt?_eq_loops]
  unfold tablePageAtW tablePageAtLoops
  have h0 : (level == 0) = decide (level.toNat = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]; rfl
  simp only [h0, VSpaceRoot.slotPresentInW_eq, VSpaceRoot.slotTableInW_eq, decide_eq_true_eq]

-- Extracts no boot-time constants into the kernel image.
set_option compiler.extract_closed false in
/-- `descriptorStore?` on the address's word: the level-3 index and the page
number are shifts of the word (`descriptorStore?_eq_word`). -/
@[inline] def descriptorStoreW (st : SystemState) (root : VSpaceRoot) (vaddr : SeLe4n.VAddr)
    (d : UInt64) : Option PhysicalWrite :=
  if root.tableBase.isNone then none
  else (tablePageAtW st root 3 (PageTableSlot.indexOfW 3 vaddr)).map fun l3 =>
    .storeDescriptor (tableEntryAddressW l3 (vaddr.word >>> 12)) d

@[csimp] theorem descriptorStore?_eq_word : @descriptorStore? = @descriptorStoreW := by
  funext st root vaddr d
  unfold descriptorStore? descriptorStoreW
  have hI : (vaddr.word >>> 12).toNat = vaddr.toNat >>> 12 := by
    simp only [UInt64.toNat_shiftRight, SeLe4n.VAddr.toNat, SeLe4n.VAddr.val]; rfl
  simp only [tablePageAtW_eq, PageTableSlot.toNat_indexOfW, tableEntryAddressW_eq, hI,
    show (3 : UInt64).toNat = 3 from rfl]

/-- The descriptor word `root`'s proof-only view holds for `vaddr` — the
user-page descriptor of its translation, or the invalid descriptor where it has
none: what the leaf entry holds (`VSpaceRoot.leavesAgree`). -/
noncomputable def mappingDescriptorWord (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) : UInt64 :=
  match root.lookup vaddr with
  | some (paddr, perms) => userPageDescriptorValue paddr perms
  | none => 0

/-- **The store that makes memory agree with `root`'s mapping at `vaddr`**:
`descriptorStore?` of the descriptor the root's view holds there. -/
noncomputable def mappingStore? (st : SystemState) (root : VSpaceRoot) (vaddr : SeLe4n.VAddr) :
    Option PhysicalWrite :=
  descriptorStore? st root vaddr (mappingDescriptorWord root vaddr)

/-- **The store that makes memory agree with `root`'s slot `(level, index)`**:
the entry of the parent table page that names the level-`level` table, holding
its table descriptor when the slot is present and an invalid descriptor when it
is not.  `none` when the parent has no page. -/
noncomputable def slotStore? (st : SystemState) (root : VSpaceRoot) (level index : Nat) :
    Option PhysicalWrite :=
  (tablePageAt? st root (level - 1) (index >>> 9)).map fun parent =>
    .storeTableDescriptor (tableEntryAddress parent index)
      (match tablePageAt? st root level index with
       | some base => tableDescriptorValue base
       | none => 0)

/-- WS-ZA ZA5.4: the descriptor word a slot's store writes, out of line: inlined,
its two arms joined and the write carrying it was built at the join. -/
@[noinline] def slotDescriptorWord (st : SystemState) (root : VSpaceRoot) (level index : Nat) :
    UInt64 :=
  match tablePageAt? st root level index with
  | some base => tableDescriptorValue base
  | none => 0

/-- WS-ZA ZA5.4: `slotStore?` inlined into its readers, so the `Option` it
answers cancels against the reader's match (`slotStore?_eq_inline`). -/
@[inline] def slotStoreInline (st : SystemState) (root : VSpaceRoot) (level index : Nat) :
    Option PhysicalWrite :=
  (tablePageAt? st root (level - 1) (index >>> 9)).map fun parent =>
    .storeTableDescriptor (tableEntryAddress parent index) (slotDescriptorWord st root level index)

@[csimp] theorem slotStore?_eq_inline : @slotStore? = @slotStoreInline := rfl

/-- The level above a slot's, on words: `0` stays `0`, as `level - 1` does on
numbers. -/
@[inline] def parentLevelWord (level : UInt64) : UInt64 := if level == 0 then 0 else level - 1

theorem parentLevelWord_toNat (level : UInt64) : (parentLevelWord level).toNat = level.toNat - 1 := by
  unfold parentLevelWord
  by_cases h : level = 0
  · subst h; rfl
  · have h1 : 1 ≤ level.toNat := by
      have : level.toNat ≠ 0 := fun hc => h (UInt64.toNat_inj.mp (by rw [hc]; rfl))
      omega
    simp only [beq_iff_eq, h, ↓reduceIte]
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa using h1))]; rfl

/-- `slotDescriptorWord` with the level and index as words. -/
@[noinline] def slotDescriptorWordW (st : SystemState) (root : VSpaceRoot) (level index : UInt64) :
    UInt64 :=
  match tablePageAtW st root level index with
  | some base => tableDescriptorValue base
  | none => 0

/-- `slotStore?` with the level and index as words (`slotStoreW_eq`). -/
@[inline] def slotStoreW (st : SystemState) (root : VSpaceRoot) (level index : UInt64) :
    Option PhysicalWrite :=
  (tablePageAtW st root (parentLevelWord level) (index >>> 9)).map fun parent =>
    .storeTableDescriptor (tableEntryAddressW parent index) (slotDescriptorWordW st root level index)

theorem slotStoreW_eq (st : SystemState) (root : VSpaceRoot) (level index : UInt64) :
    slotStoreW st root level index = slotStore? st root level.toNat index.toNat := by
  have hI : (index >>> 9).toNat = index.toNat >>> 9 := by
    simp only [UInt64.toNat_shiftRight]; rfl
  unfold slotStoreW slotDescriptorWordW
  rw [slotStore?_eq_inline]
  unfold slotStoreInline slotDescriptorWord
  simp only [tablePageAtW_eq, parentLevelWord_toNat, hI, tableEntryAddressW_eq]

/-- **Record physical writes**: append `ws` to the writes still owed, in order
(`SystemState.recordPhysicalWrite`, the first of them starting a drained ledger
over). -/
def recordPhysicalWrites (st : SystemState) (ws : List PhysicalWrite) : SystemState :=
  { st with
    physicalWrites := st.physicalWrites.pushAllAfter st.physicalWritesDrained ws
    physicalWritesDrained := ws.isEmpty && st.physicalWritesDrained }

/-- WS-ZA ZA5.4: `recordPhysicalWrites` as compiled — inline, with the one-write
case a single `recordPhysicalWrite`, so a caller's `[w]` or `o.toList` meets the
match and neither the list nor the write is built (`recordPhysicalWrites_eq_inline`). -/
@[inline] def recordPhysicalWritesInline (st : SystemState) (ws : List PhysicalWrite) :
    SystemState :=
  match ws with
  | [] => st
  | [w] => st.recordPhysicalWrite w
  | ws => recordPhysicalWrites st ws

@[csimp] theorem recordPhysicalWrites_eq_inline :
    @recordPhysicalWrites = @recordPhysicalWritesInline := by
  funext st ws
  unfold recordPhysicalWritesInline
  match ws with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- **Drain the ledger** — the syscall seam's clear, in the atomic step that
commits the transition: the seam has handed the ledger to the HAL
(`SystemState.drainedPhysicalWrites`), so the state marks it drained and keeps
it, buffer and all, for the next transition to start over. -/
def clearPhysicalWrites (st : SystemState) : SystemState :=
  { st with physicalWritesDrained := true }

/-- Recording touches only the ledger: every other field frames. -/
@[simp] theorem recordPhysicalWrites_objects (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).objects = st.objects := rfl
@[simp] theorem recordPhysicalWrites_asidPools (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).asidPools = st.asidPools := rfl
@[simp] theorem recordPhysicalWrites_irqSignalLines (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).irqSignalLines = st.irqSignalLines := rfl
@[simp] theorem recordPhysicalWrites_scheduler (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).scheduler = st.scheduler := rfl
@[simp] theorem recordPhysicalWrites_machine (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).machine = st.machine := rfl
@[simp] theorem recordPhysicalWrites_tlb (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).tlb = st.tlb := rfl
@[simp] theorem recordPhysicalWrites_tlbShootdown (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).tlbShootdown = st.tlbShootdown := rfl
@[simp] theorem recordPhysicalWrites_perCoreTlb (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).perCoreTlb = st.perCoreTlb := rfl
@[simp] theorem recordPhysicalWrites_perCoreICache (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).perCoreICache = st.perCoreICache := rfl
@[simp] theorem recordPhysicalWrites_pendingIcacheMaintenance (st : SystemState)
    (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).pendingIcacheMaintenance = st.pendingIcacheMaintenance := rfl

@[simp] theorem recordPhysicalWrites_pending (st : SystemState) (ws : List PhysicalWrite) :
    (recordPhysicalWrites st ws).pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws := by
  cases ws with
  | nil =>
    simp only [recordPhysicalWrites, SystemState.pendingPhysicalWrites, List.isEmpty_nil,
      Bool.true_and, List.append_nil]
    rfl
  | cons w rest =>
    simp only [recordPhysicalWrites, SystemState.pendingPhysicalWrites, List.isEmpty_cons,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      PhysicalWriteLedger.toList_pushAllAfter_cons]
@[simp] theorem recordPhysicalWrites_nil (st : SystemState) :
    recordPhysicalWrites st [] = st := rfl

/-- Recording two lists of writes is recording them one after the other. -/
theorem recordPhysicalWrites_append (st : SystemState) (a b : List PhysicalWrite) :
    recordPhysicalWrites st (a ++ b) = recordPhysicalWrites (recordPhysicalWrites st a) b := by
  cases a with
  | nil => rfl
  | cons w rest =>
    cases b with
    | nil => simp
    | cons w' rest' =>
      simp only [recordPhysicalWrites, List.cons_append, List.isEmpty_cons, Bool.false_and,
        PhysicalWriteLedger.pushAllAfter, PhysicalWriteLedger.pushAll, List.foldl_append,
        List.foldl_cons, PhysicalWriteLedger.push]
@[simp] theorem clearPhysicalWrites_pending (st : SystemState) :
    (clearPhysicalWrites st).pendingPhysicalWrites = [] := rfl

/-- WS-SX SX53.2 part 4: **the global address space's `TTBR0_EL1` operands**,
seL4's `armKSGlobalUserVSpace`: the kernel's own boot tables
(`SystemState.globalVSpaceRoot`, which no ASID names), under ASID 0.  The HAL
reads `(0, 0)` as exactly that install (`Translation::Kernel`). -/
abbrev globalVSpaceOperands : UInt64 × UInt64 := (0, 0)

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **WS-BP BP7.2: what `TTBR0_EL1` takes for a thread** — its address space's
top-level table page and ASID, or `(0, 0)` for the kernel's own translation.

A thread runs in its own address space exactly when its `vspaceRoot` resolves
to an address space that owns a table page and carries a non-kernel ASID that
still names it (`SystemState.asidHolds`, seL4's `findVSpaceForASID` check in
`setVMRoot`); every other thread — an idle thread, one whose root is the kernel's boot root, one
whose root has no page yet or no ASID (a carved root not yet assigned), one
whose root's ASID pool was deleted — runs
in the global address space (`globalVSpaceOperands`, seL4's `setVMRoot`
fallback), which maps nothing at EL0.  `(0, 0)` is unambiguous because the HAL refuses a table page
at address `0` (it is the kernel image's). -/
def threadTranslationOperands (st : SystemState) (tid : SeLe4n.ThreadId) : UInt64 × UInt64 :=
  match st.getTcb? tid with
  | some tcb =>
    match st.getVSpaceRoot? tcb.vspaceRoot with
    | some root =>
      match root.tableBase with
      | some base =>
        if root.asid.toNat = 0 then globalVSpaceOperands
        else if st.asidHolds root.asid tcb.vspaceRoot then
          (base.word, root.asid.toNat.toUInt64)
        else globalVSpaceOperands
      | none => globalVSpaceOperands
    | none => globalVSpaceOperands
  | none => globalVSpaceOperands

/-- WS-SX SX53.2 part 4: **a thread whose root no ASID names runs in the global
address space** — seL4's `setVMRoot`, which installs `armKSGlobalUserVSpace`
when the thread's root is not a valid native root (`capVSIsMapped` clear: a
carved root not yet assigned). -/
theorem threadTranslationOperands_unassigned {st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} {root : VSpaceRoot} (hT : st.getTcb? tid = some tcb)
    (hR : st.getVSpaceRoot? tcb.vspaceRoot = some root) (hU : root.asid = SeLe4n.ASID.invalid) :
    threadTranslationOperands st tid = globalVSpaceOperands := by
  unfold threadTranslationOperands
  rw [hT]; dsimp only; rw [hR]; dsimp only
  cases root.tableBase with
  | none => rfl
  | some _ =>
    have h0 : root.asid.toNat = 0 := by rw [hU]; rfl
    simp only [h0, ↓reduceIte]

/-- WS-SX SX53.2 part 7: **a thread whose root its ASID no longer names runs in
the global address space** — seL4's `setVMRoot`, whose `findVSpaceForASID`
fails or finds another root once the root's ASID pool is deleted, and which
then installs `armKSGlobalUserVSpace`. -/
theorem threadTranslationOperands_stale {st : SystemState} {tid : SeLe4n.ThreadId}
    {tcb : TCB} {root : VSpaceRoot} (hT : st.getTcb? tid = some tcb)
    (hR : st.getVSpaceRoot? tcb.vspaceRoot = some root)
    (hS : st.asidHolds root.asid tcb.vspaceRoot = false) :
    threadTranslationOperands st tid = globalVSpaceOperands := by
  unfold threadTranslationOperands
  rw [hT]; dsimp only; rw [hR]; dsimp only
  cases root.tableBase with
  | none => rfl
  | some _ => by_cases h0 : root.asid.toNat = 0 <;> simp [h0, hS]

/-- WS-SX SX53.2 part 7: **a stale root is installed for no thread** — a root
whose ASID does not name it (its pool deleted, seL4's `deleteASIDPool`, and the
ASID perhaps since assigned to another root) is never what `TTBR0_EL1` takes:
every thread whose `vspaceRoot` is that root runs in the global address space.
It holds of every state, since the install reads the binding back
(`SystemState.asidHolds`, seL4's `findVSpaceForASID` check in `setVMRoot`), so
a core's restore (`restoreTargetOnCore`) never names the stale root either. -/
theorem threadTranslationOperands_staleRoot {st : SystemState} {rid : SeLe4n.ObjId}
    {root : VSpaceRoot} (hR : st.getVSpaceRoot? rid = some root)
    (hStale : st.asidLookup root.asid ≠ some rid) {tid : SeLe4n.ThreadId} {tcb : TCB}
    (hT : st.getTcb? tid = some tcb) (hV : tcb.vspaceRoot = rid) :
    threadTranslationOperands st tid = globalVSpaceOperands := by
  subst hV
  refine threadTranslationOperands_stale hT hR ?_
  cases hH : st.asidHolds root.asid tcb.vspaceRoot with
  | false => rfl
  | true => exact absurd (SystemState.asidLookup_of_asidHolds hH) hStale

/-- **WS-BP BP7.2**: a thread installs its own address space only through a
root that owns a table page and a non-kernel ASID — the operands are that
page and that ASID, or the kernel's `(0, 0)`. -/
theorem threadTranslationOperands_cases (st : SystemState) (tid : SeLe4n.ThreadId) :
    threadTranslationOperands st tid = (0, 0) ∨
    ∃ tcb root base, st.getTcb? tid = some tcb ∧
      st.getVSpaceRoot? tcb.vspaceRoot = some root ∧
      root.tableBase = some base ∧ root.asid.toNat ≠ 0 ∧
      st.asidHolds root.asid tcb.vspaceRoot = true ∧
      threadTranslationOperands st tid = (base.word, root.asid.toNat.toUInt64) := by
  unfold threadTranslationOperands
  split
  · rename_i tcb hTcb
    split
    · rename_i root hRoot
      split
      · rename_i base hBase
        by_cases hA : root.asid.toNat = 0
        · left; simp [hA]
        · by_cases hH : st.asidHolds root.asid tcb.vspaceRoot = true
          · right; exact ⟨tcb, root, base, hTcb, hRoot, hBase, hA, hH, by simp [hA, hH]⟩
          · left; simp [hA, hH]
      · left; rfl
    · left; rfl
  · left; rfl

/-- `threadTranslationOperands` in continuation form: the two words go to `k`,
so a caller builds neither the pair nor its boxed words
(`threadTranslationOperandsK_eq`).  WS-ZA ZA3.1. -/
@[inline] def threadTranslationOperandsK {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (k : UInt64 → UInt64 → α) : α :=
  match st.getTcb? tid with
  | some tcb =>
    match st.getVSpaceRoot? tcb.vspaceRoot with
    | some root =>
      match root.tableBase with
      | some base =>
        if root.asid.toNat = 0 then k 0 0
        else if st.asidHolds root.asid tcb.vspaceRoot then
          k base.word root.asid.toNat.toUInt64
        else k 0 0
      | none => k 0 0
    | none => k 0 0
  | none => k 0 0

theorem threadTranslationOperandsK_eq {α : Type} (st : SystemState) (tid : SeLe4n.ThreadId)
    (k : UInt64 → UInt64 → α) :
    threadTranslationOperandsK st tid k =
      k (threadTranslationOperands st tid).1 (threadTranslationOperands st tid).2 := by
  unfold threadTranslationOperandsK threadTranslationOperands
  cases st.getTcb? tid with
  | none => rfl
  | some tcb =>
    simp only []
    cases st.getVSpaceRoot? tcb.vspaceRoot with
    | none => rfl
    | some root =>
      simp only []
      cases root.tableBase with
      | none => rfl
      | some base =>
        by_cases hA : root.asid.toNat = 0
        · simp [hA]
        · by_cases hH : st.asidHolds root.asid tcb.vspaceRoot = true <;> simp [hA, hH]

end SeLe4n.Kernel.Architecture
