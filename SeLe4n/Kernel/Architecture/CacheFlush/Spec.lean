-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.PerCoreCacheModel

/-!
# Cache maintenance invocations (WS-SX SX77.1)

seL4's eight cache maintenance invocations, as seL4 17.0.0 writes them
(`arch/arm/64/kernel/vspace.c`): on an address space, `ARMVSpaceClean_Data`,
`ARMVSpaceInvalidate_Data`, `ARMVSpaceCleanInvalidate_Data` and
`ARMVSpaceUnify_Instruction` (`decodeARMVSpaceRootInvocation`, labels 39–42),
a range of virtual addresses inside one page; on a frame,
`ARMPageClean_Data`, `ARMPageInvalidate_Data`, `ARMPageCleanInvalidate_Data`
and `ARMPageUnify_Instruction` (`decodeARMFrameInvocation`, labels 48–51), a
range of offsets inside the frame.  Each checks in seL4's order and answers
seL4's error at each check; on success it records the maintenance on the
physical write ledger, which the HAL performs after the commit
(`PhysicalWrite.cleanDataRange`, `PhysicalWrite.cleanInvalidateDataRange`,
`PhysicalWrite.unifyPage`).  None writes an object, a table or a scheduler
field: the maintenance is the only effect.

## Invalidate is performed as clean and invalidate

`Invalidate_Data` is performed as `DC CIVAC`, a clean followed by the
invalidate, not as seL4's `DC IVAC`, a hardening (`CacheFlushOp.dataWrite`):

* **No correct driver can tell the difference.**  A dirty line may be written
  back by the hardware at any moment, whenever it is evicted, so no program can
  rely on a dirty line being discarded rather than written: a driver correct
  under seL4 cleans its buffer before a device writes it and invalidates after,
  and at the invalidate no line of the buffer is dirty, so the clean writes
  nothing.
* **A plain invalidate could uncover older memory.**  The kernel zeroes a page
  through the data cache when it carves it (`PhysicalWrite.zeroPage`) and
  when an untyped is reset (`PhysicalWrite.zeroRange`); until a line of zeroes
  is written back, memory still holds the bytes the page's previous owner left.
  `DC IVAC` on such a line drops the zeroes and the next read returns the
  previous owner's bytes — a channel between the page's two owners.  The clean
  writes the zeroes back first.
* **A plain invalidate would let one sharer discard another's writes.**  No
  capability right is asked (below), and the address space's capability
  reaches every mapping of the space, so a thread that can flush a shared
  writable page is not the only thread writing it.  `DC IVAC` would drop the
  lines the other thread wrote and the cache has not yet written back, and
  memory would keep the older bytes; the clean writes them back first, so a
  flush never loses a write.
* **The model stays value-transparent**: no data cache operation changes what
  any reader sees, so the ghost memory needs no cache and no maintenance
  invocation writes it.

## Rights

seL4 17.0.0 asks no right of the invoked capability for any of the eight, nor
for `GetAddress` (`arch/arm/64/kernel/vspace.c`: `decodeARMVSpaceRootInvocation`
and `decodeARMFrameInvocation` read no `cap_rights` and no `capFVMRights` on
these labels), and `operationRequiredRight` gives `none` for each.  The one
rights check is on the **mapping**: `Invalidate_Data` on a translation whose
descriptor is not read-write is `IllegalOperation`
(`decodeARMVSpaceRootInvocation`, `vmRightsFromPTE(pte) != VMReadWrite`, and
the same test in `decodeARMFrameInvocation`); seLe4n refuses it the same way
(`CacheFlushOp.dataWrite`).  A frame capability's own mapping carries no more
than the capability's rights (Page_Map masks them, `maskedPageMapRights`), so
a read-only frame capability can clean its page but not invalidate it.

## The physical window

seLe4n performs the maintenance through the kernel's own window onto RAM, as
seL4's EL2 build does (`CONFIG_ARM_HYPERVISOR_SUPPORT`, `paddr_to_pptr`): the
HAL admits only a range inside one page of RAM.  As that build refuses a range
outside the kernel's physical window (`IllegalOperation`), a mapping that is
not cacheable RAM (a device mapping) is refused `IllegalOperation`.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n
open SeLe4n.Model

/-- **WS-SX SX77.1: the operation one of the eight invocations performs**
(seL4's `doFlush` switch). -/
inductive CacheFlushOp where
  /-- `Clean_Data`: write every dirty line of the range back to the Point of
  Coherency (`DC CVAC`). -/
  | clean
  /-- `Invalidate_Data`: performed as `cleanInvalidate` (module docstring). -/
  | invalidate
  /-- `CleanInvalidate_Data`: clean each line of the range, then drop it
  (`DC CIVAC`). -/
  | cleanInvalidate
  /-- `Unify_Instruction`: clean to the Point of Unification, then invalidate
  the instruction lines (`ICacheInvalidation.unifyPage`). -/
  | unify

namespace CacheFlushOp

/-- **The operation needs a writable mapping**: seL4 at EL1 refuses
`Invalidate_Data` on a mapping without write rights (`vmRightsFromPTE(pte) !=
VMReadWrite`, `IllegalOperation`), and seLe4n keeps the refusal though it
performs the invalidate as a clean and invalidate: the rights a capability
holder needs are seL4's. -/
@[inline] def dataWrite : CacheFlushOp → Bool
  | .invalidate => true
  | _ => false

end CacheFlushOp

/-- seL4's `USER_TOP` on seLe4n's address spaces: the last address a thread's
translation can name (`VAddr.isCanonical`, 48 bits). -/
@[inline] def cacheFlushUserTop : UInt64 := 0xFFFFFFFFFFFF

/-- The offset mask of a 4 KiB page, the one page size a frame has. -/
@[inline] def cacheFlushPageMask : UInt64 := 0xFFF

/-- **The maintenance a flush records**, once its checks pass: `bytes` bytes
from `offset` in the page at `page` (the range lies inside the page).  A data
operation records its range on the physical write ledger; a unify records the
page's unify and retires the page's instruction lines on every core, as
`.vspaceUnifyInstruction` always has (`ICacheInvalidation.unifyPage`, which
covers the whole page and so the range).  The identity on everything else. -/
@[inline] def cacheFlushEffect (op : CacheFlushOp) (page : SeLe4n.PAddr)
    (offset bytes : UInt64) (st : SystemState) : SystemState :=
  match op with
  | .clean =>
    recordPhysicalWrites st [.cleanDataRange (SeLe4n.PAddr.ofWord (page.word + offset)) bytes]
  | .invalidate | .cleanInvalidate =>
    recordPhysicalWrites st
      [.cleanInvalidateDataRange (SeLe4n.PAddr.ofWord (page.word + offset)) bytes]
  | .unify =>
    recordPhysicalWrites (icInvalidateBroadcast st icBroadcastReach (.unifyPage page))
      [.unifyPage page]

/-- **seL4's `ARMVSpace*` flush** (`decodeARMVSpaceRootInvocation` and
`performVSpaceFlush`): the range `[start, stop)` in the address space whose
root is `rootId`, the root the invoked capability names.  In seL4's order:

1. `stop ≤ start` is `InvalidArgument 1`;
2. `stop` past `USER_TOP` is `IllegalOperation`;
3. a root that holds no ASID is `InvalidCapability 0` (`isValidNativeRoot`);
4. an ASID that resolves no root is `FailedLookup` (not the source, an
   invalid root), and one that resolves another root `InvalidCapability 0`;
5. a page `start` lies in that the root does not map succeeds with nothing
   done, as seL4 answers it ("there can't be any stale cached data");
6. a range crossing the page's end is `RangeError start` to the page's last
   byte;
7. a mapping that is not cacheable RAM is `IllegalOperation` (the physical
   window), and `Invalidate_Data` on a mapping without write rights
   `IllegalOperation`;
8. the maintenance (`cacheFlushEffect`). -/
noncomputable def vspaceFlush (op : CacheFlushOp) (rootId : SeLe4n.ObjId)
    (start stop : UInt64) : Kernel Unit :=
  fun st =>
    if stop ≤ start then .error (.invalidArgument 1)
    else if stop > cacheFlushUserTop then .error .illegalState
    else
      match st.getVSpaceRoot? rootId with
      | none => .error (.invalidCapability 0)
      | some root =>
        if root.asid = SeLe4n.ASID.invalid then .error (.invalidCapability 0)
        else
          match resolveAsidRoot st root.asid with
          | none => .error (.failedLookup false .invalidRoot)
          | some (found, _) =>
            if found ≠ rootId then .error (.invalidCapability 0)
            else
              let base := start &&& ~~~cacheFlushPageMask
              match leafTranslationAt? st rootId (SeLe4n.VAddr.ofWord base) with
              | none => .ok ((), st)
              | some (page, perms) =>
                if base ≠ ((stop - 1) &&& ~~~cacheFlushPageMask) then
                  .error (.rangeError start (base + cacheFlushPageMask))
                else if !perms.cacheable then .error .illegalState
                else if op.dataWrite && !perms.write then .error .illegalState
                else .ok ((), cacheFlushEffect op page (start &&& cacheFlushPageMask)
                  (stop - start) st)

/-- **seL4's `ARMPage*` flush** (`decodeARMFrameInvocation` and
`performPageFlush`): the offsets `[start, stop)` of the frame `frameId`, which
the invoked capability names, at the mapping `mapping` the capability records.
In seL4's order:

1. a capability that records no mapping is `IllegalOperation`;
2. an ASID that resolves no root is `FailedLookup` (not the source, an
   invalid root);
3. `stop ≤ start` is `InvalidArgument 1`;
4. a range outside the frame's page is `InvalidArgument 0`;
5. a record gone stale — the address no longer maps this frame's page — is
   `InvalidCapability 0`;
6. a mapping that is not cacheable RAM is `IllegalOperation` (the physical
   window), and `Invalidate_Data` on a mapping without write rights
   `IllegalOperation`;
7. the maintenance (`cacheFlushEffect`). -/
noncomputable def pageFlush (op : CacheFlushOp) (frameId : SeLe4n.ObjId)
    (mapping : Option FrameMapping) (start stop : UInt64) : Kernel Unit :=
  fun st =>
    match mapping with
    | none => .error .illegalState
    | some m =>
      match resolveAsidRoot st m.asid with
      | none => .error (.failedLookup false .invalidRoot)
      | some (rootId, _) =>
        if stop ≤ start then .error (.invalidArgument 1)
        else if start > cacheFlushPageMask || stop > cacheFlushPageMask + 1 then
          .error (.invalidArgument 0)
        else
          match st.getFrame? frameId with
          | none => .error (.invalidCapability 0)
          | some f =>
            match leafTranslationAt? st rootId m.vaddr with
            | none => .error (.invalidCapability 0)
            | some (page, perms) =>
              if page ≠ f.base then .error (.invalidCapability 0)
              else if !perms.cacheable then .error .illegalState
              else if op.dataWrite && !perms.write then .error .illegalState
              else .ok ((), cacheFlushEffect op page start (stop - start) st)

end SeLe4n.Kernel.Architecture
