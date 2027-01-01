// SPDX-License-Identifier: MIT
//! VSpace operations — map and unmap.
//!
//! Lean: `SeLe4n/Kernel/API.lean` — `apiVspaceMap`, `apiVspaceUnmap`.

use sele4n_abi::args::{CacheFlushArgs, PagePerms, PageTableMapArgs, VSpaceMapArgs};
use sele4n_abi::{invoke_syscall, IpcBuffer, MessageInfo, SyscallRequest, SyscallResponse};
#[cfg(test)]
use sele4n_types::KernelError;
use sele4n_types::{CPtr, KernelResult, OperationId, VAddr};

/// Map a frame into a virtual address space — seL4's `seL4_ARM_Page_Map`.
///
/// Lean: the `.vspaceMap` arm of `dispatchCapabilityOnly` (API.lean), through
/// `resolvePageMapOperands` and `vspaceMapOrRemapFromFrameCap`.
///
/// **Authority (WS-BP BP7.1, WS-SX SX6.3).**  The call is an invocation of
/// `frame_cap`, a capability to the **frame** being mapped — authority over
/// the memory: the page installed is that frame's own base, so a caller can
/// map only memory it holds a frame capability for.  The frame capability
/// must carry `.read` (every mapping is at least readable), and `.write` as
/// well for a writable mapping (`IllegalAuthority` otherwise).
/// `vspace_root` is the address, **in the caller's CSpace**, of a capability
/// to the address space (held with `Write`), sent as the message's extra
/// capability 0 (`caps_or_badges[0]` of `buf`, the caller's IPC buffer); a
/// message naming none is `TruncatedMessage`, and a root its own ASID does
/// not resolve to is `InvalidCapability`.  A **device** frame may be mapped
/// neither executable nor cacheable, and a **RAM** frame must be mapped
/// cacheable (`PolicyDenied` otherwise): set `PagePerms::CACHEABLE` exactly
/// when the frame is RAM.  The address space must hold the tables on the
/// walk to `vaddr` (`page_table_map`); where one is missing the map is
/// refused with `FailedLookup` (seL4's `seL4_FailedLookup`), not the source's,
/// its lookup fault a missing capability with the bits the walk left (39, 30
/// or 21).
///
/// The mapping is recorded on the frame capability that made it, so deleting
/// or revoking that capability unmaps it.  Mapping again through a capability
/// whose recorded mapping is in place is seL4's remap, at the same address
/// space and address only.
///
/// The rights and attributes are passed as asked, as seL4's
/// `seL4_ARM_Page_Map` passes them: the kernel masks them by the capability's
/// rights and refuses no writable-and-executable request.  A caller that keeps
/// its pages write-or-execute exclusive checks `PagePerms::validate_wx` first.
#[inline]
pub fn vspace_map(
    frame_cap: CPtr,
    vspace_root: CPtr,
    vaddr: VAddr,
    perms: PagePerms,
    buf: &mut IpcBuffer,
) -> KernelResult<SyscallResponse> {
    let encoded = VSpaceMapArgs::from_perms(vaddr, perms).encode();
    buf.caps_or_badges[0] = vspace_root.raw();
    invoke_syscall(SyscallRequest {
        cap_addr: frame_cap,
        msg_info: MessageInfo::new_const(3, 1, 0),
        msg_regs: [encoded[0], encoded[1], encoded[2], 0],
        operation: OperationId::VSpaceMap,
        reply_cap: CPtr::NULL,
    })
}

/// Install an intermediate page table — seL4's `seL4_ARM_PageTable_Map`.
///
/// `table_cap` names the table (held with `Write`); `vspace_root` is the
/// address, **in the caller's CSpace**, of a capability to the address space
/// (held with `Write`), sent as the message's extra capability 0
/// (`caps_or_badges[0]` of `buf`, the caller's IPC buffer); the words are
/// `vaddr` and seL4's attributes word (0).  A message naming no extra
/// capability is `TruncatedMessage`.  The table is installed at the
/// shallowest level the walk to `vaddr` is missing, so three calls make an
/// address mappable; a fourth is refused with `TargetSlotOccupied` (seL4's `seL4_DeleteFirst`).  A carved
/// address space maps a frame only where its walk is complete; otherwise
/// `vspace_map` is refused with `FailedLookup` (seL4's `seL4_FailedLookup`), not
/// the source's, its lookup fault a missing capability with the bits the walk
/// left: 39, 30 or 21 where the level-1, level-2 or leaf table is missing.
///
/// Lean: `pageTableMap` (Architecture/PageTableInstall.lean), dispatched as
/// `OperationId.pageTableMap` in `API.lean` (WS-BP BP7.1, WS-SX SX6.3).
#[inline]
pub fn page_table_map(
    table_cap: CPtr,
    vspace_root: CPtr,
    vaddr: VAddr,
    buf: &mut IpcBuffer,
) -> KernelResult<SyscallResponse> {
    let args = PageTableMapArgs {
        vaddr: vaddr.raw(),
        attr: 0,
    };
    let encoded = args.encode();
    buf.caps_or_badges[0] = vspace_root.raw();
    invoke_syscall(SyscallRequest {
        cap_addr: table_cap,
        msg_info: MessageInfo::new_const(2, 1, 0),
        msg_regs: [encoded[0], encoded[1], 0, 0],
        operation: OperationId::PageTableMap,
        reply_cap: CPtr::NULL,
    })
}

/// Take an intermediate page table out of its address space — seL4's
/// `seL4_ARM_PageTable_Unmap`.  The table leaves with every table and
/// mapping beneath it, even while mappings pass through it; a frame
/// capability's record of such a mapping stays, and reads as not live.
///
/// Lean: `pageTableUnmap` (Architecture/PageTableInstall.lean), WS-BP BP7.1,
/// WS-SX SX42.1.
#[inline]
pub fn page_table_unmap(table_cap: CPtr) -> KernelResult<SyscallResponse> {
    invoke_syscall(SyscallRequest {
        cap_addr: table_cap,
        msg_info: MessageInfo::new_const(0, 0, 0),
        msg_regs: [0, 0, 0, 0],
        operation: OperationId::PageTableUnmap,
        reply_cap: CPtr::NULL,
    })
}

/// Assign an address space an ASID of a pool — seL4's
/// `seL4_ARM_ASIDPool_Assign`.
///
/// `pool_cap` names the pool (held with `Write`); `vspace_root` is the
/// address, **in the caller's CSpace**, of a capability to an address space
/// that has no ASID yet (held with `Write`), sent as the message's extra
/// capability 0 (`caps_or_badges[0]` of `buf`, the caller's IPC buffer); the
/// message carries no word.  A message naming no extra capability is
/// `TruncatedMessage`; an address space that already has an ASID, or a
/// capability to anything else, is `InvalidCapability`; a pool no longer in
/// the ASID table is `FailedLookup`; a full pool is `TargetSlotOccupied`
/// (seL4's `seL4_DeleteFirst`).  seLe4n also refuses, with `FlowDenied`, an
/// address space whose security label is not the pool's.
///
/// Lean: `asidPoolAssign` (Architecture/AsidPoolAssign.lean), dispatched as
/// `OperationId.asidPoolAssign` in `API.lean` (WS-SX SX53.2 part 3).
#[inline]
pub fn asid_pool_assign(
    pool_cap: CPtr,
    vspace_root: CPtr,
    buf: &mut IpcBuffer,
) -> KernelResult<SyscallResponse> {
    buf.caps_or_badges[0] = vspace_root.raw();
    invoke_syscall(SyscallRequest {
        cap_addr: pool_cap,
        msg_info: MessageInfo::new_const(0, 1, 0),
        msg_regs: [0, 0, 0, 0],
        operation: OperationId::AsidPoolAssign,
        reply_cap: CPtr::NULL,
    })
}

/// Make an ASID pool from an 8 KiB untyped — seL4's
/// `seL4_ARM_ASIDControl_MakePool`.
///
/// `control_cap` names the ASID-control capability (held with `Write`);
/// `untyped` is the address, **in the caller's CSpace**, of a capability to a
/// non-device untyped of exactly 8 KiB with no derivation child, sent as the
/// message's extra capability 0; `root` is the address of a CNode capability,
/// extra capability 1, and the pool capability is installed at the slot it
/// names by `index` and `depth` (seL4's `lookupTargetSlot`), as a derivation
/// child of the untyped's capability.  A message with fewer than two words or
/// two extra capabilities is `TruncatedMessage`; a full ASID table is
/// `TargetSlotOccupied` (seL4's `seL4_DeleteFirst`); a capability that is no
/// such untyped's is `InvalidCapability`; an untyped with a child is
/// `RevocationRequired` (`seL4_RevokeFirst`); an occupied destination is
/// `TargetSlotOccupied`.  seLe4n puts the pool in a table slot of the
/// untyped's security label, and refuses with `TargetSlotOccupied` when the
/// label has none free.
///
/// Lean: `asidControlMakePool` (Architecture/AsidControlMakePool.lean),
/// dispatched as `OperationId.asidControlMakePool` in `API.lean` (WS-SX SX53.2
/// part 6).
#[inline]
pub fn asid_control_make_pool(
    control_cap: CPtr,
    untyped: CPtr,
    root: CPtr,
    index: CPtr,
    depth: u64,
    buf: &mut IpcBuffer,
) -> KernelResult<SyscallResponse> {
    buf.caps_or_badges[0] = untyped.raw();
    buf.caps_or_badges[1] = root.raw();
    invoke_syscall(SyscallRequest {
        cap_addr: control_cap,
        msg_info: MessageInfo::new_const(2, 2, 0),
        msg_regs: [index.raw(), depth, 0, 0],
        operation: OperationId::AsidControlMakePool,
        reply_cap: CPtr::NULL,
    })
}

/// Unmap the page a frame capability mapped — seL4's `seL4_ARM_Page_Unmap`.
///
/// Invoked on the frame capability with no message word: the kernel removes
/// the mapping that capability records (only while the address still maps
/// that frame) and clears the record.  A capability that records no mapping
/// unmaps nothing and succeeds.
///
/// Lean: `vspaceUnmapFrameCap` (Capability/FrameFinalise.lean), the `.vspaceUnmap`
/// arm of `dispatchCapabilityOnly` (API.lean) — requires `.read` on `frame_cap`.
#[inline]
pub fn vspace_unmap(frame_cap: CPtr) -> KernelResult<SyscallResponse> {
    invoke_syscall(SyscallRequest {
        cap_addr: frame_cap,
        msg_info: MessageInfo::new_const(0, 0, 0),
        msg_regs: [0, 0, 0, 0],
        operation: OperationId::VSpaceUnmap,
        reply_cap: CPtr::NULL,
    })
}

/// One cache maintenance invocation: `op` on `cap` with the range `[start, end)`.
#[inline]
fn cache_flush(cap: CPtr, op: OperationId, start: u64, end: u64) -> KernelResult<SyscallResponse> {
    let encoded = CacheFlushArgs { start, end }.encode();
    invoke_syscall(SyscallRequest {
        cap_addr: cap,
        msg_info: MessageInfo::new_const(2, 0, 0),
        msg_regs: [encoded[0], encoded[1], 0, 0],
        operation: op,
        reply_cap: CPtr::NULL,
    })
}

/// **WS-SX SX77.1**: clean `[start, end)` of an address space to the Point of
/// Coherency — seL4's `seL4_ARM_VSpace_Clean_Data`.
///
/// Invoked on the VSpace root capability; no right is asked of it, as in seL4.
/// The range lies inside the one page `start` lies in.  Refused
/// `InvalidArgument` (argument 1) when `end <= start`, `IllegalOperation` past
/// the user range or on memory that is not cacheable RAM, `InvalidCapability`
/// for a root that holds no ASID, and `RangeError` across the page's end.  An
/// unmapped `start` succeeds with nothing done: no stale data can be cached
/// for it.
///
/// Lean: `Architecture.vspaceFlush .clean` (Architecture/CacheFlush/Spec.lean).
#[inline]
pub fn vspace_clean_data(vspace_cap: CPtr, start: u64, end: u64) -> KernelResult<SyscallResponse> {
    cache_flush(vspace_cap, OperationId::VSpaceCleanData, start, end)
}

/// **WS-SX SX77.1**: invalidate `[start, end)` of an address space — seL4's
/// `seL4_ARM_VSpace_Invalidate_Data`.  As [`vspace_clean_data`], and refused
/// `IllegalOperation` on a mapping without the write right.  seLe4n cleans
/// before it invalidates, so stores still in the cache are written back rather
/// than lost; a caller that has just had a device write the memory sees the
/// device's data either way.
#[inline]
pub fn vspace_invalidate_data(
    vspace_cap: CPtr,
    start: u64,
    end: u64,
) -> KernelResult<SyscallResponse> {
    cache_flush(vspace_cap, OperationId::VSpaceInvalidateData, start, end)
}

/// **WS-SX SX77.1**: clean and invalidate `[start, end)` of an address space —
/// seL4's `seL4_ARM_VSpace_CleanInvalidate_Data`.  As [`vspace_clean_data`].
#[inline]
pub fn vspace_clean_invalidate_data(
    vspace_cap: CPtr,
    start: u64,
    end: u64,
) -> KernelResult<SyscallResponse> {
    cache_flush(
        vspace_cap,
        OperationId::VSpaceCleanInvalidateData,
        start,
        end,
    )
}

/// **WS-SX SX77.1**: publish freshly written instructions in `[start, end)` of
/// an address space — seL4's `seL4_ARM_VSpace_Unify_Instruction`.
///
/// After writing code through a writable mapping (a JIT, a loader) the stores
/// sit in the data cache, while an instruction fetch reads at the Point of
/// Unification; without this call the fetch may see the page's old contents,
/// even on the core that wrote it.  As [`vspace_clean_data`] otherwise.
#[inline]
pub fn vspace_unify_instruction(
    vspace_cap: CPtr,
    start: u64,
    end: u64,
) -> KernelResult<SyscallResponse> {
    cache_flush(vspace_cap, OperationId::VSpaceUnifyInstruction, start, end)
}

/// **WS-SX SX77.1**: clean `[start, end)` of a mapped frame, as offsets into
/// the frame — seL4's `seL4_ARM_Page_Clean_Data`.
///
/// Invoked on the frame capability, no right asked.  Refused
/// `IllegalOperation` when the capability records no mapping or the memory is
/// not cacheable RAM, `FailedLookup` when its ASID resolves no root,
/// `InvalidArgument` (1) when `end <= start` and (0) past the frame's end, and
/// `InvalidCapability` when the mapping the capability records is no longer in
/// the table.
///
/// Lean: `Architecture.pageFlush .clean` (Architecture/CacheFlush/Spec.lean).
#[inline]
pub fn page_clean_data(frame_cap: CPtr, start: u64, end: u64) -> KernelResult<SyscallResponse> {
    cache_flush(frame_cap, OperationId::PageCleanData, start, end)
}

/// **WS-SX SX77.1**: invalidate `[start, end)` of a mapped frame — seL4's
/// `seL4_ARM_Page_Invalidate_Data`.  As [`page_clean_data`], refused
/// `IllegalOperation` on a mapping without the write right, and performed as a
/// clean and invalidate.
#[inline]
pub fn page_invalidate_data(
    frame_cap: CPtr,
    start: u64,
    end: u64,
) -> KernelResult<SyscallResponse> {
    cache_flush(frame_cap, OperationId::PageInvalidateData, start, end)
}

/// **WS-SX SX77.1**: clean and invalidate `[start, end)` of a mapped frame —
/// seL4's `seL4_ARM_Page_CleanInvalidate_Data`.  As [`page_clean_data`].
#[inline]
pub fn page_clean_invalidate_data(
    frame_cap: CPtr,
    start: u64,
    end: u64,
) -> KernelResult<SyscallResponse> {
    cache_flush(frame_cap, OperationId::PageCleanInvalidateData, start, end)
}

/// **WS-SX SX77.1**: publish freshly written instructions in `[start, end)` of
/// a mapped frame — seL4's `seL4_ARM_Page_Unify_Instruction`.  As
/// [`page_clean_data`].
#[inline]
pub fn page_unify_instruction(
    frame_cap: CPtr,
    start: u64,
    end: u64,
) -> KernelResult<SyscallResponse> {
    cache_flush(frame_cap, OperationId::PageUnifyInstruction, start, end)
}

/// **WS-SX SX77.1**: the physical address of a frame — seL4's
/// `seL4_ARM_Page_GetAddress`.  Invoked on the frame capability with no
/// message registers; the address returns in the first message register.  A
/// driver hands it to a device for DMA.
///
/// Lean: `Architecture.pageGetAddressOnCore` (Architecture/PageGetAddress/Spec.lean).
#[inline]
pub fn page_get_address(frame_cap: CPtr) -> KernelResult<u64> {
    let resp = invoke_syscall(SyscallRequest {
        cap_addr: frame_cap,
        msg_info: MessageInfo::new_const(0, 0, 0),
        msg_regs: [0; 4],
        operation: OperationId::PageGetAddress,
        reply_cap: CPtr::NULL,
    })?;
    Ok(resp.msg_regs[0])
}

/// Convenience: map a read-only page of RAM.
pub fn vspace_map_read_only(
    frame_cap: CPtr,
    vspace_root: CPtr,
    vaddr: VAddr,
    buf: &mut IpcBuffer,
) -> KernelResult<SyscallResponse> {
    vspace_map(
        frame_cap,
        vspace_root,
        vaddr,
        PagePerms::READ | PagePerms::CACHEABLE,
        buf,
    )
}

/// Convenience: map a read-write page of RAM.
pub fn vspace_map_read_write(
    frame_cap: CPtr,
    vspace_root: CPtr,
    vaddr: VAddr,
    buf: &mut IpcBuffer,
) -> KernelResult<SyscallResponse> {
    vspace_map(
        frame_cap,
        vspace_root,
        vaddr,
        PagePerms::READ | PagePerms::WRITE | PagePerms::CACHEABLE,
        buf,
    )
}

/// Convenience: map a read-execute page (code) of RAM.
pub fn vspace_map_read_execute(
    frame_cap: CPtr,
    vspace_root: CPtr,
    vaddr: VAddr,
    buf: &mut IpcBuffer,
) -> KernelResult<SyscallResponse> {
    vspace_map(
        frame_cap,
        vspace_root,
        vaddr,
        PagePerms::READ | PagePerms::EXECUTE | PagePerms::CACHEABLE,
        buf,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn write_and_execute_reach_the_kernel() {
        let wx = PagePerms::READ | PagePerms::WRITE | PagePerms::EXECUTE | PagePerms::CACHEABLE;
        let encoded = VSpaceMapArgs::from_perms(VAddr::from(0x1000u64), wx).encode();
        // CanRead | CanWrite, and the attributes without ExecuteNever.
        assert_eq!(encoded[1], 3);
        assert_eq!(encoded[2] & 4, 0);
    }
}
