// SPDX-License-Identifier: MIT
//! Syscall identifier enumeration — 1:1 mapping from `SeLe4n.Model.OperationId`.
//!
//! Lean source: `SeLe4n/Model/Object/Types.lean` lines 601–710.

use crate::rights::AccessRight;

/// Syscall identifier. 53 variants matching the Lean `OperationId` inductive.
///
/// The `toNat` encoding from Lean is reflected in the `#[repr(u64)]` discriminants.
/// Numbers 8, the retired in-place `lifecycleRetype`, 34, the retired
/// `tcbSetFaultHandler`, and 37, the retired untyped reset, are reserved: no
/// variant carries them and they are never reassigned (see
/// [`OperationId::RETIRED`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u64)]
pub enum OperationId {
    // IPC
    Send = 0,
    Receive = 1,
    Call = 2,
    Reply = 3,
    // CSpace
    CSpaceMint = 4,
    CSpaceCopy = 5,
    CSpaceMove = 6,
    CSpaceDelete = 7,
    // 8: retired (WS-ZA ZA5.4 part 14, the in-place retype); reserved.
    // VSpace
    VSpaceMap = 9,
    VSpaceUnmap = 10,
    // 11-13: retired (the service registry's register, revoke, query); reserved.
    // Notification (V2-A)
    NotificationSignal = 14,
    NotificationWait = 15,
    // Compound IPC (V2-C)
    ReplyRecv = 16,
    // SchedContext (WS-Z Z5-J)
    SchedContextConfigure = 17,
    SchedContextBind = 18,
    SchedContextUnbind = 19,
    // Thread lifecycle (WS-AB D1)
    TcbSuspend = 20,
    TcbResume = 21,
    // Priority management (WS-AB D2)
    TcbSetPriority = 22,
    TcbSetMCPriority = 23,
    // IPC buffer configuration (WS-AB D3)
    TcbSetIPCBuffer = 24,
    // CPU-affinity configuration (WS-SM SM5.H.4)
    TcbSetAffinity = 25,
    // Notification binding (WS-SM SM6.B)
    TcbBindNotification = 26,
    TcbUnbindNotification = 27,
    // Reply-cap mint (WS-SM SM6.D / PR #822 Phase H): derive a `.replyCap` from an
    // `.object` cap to a retyped Reply object.
    MintReplyCap = 28,
    // seL4's `seL4_ARM_VSpace_Unify_Instruction` (WS-SX SX77.1): publish
    // freshly written code in a range of an address space — an instruction
    // fetch reads at the Point of Unification, so stores still only in the data
    // cache are cleaned there first.  Invoked on the VSpace root capability
    // with the range's start and end in message registers 0 and 1.
    VSpaceUnifyInstruction = 29,
    // Declassification (WS-SM SM8.C.9): authorize and audit a cross-domain
    // downgrade.  The one syscall whose authority is a *policy* rather than a
    // capability alone — the base lattice must deny the flow and the configured
    // declassification policy must permit it — and whose entire state effect is
    // one entry appended to the kernel's declassification audit trail.
    Declassify = 30,
    // Audit-trail access (WS-SM SM9.A.6).  Two syscalls rather than one with a
    // mode operand, so authority stays per-operation: `required_right` is keyed
    // on the `OperationId`, and a monitoring deployment can therefore hand out a
    // read-only audit capability that provably cannot drain.
    //
    // Both are gated first on the capability *targeting* the audit trail
    // (`CapTarget::AuditTrail` in the Lean model), not merely on carrying the
    // right: `syscallLookupCap` never constrains a capability's target, so a
    // rights-only gate would be reachable by any thread holding any readable
    // capability.
    AuditRead = 31,
    AuditDrain = 32,
    // Data-carrying declassification (WS-SM SM9.C.8): signal a notification
    // whose badge may cross a boundary the base lattice denies.
    //
    // Unlike `Declassify`, which authorizes a downgrade and records it without
    // moving any user data, this one performs the real delivery — the badge
    // lands where an ordinary `NotificationSignal` would put it — and gates the
    // signaller's hop into the notification.  The onward delivery needs no gate:
    // only a thread of the notification's own label can wait on it or be bound
    // to it, so that flow is the identity flow.
    DeclassifySignal = 33,
    // 34: retired (WS-SX SX6.5, `tcbSetFaultHandler`: seL4-MCS installs the
    // fault endpoint in `TCB_SetSpace`, extra capability 0); reserved.
    /// WS-RR RR8.16 (`v0.35.190`): revoke every capability derived from the one
    /// in the named slot — seL4's `seL4_CNode_Revoke`.
    ///
    /// The source slot itself **survives**: revocation destroys a capability's
    /// derivations, not the capability, which is what distinguishes it from
    /// `CSpaceDelete`.  It takes the
    /// delete's argument layout (one message register naming the slot), since
    /// both name one slot of the invoked CNode.
    CspaceRevoke = 35,
    /// WS-BP BP7.1 (`v0.36.5`): carve a frame out of an untyped the caller
    /// holds — seL4's `seL4_Untyped_Retype` at the frame type.
    ///
    /// Invoked on the **untyped** capability (`Retype` right).  `x2` is the
    /// object type (only the frame tag, 8, is carved), `x3` the object id the
    /// frame takes, `x4` the address of a writable capability to the
    /// destination CNode and `x5` the empty slot the new frame capability goes
    /// to.  The frame is the page at the untyped's watermark, a device untyped
    /// yields a device frame, and a RAM page is zeroed before the capability
    /// exists.  The only way a frame — and so mappable memory — comes to exist.
    UntypedRetype = 36,
    // 37: retired (WS-SX SX7.1, the untyped reset); reserved.
    /// WS-BP BP7.1 (`v0.36.11`): set a suspended thread's CSpace and VSpace
    /// roots — seL4's `TCB_SetSpace`.
    ///
    /// Invoked on the **target TCB** capability (`Write` right).  x2 = the
    /// address, in the caller's CSpace, of a capability to the new CSpace root
    /// (a CNode, held with `Grant` and `Write`); x3 = the address of a
    /// capability to the new VSpace root (held with `Write`).  Refused unless
    /// the target is suspended.
    TcbSetSpace = 38,
    /// WS-BP BP7.1 (`v0.36.12`): install an intermediate page table — seL4's
    /// `seL4_ARM_PageTable_Map`.
    ///
    /// Invoked on the **page-table** capability (`Write` right).  x2 = the
    /// address, in the caller's CSpace, of a capability to the address space
    /// (held with `Write`); x3 = a virtual address whose walk the table serves.
    /// The table is installed at the shallowest level that walk is missing.
    PageTableMap = 39,
    /// WS-BP BP7.1 (`v0.36.12`): take an intermediate page table out of the
    /// address space it is installed in — seL4's `seL4_ARM_PageTable_Unmap`.
    /// Invoked on the page-table capability (`Write` right), with no message
    /// registers; refused while anything still translates through the table.
    PageTableUnmap = 40,
    /// WS-ZA ZA4.3: give up the rest of the caller's allotment — seL4's
    /// `seL4_Yield` under MCS.  A thread bound to a scheduling context forfeits
    /// its remaining budget until the next refill; an unbound thread ends its
    /// time slice and goes behind the threads of its priority.  Invokes no
    /// capability: x0 and the message registers are ignored.
    Yield = 41,
    /// WS-ZA ZA6.9: read and reset a scheduling context's consumed time —
    /// seL4's `seL4_SchedContext_Consumed`.  Invoked on the scheduling-context
    /// capability (`Write` right), with no message registers; the consumed time
    /// returns in the first message register (x2) with a one-register
    /// `MessageInfo` in x1.
    SchedContextConsumed = 42,
    /// WS-ZA ZA6.29: yield to the thread bound to a scheduling context —
    /// seL4's `seL4_SchedContext_YieldTo`.  Invoked on the scheduling-context
    /// capability (`Write` right), with no message registers; the consumed time
    /// returns in the first message register (x2) with a one-register
    /// `MessageInfo` in x1, written when the call returns or, when the caller
    /// yielded its core to the target, when the caller next runs.
    SchedContextYieldTo = 43,
    /// WS-ZA ZA6.32: acknowledge an interrupt line — seL4's
    /// `seL4_IRQHandler_Ack`.  Invoked on the interrupt-handler capability
    /// (`Write` right), with no message registers: the line the capability
    /// names, masked since the kernel delivered it, is unmasked at the
    /// interrupt controller.  Returns no value.
    IrqHandlerAck = 44,
    /// WS-ZA ZA6.32: issue an interrupt-handler capability — seL4's
    /// `seL4_IRQControl_Get`.  Invoked on the interrupt-control capability
    /// (`Write` right): x2 the line, x3 the address of the CNode the handler
    /// capability is issued into, x4 the slot in it.  Refused for a line that
    /// is no device line of the board or that a handler already holds.
    /// Returns no value.
    IrqControlGet = 45,
    /// WS-ZA ZA6.32: bind a notification to an interrupt line — seL4's
    /// `seL4_IRQHandler_SetNotification`.  Invoked on the interrupt-handler
    /// capability (`Write` right): x2 the address of a notification capability
    /// carrying the send right, copied into the line's node slot in place of
    /// the one there.  Returns no value.
    IrqHandlerSetNotification = 46,
    /// WS-ZA ZA6.32: unbind an interrupt line's notification — seL4's
    /// `seL4_IRQHandler_Clear`.  Invoked on the interrupt-handler capability
    /// (`Write` right), with no message registers.  Returns no value.
    IrqHandlerClear = 47,
    /// WS-SX SX8.3: unbind one object from a scheduling context — seL4's
    /// `seL4_SchedContext_UnbindObject`.  Invoked on the scheduling-context
    /// capability (`Write` right) with the thread or notification capability
    /// as extra capability 0 and no message registers.  Returns no value.
    SchedContextUnbindObject = 48,
    /// WS-SX SX53.2 part 3: assign an unassigned VSpace root a free ASID of a
    /// pool — seL4's `seL4_ARM_ASIDPool_Assign`.  Invoked on the ASID-pool
    /// capability (`Write` right) with the root's capability as extra
    /// capability 0 and no message registers.  Returns no value.
    AsidPoolAssign = 49,
    /// WS-SX SX53.2 part 6: make an ASID pool from an 8 KiB untyped — seL4's
    /// `seL4_ARM_ASIDControl_MakePool`.  Invoked on the ASID-control
    /// capability (`Write` right) with the untyped's capability as extra
    /// capability 0, a CNode root as extra capability 1, and the destination
    /// slot's index and depth in message registers 0 and 1.  Returns no value.
    AsidControlMakePool = 50,
    /// WS-SX SX77.1: clean a range of an address space to the Point of
    /// Coherency — seL4's `seL4_ARM_VSpace_Clean_Data`.  Invoked on the VSpace
    /// root capability (no right asked), with the range's start and end
    /// (exclusive) in message registers 0 and 1; the range lies inside one
    /// mapped page.  Returns no value.
    VSpaceCleanData = 51,
    /// WS-SX SX77.1: invalidate a range of an address space — seL4's
    /// `seL4_ARM_VSpace_Invalidate_Data`.  Arguments as `VSpaceCleanData`;
    /// refused on a mapping without the write right.  seLe4n cleans before it
    /// invalidates, so a dirty line's stores are never discarded.
    VSpaceInvalidateData = 52,
    /// WS-SX SX77.1: clean and invalidate a range of an address space — seL4's
    /// `seL4_ARM_VSpace_CleanInvalidate_Data`.  Arguments as `VSpaceCleanData`.
    VSpaceCleanInvalidateData = 53,
    /// WS-SX SX77.1: clean a range of a mapped frame — seL4's
    /// `seL4_ARM_Page_Clean_Data`.  Invoked on the frame capability (no right
    /// asked), with the range's start and end as offsets into the frame in
    /// message registers 0 and 1.  Returns no value.
    PageCleanData = 54,
    /// WS-SX SX77.1: invalidate a range of a mapped frame — seL4's
    /// `seL4_ARM_Page_Invalidate_Data`, refused on a mapping without the write
    /// right, and performed as a clean and invalidate.
    PageInvalidateData = 55,
    /// WS-SX SX77.1: clean and invalidate a range of a mapped frame — seL4's
    /// `seL4_ARM_Page_CleanInvalidate_Data`.
    PageCleanInvalidateData = 56,
    /// WS-SX SX77.1: publish freshly written code in a range of a mapped frame
    /// — seL4's `seL4_ARM_Page_Unify_Instruction`.
    PageUnifyInstruction = 57,
    /// WS-SX SX77.1: the frame's physical address — seL4's
    /// `seL4_ARM_Page_GetAddress`.  Invoked on the frame capability with no
    /// message registers; the address returns in the first message register
    /// (x2) with a one-register `MessageInfo` in x1.
    PageGetAddress = 58,
    /// WS-SX SX68.1: set a thread's timeout-fault endpoint — seL4-MCS's
    /// `seL4_TCB_SetTimeoutEndpoint`.  Invoked on the thread capability
    /// (`Write` right) with the endpoint capability as extra capability 0 (an
    /// empty slot removes the handler) and no message registers.  Returns no
    /// value.
    TcbSetTimeoutEndpoint = 59,
    /// WS-SX SX74.1: read a thread's registers in seL4's order (its frame
    /// registers, then its integer registers) — seL4's
    /// `seL4_TCB_ReadRegisters`.  `x2` holds the flags (bit 0: suspend the
    /// thread first) and `x3` the count, 1 to 36.
    TcbReadRegisters = 60,
    /// WS-SX SX74.1: set a thread's registers — seL4's
    /// `seL4_TCB_WriteRegisters`.  `x2` holds the flags (bit 0: resume the
    /// thread after), `x3` the count, and the values follow in seL4's order.
    TcbWriteRegisters = 61,
    /// WS-SX SX74.1: copy one thread's registers to another — seL4's
    /// `seL4_TCB_CopyRegisters`.  The source is extra capability 0; `x2` holds
    /// the flags (bit 0 suspend the source, 1 resume the target, 2 the frame
    /// registers, 3 the integer registers).
    TcbCopyRegisters = 62,
    /// WS-SX SX77.2 (a seLe4n extension): describe the invoked untyped.  The
    /// reply carries its start in `x2`, its size in bytes in `x3`, `1` in `x4`
    /// for device memory, and the invoked capability's free index in `x5`.
    UntypedDescribe = 63,
    /// WS-SX SX77.2 (a seLe4n extension): whether a slot of the invoked CNode
    /// holds a capability.  `x2` names the slot; the reply's `x2` is `1` or
    /// `0`, and a slot past the CNode's end reads as empty.
    CNodeSlotOccupied = 64,
}

impl OperationId {
    /// Total number of modeled syscalls (variants).
    pub const COUNT: usize = 59;

    /// One past the largest syscall number: every number below it is a
    /// variant's or a retired one.
    pub const ENCODING_BOUND: u64 = 65;

    /// Retired syscall numbers, reserved and never reassigned.  `8` was the
    /// in-place `lifecycleRetype`; since WS-ZA ZA5.4 part 14 every object is
    /// carved from an untyped by `UntypedRetype` (36), as in seL4.  `34` was
    /// `tcbSetFaultHandler`; since WS-SX SX6.5 the fault endpoint is
    /// `TcbSetSpace`'s (38) extra capability 0, as in seL4-MCS.  `37` was
    /// the untyped reset; seL4 resets inside `Untyped_Retype`, as the carve
    /// does (WS-SX SX7.1).  `11`, `12` and `13` were the service registry's
    /// register, revoke and query; the kernel keeps no service registry,
    /// and naming is user space's, as in seL4.
    pub const RETIRED: [u64; 6] = [8, 11, 12, 13, 34, 37];

    /// Convert from a raw `u64` value. Returns `None` for out-of-range.
    /// Lean: `OperationId.ofNat?`
    pub const fn from_u64(v: u64) -> Option<Self> {
        match v {
            0 => Some(Self::Send),
            1 => Some(Self::Receive),
            2 => Some(Self::Call),
            3 => Some(Self::Reply),
            4 => Some(Self::CSpaceMint),
            5 => Some(Self::CSpaceCopy),
            6 => Some(Self::CSpaceMove),
            7 => Some(Self::CSpaceDelete),
            9 => Some(Self::VSpaceMap),
            10 => Some(Self::VSpaceUnmap),
            14 => Some(Self::NotificationSignal),
            15 => Some(Self::NotificationWait),
            16 => Some(Self::ReplyRecv),
            17 => Some(Self::SchedContextConfigure),
            18 => Some(Self::SchedContextBind),
            19 => Some(Self::SchedContextUnbind),
            20 => Some(Self::TcbSuspend),
            21 => Some(Self::TcbResume),
            22 => Some(Self::TcbSetPriority),
            23 => Some(Self::TcbSetMCPriority),
            24 => Some(Self::TcbSetIPCBuffer),
            25 => Some(Self::TcbSetAffinity),
            26 => Some(Self::TcbBindNotification),
            27 => Some(Self::TcbUnbindNotification),
            28 => Some(Self::MintReplyCap),
            29 => Some(Self::VSpaceUnifyInstruction),
            30 => Some(Self::Declassify),
            31 => Some(Self::AuditRead),
            32 => Some(Self::AuditDrain),
            33 => Some(Self::DeclassifySignal),
            35 => Some(Self::CspaceRevoke),
            36 => Some(Self::UntypedRetype),
            38 => Some(Self::TcbSetSpace),
            39 => Some(Self::PageTableMap),
            40 => Some(Self::PageTableUnmap),
            41 => Some(Self::Yield),
            42 => Some(Self::SchedContextConsumed),
            43 => Some(Self::SchedContextYieldTo),
            44 => Some(Self::IrqHandlerAck),
            45 => Some(Self::IrqControlGet),
            46 => Some(Self::IrqHandlerSetNotification),
            47 => Some(Self::IrqHandlerClear),
            48 => Some(Self::SchedContextUnbindObject),
            49 => Some(Self::AsidPoolAssign),
            50 => Some(Self::AsidControlMakePool),
            51 => Some(Self::VSpaceCleanData),
            52 => Some(Self::VSpaceInvalidateData),
            53 => Some(Self::VSpaceCleanInvalidateData),
            54 => Some(Self::PageCleanData),
            55 => Some(Self::PageInvalidateData),
            56 => Some(Self::PageCleanInvalidateData),
            57 => Some(Self::PageUnifyInstruction),
            58 => Some(Self::PageGetAddress),
            59 => Some(Self::TcbSetTimeoutEndpoint),
            60 => Some(Self::TcbReadRegisters),
            61 => Some(Self::TcbWriteRegisters),
            62 => Some(Self::TcbCopyRegisters),
            63 => Some(Self::UntypedDescribe),
            64 => Some(Self::CNodeSlotOccupied),
            _ => None,
        }
    }

    /// Convert to raw `u64`. Lean: `OperationId.toNat`.
    #[inline]
    pub const fn to_u64(self) -> u64 {
        self as u64
    }

    /// **The invocation label that selects this operation** on a capability
    /// of the type it takes (seL4's `invocation_label`, aarch64 with MCS and
    /// SMP; the model-only operations after seL4's last, 56).  `None` for the
    /// operations the capability's type selects (the IPC operations) and the
    /// yield.  Lean: `OperationId.label?`.
    pub const fn label(self) -> Option<u64> {
        match self {
            Self::UntypedRetype => Some(1),
            Self::TcbReadRegisters => Some(2),
            Self::TcbWriteRegisters => Some(3),
            Self::TcbCopyRegisters => Some(4),
            Self::TcbSetPriority => Some(6),
            Self::TcbSetMCPriority => Some(7),
            Self::TcbSetTimeoutEndpoint => Some(9),
            Self::TcbSetIPCBuffer => Some(10),
            Self::TcbSetSpace => Some(11),
            Self::TcbSuspend => Some(12),
            Self::TcbResume => Some(13),
            Self::TcbBindNotification => Some(14),
            Self::TcbUnbindNotification => Some(15),
            Self::CspaceRevoke => Some(18),
            Self::CSpaceDelete => Some(19),
            Self::CSpaceCopy => Some(21),
            Self::CSpaceMint => Some(22),
            Self::CSpaceMove => Some(23),
            Self::IrqControlGet => Some(26),
            Self::IrqHandlerAck => Some(27),
            Self::IrqHandlerSetNotification => Some(28),
            Self::IrqHandlerClear => Some(29),
            Self::SchedContextConfigure => Some(33),
            Self::SchedContextBind => Some(34),
            Self::SchedContextUnbind => Some(35),
            Self::SchedContextUnbindObject => Some(36),
            Self::SchedContextConsumed => Some(37),
            Self::SchedContextYieldTo => Some(38),
            Self::VSpaceCleanData => Some(39),
            Self::VSpaceInvalidateData => Some(40),
            Self::VSpaceCleanInvalidateData => Some(41),
            Self::VSpaceUnifyInstruction => Some(42),
            Self::PageTableMap => Some(44),
            Self::PageTableUnmap => Some(45),
            Self::VSpaceMap => Some(46),
            Self::VSpaceUnmap => Some(47),
            Self::PageCleanData => Some(48),
            Self::PageInvalidateData => Some(49),
            Self::PageCleanInvalidateData => Some(50),
            Self::PageUnifyInstruction => Some(51),
            Self::PageGetAddress => Some(52),
            Self::AsidControlMakePool => Some(53),
            Self::AsidPoolAssign => Some(54),
            Self::MintReplyCap => Some(60),
            Self::Declassify => Some(61),
            Self::AuditRead => Some(62),
            Self::AuditDrain => Some(63),
            Self::DeclassifySignal => Some(64),
            Self::TcbSetAffinity => Some(66),
            // WS-SX SX77.2: after 67-90, which the hypervisor's operations hold.
            Self::UntypedDescribe => Some(91),
            Self::CNodeSlotOccupied => Some(92),
            Self::Send
            | Self::Receive
            | Self::Call
            | Self::Reply
            | Self::NotificationSignal
            | Self::NotificationWait
            | Self::ReplyRecv
            | Self::Yield => None,
        }
    }

    /// **The syscall a wrapper issues for this operation**: an invocation is
    /// a `Call` (its result and its error come back, as libsel4's invocation
    /// stubs issue it); a send, a signal and a reply through a reply
    /// capability are a `Send`; a wait is a `Wait`, a receive a `Recv`.
    pub const fn syscall(self) -> Syscall {
        match self {
            Self::Send | Self::Reply | Self::NotificationSignal => Syscall::Send,
            Self::Receive => Syscall::Recv,
            Self::NotificationWait => Syscall::Wait,
            Self::ReplyRecv => Syscall::ReplyRecv,
            Self::Yield => Syscall::Yield,
            _ => Syscall::Call,
        }
    }

    /// **The right the invoked capability must carry**, or `None` where seL4
    /// asks none (the capability's type is the authority, or the operation
    /// invokes no capability).  Lean: `operationRequiredRight`, entry for entry.
    pub const fn required_right(self) -> Option<AccessRight> {
        match self {
            Self::Send | Self::Call | Self::Reply => Some(AccessRight::Write),
            Self::Receive => Some(AccessRight::Read),
            Self::CSpaceMint | Self::CSpaceCopy | Self::CSpaceMove => Some(AccessRight::Grant),
            Self::CSpaceDelete => Some(AccessRight::Write),
            // WS-RR RR8.16: revocation writes the CNodes holding the derived
            // capabilities, so it is a write on the invoked CNode exactly as the
            // delete is.
            Self::CspaceRevoke => Some(AccessRight::Write),
            // seL4 asks no right of an untyped capability: holding it is the
            // authority to carve.  `Page_Map` and `Page_Unmap` read the
            // frame capability's rights as the mapping's, not as a gate.
            Self::UntypedRetype | Self::VSpaceMap | Self::VSpaceUnmap => None,
            // WS-SX SX77.1: seL4's cache maintenance and `GetAddress` ask no
            // capability right; `Invalidate_Data` asks the *mapping's* write
            // right, which the kernel reads from the page table.
            Self::VSpaceUnifyInstruction
            | Self::VSpaceCleanData
            | Self::VSpaceInvalidateData
            | Self::VSpaceCleanInvalidateData
            | Self::PageCleanData
            | Self::PageInvalidateData
            | Self::PageCleanInvalidateData
            | Self::PageUnifyInstruction
            | Self::PageGetAddress => None,
            Self::Declassify | Self::DeclassifySignal => Some(AccessRight::Write),
            Self::AuditRead => Some(AccessRight::Read),
            Self::AuditDrain => Some(AccessRight::Write),
            Self::NotificationSignal => Some(AccessRight::Write),
            Self::NotificationWait | Self::ReplyRecv => Some(AccessRight::Read),
            Self::SchedContextConfigure
            | Self::SchedContextUnbind
            | Self::SchedContextUnbindObject => Some(AccessRight::Write),
            // seL4's `SchedContext_Bind` asks no right.
            Self::SchedContextBind => None,
            Self::TcbSuspend
            | Self::TcbResume
            | Self::TcbSetPriority
            | Self::TcbSetMCPriority
            | Self::TcbSetIPCBuffer
            | Self::TcbSetAffinity
            | Self::TcbSetSpace
            | Self::TcbSetTimeoutEndpoint
            | Self::TcbBindNotification
            | Self::TcbUnbindNotification => Some(AccessRight::Write),
            // WS-SX SX74.1: reading a thread's registers takes the read right
            // on its TCB capability, setting them (or copying into it) the
            // write right, as every thread-configuration arm takes it.
            Self::TcbReadRegisters => Some(AccessRight::Read),
            Self::TcbWriteRegisters | Self::TcbCopyRegisters => Some(AccessRight::Write),
            Self::PageTableMap | Self::PageTableUnmap => Some(AccessRight::Write),
            Self::MintReplyCap => Some(AccessRight::Grant),
            // The yield invokes no capability.
            Self::Yield => None,
            Self::SchedContextConsumed | Self::SchedContextYieldTo => Some(AccessRight::Write),
            Self::IrqHandlerAck
            | Self::IrqControlGet
            | Self::IrqHandlerSetNotification
            | Self::IrqHandlerClear => Some(AccessRight::Write),
            Self::AsidPoolAssign | Self::AsidControlMakePool => Some(AccessRight::Write),
            // WS-SX SX77.2: an untyped capability carries no right (as for the
            // retype); the slot query reads the CNode, so it asks the read
            // right (a seLe4n hardening).
            Self::UntypedDescribe => None,
            Self::CNodeSlotOccupied => Some(AccessRight::Read),
        }
    }
}

/// **seL4's system calls** (`syscall.xml`, `api-mcs`): the number the trap
/// carries, negated, in `x7`.  An operation is not a syscall: an invocation is
/// a `Call` (or `Send`) on a capability with the operation's label in the
/// message-info word, and the kernel selects the operation from the syscall,
/// the invoked capability's type and the label (WS-SX SX7).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Syscall {
    /// `seL4_SysCall`, -1.
    Call,
    /// `seL4_SysReplyRecv`, -2.
    ReplyRecv,
    /// `seL4_SysNBSendRecv`, -3.
    NBSendRecv,
    /// `seL4_SysNBSendWait`, -4.
    NBSendWait,
    /// `seL4_SysSend`, -5.
    Send,
    /// `seL4_SysNBSend`, -6.
    NBSend,
    /// `seL4_SysRecv`, -7.
    Recv,
    /// `seL4_SysNBRecv`, -8.
    NBRecv,
    /// `seL4_SysWait`, -9.
    Wait,
    /// `seL4_SysNBWait`, -10.
    NBWait,
    /// `seL4_SysYield`, -11.
    Yield,
}

impl Syscall {
    /// Every syscall, in seL4's numbering order.
    pub const ALL: [Syscall; 11] = [
        Self::Call,
        Self::ReplyRecv,
        Self::NBSendRecv,
        Self::NBSendWait,
        Self::Send,
        Self::NBSend,
        Self::Recv,
        Self::NBRecv,
        Self::Wait,
        Self::NBWait,
        Self::Yield,
    ];

    /// The syscall's number, the negation of the word in `x7` (1 to 11).
    /// Lean: `Syscall.number`.
    pub const fn number(self) -> u32 {
        match self {
            Self::Call => 1,
            Self::ReplyRecv => 2,
            Self::NBSendRecv => 3,
            Self::NBSendWait => 4,
            Self::Send => 5,
            Self::NBSend => 6,
            Self::Recv => 7,
            Self::NBRecv => 8,
            Self::Wait => 9,
            Self::NBWait => 10,
            Self::Yield => 11,
        }
    }

    /// The word the trap carries in `x7`: the number negated, two's
    /// complement.  Lean: `Syscall.word`.
    pub const fn word(self) -> u64 {
        0u64.wrapping_sub(self.number() as u64)
    }

    /// **The syscalls that return nothing**: `Send`, `NBSend` and `Yield`
    /// (libsel4's `seL4_Send`, `seL4_NBSend` and `seL4_Yield` return `void`).
    /// The kernel writes no register for them, whether they succeed or are
    /// refused, so the registers their caller gets back are its own.  Every
    /// other syscall but `Call` returns a received message, and only `Call`
    /// returns a kernel error (seL4's `handleInvocation` replies only
    /// `if (isCall)`).  Lean: `Syscall.returnsNothing`.
    pub const fn returns_nothing(self) -> bool {
        matches!(self, Self::Send | Self::NBSend | Self::Yield)
    }

    /// The syscall a number names.  Lean: `Syscall.ofNumber?`.
    pub const fn from_number(n: u32) -> Option<Self> {
        match n {
            1 => Some(Self::Call),
            2 => Some(Self::ReplyRecv),
            3 => Some(Self::NBSendRecv),
            4 => Some(Self::NBSendWait),
            5 => Some(Self::Send),
            6 => Some(Self::NBSend),
            7 => Some(Self::Recv),
            8 => Some(Self::NBRecv),
            9 => Some(Self::Wait),
            10 => Some(Self::NBWait),
            11 => Some(Self::Yield),
            _ => None,
        }
    }

    /// The syscall an `x7` word names: its negation, when that fits 32 bits.
    /// Lean: `Syscall.ofWord?`.
    pub const fn from_word(w: u64) -> Option<Self> {
        let n = w.wrapping_neg();
        if n < (1u64 << 32) {
            Self::from_number(n as u32)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_u64_roundtrip() {
        let mut variants = 0;
        for i in 0..OperationId::ENCODING_BOUND {
            if OperationId::RETIRED.contains(&i) {
                assert!(OperationId::from_u64(i).is_none());
                continue;
            }
            let sid = OperationId::from_u64(i).unwrap();
            assert_eq!(sid.to_u64(), i);
            variants += 1;
        }
        assert_eq!(variants, OperationId::COUNT);
    }

    #[test]
    fn from_u64_out_of_range() {
        assert!(OperationId::from_u64(OperationId::ENCODING_BOUND).is_none());
        assert!(OperationId::from_u64(255).is_none());
    }

    #[test]
    fn retired_lifecycle_retype_number_is_reserved() {
        assert_eq!(OperationId::RETIRED, [8, 11, 12, 13, 34, 37]);
        assert!(OperationId::from_u64(8).is_none());
    }

    #[test]
    fn injective() {
        // All variants produce distinct values
        let mut seen = [false; OperationId::ENCODING_BOUND as usize];
        for i in 0..OperationId::ENCODING_BOUND {
            let Some(sid) = OperationId::from_u64(i) else {
                continue;
            };
            let idx = sid.to_u64() as usize;
            assert!(!seen[idx]);
            seen[idx] = true;
        }
    }

    #[test]
    fn required_right_ipc() {
        assert_eq!(OperationId::Send.required_right(), Some(AccessRight::Write));
        assert_eq!(
            OperationId::Receive.required_right(),
            Some(AccessRight::Read)
        );
        assert_eq!(OperationId::Call.required_right(), Some(AccessRight::Write));
        assert_eq!(
            OperationId::Reply.required_right(),
            Some(AccessRight::Write)
        );
    }

    #[test]
    fn required_right_cspace() {
        assert_eq!(
            OperationId::CSpaceMint.required_right(),
            Some(AccessRight::Grant)
        );
        assert_eq!(
            OperationId::CSpaceCopy.required_right(),
            Some(AccessRight::Grant)
        );
        assert_eq!(
            OperationId::CSpaceMove.required_right(),
            Some(AccessRight::Grant)
        );
        assert_eq!(
            OperationId::CSpaceDelete.required_right(),
            Some(AccessRight::Write)
        );
    }

    #[test]
    fn required_right_vspace() {
        // seL4 reads a frame capability's rights as the mapping's, not as a
        // gate; its cache maintenance asks none either (WS-SX SX77.1).
        for sid in [
            OperationId::VSpaceMap,
            OperationId::VSpaceUnmap,
            OperationId::VSpaceUnifyInstruction,
            OperationId::VSpaceCleanData,
            OperationId::VSpaceInvalidateData,
            OperationId::VSpaceCleanInvalidateData,
            OperationId::PageCleanData,
            OperationId::PageInvalidateData,
            OperationId::PageCleanInvalidateData,
            OperationId::PageUnifyInstruction,
            OperationId::PageGetAddress,
        ] {
            assert_eq!(sid.required_right(), None);
        }
    }

    #[test]
    fn cache_maintenance_discriminants_and_labels() {
        // WS-SX SX77.1: appended at 51-58, each at seL4's invocation label.
        for (sid, n, label) in [
            (OperationId::VSpaceCleanData, 51, 39),
            (OperationId::VSpaceInvalidateData, 52, 40),
            (OperationId::VSpaceCleanInvalidateData, 53, 41),
            (OperationId::PageCleanData, 54, 48),
            (OperationId::PageInvalidateData, 55, 49),
            (OperationId::PageCleanInvalidateData, 56, 50),
            (OperationId::PageUnifyInstruction, 57, 51),
            (OperationId::PageGetAddress, 58, 52),
        ] {
            assert_eq!(sid.to_u64(), n);
            assert_eq!(OperationId::from_u64(n), Some(sid));
            assert_eq!(sid.label(), Some(label));
        }
        assert_eq!(OperationId::VSpaceUnifyInstruction.label(), Some(42));
    }

    #[test]
    fn register_operations_discriminants_labels_and_rights() {
        // WS-SX SX74.1: appended at 60-62, at seL4's labels 2-4.
        for (sid, n, label, right) in [
            (OperationId::TcbReadRegisters, 60, 2, AccessRight::Read),
            (OperationId::TcbWriteRegisters, 61, 3, AccessRight::Write),
            (OperationId::TcbCopyRegisters, 62, 4, AccessRight::Write),
        ] {
            assert_eq!(sid.to_u64(), n);
            assert_eq!(OperationId::from_u64(n), Some(sid));
            assert_eq!(sid.label(), Some(label));
            assert_eq!(sid.required_right(), Some(right));
        }
    }

    #[test]
    fn object_reads_discriminants_labels_and_rights() {
        // WS-SX SX77.2: appended at 63-64, at the seLe4n labels after the
        // hypervisor's 67-90.
        assert_eq!(OperationId::UntypedDescribe.to_u64(), 63);
        assert_eq!(
            OperationId::from_u64(63),
            Some(OperationId::UntypedDescribe)
        );
        assert_eq!(OperationId::UntypedDescribe.label(), Some(91));
        assert_eq!(OperationId::UntypedDescribe.required_right(), None);
        assert_eq!(OperationId::CNodeSlotOccupied.to_u64(), 64);
        assert_eq!(
            OperationId::from_u64(64),
            Some(OperationId::CNodeSlotOccupied)
        );
        assert_eq!(OperationId::CNodeSlotOccupied.label(), Some(92));
        assert_eq!(
            OperationId::CNodeSlotOccupied.required_right(),
            Some(AccessRight::Read)
        );
        assert_eq!(OperationId::from_u64(65), None);
    }

    #[test]
    fn required_right_notification() {
        assert_eq!(
            OperationId::NotificationSignal.required_right(),
            Some(AccessRight::Write)
        );
        assert_eq!(
            OperationId::NotificationWait.required_right(),
            Some(AccessRight::Read)
        );
    }

    #[test]
    fn required_right_reply_recv() {
        assert_eq!(
            OperationId::ReplyRecv.required_right(),
            Some(AccessRight::Read)
        );
    }

    #[test]
    fn required_right_sched_context() {
        assert_eq!(
            OperationId::SchedContextConfigure.required_right(),
            Some(AccessRight::Write)
        );
        // seL4's `SchedContext_Bind` asks no right of the capability.
        assert_eq!(OperationId::SchedContextBind.required_right(), None);
        assert_eq!(
            OperationId::SchedContextUnbind.required_right(),
            Some(AccessRight::Write)
        );
    }

    #[test]
    fn sched_context_discriminants() {
        assert_eq!(OperationId::SchedContextConfigure.to_u64(), 17);
        assert_eq!(OperationId::SchedContextBind.to_u64(), 18);
        assert_eq!(OperationId::SchedContextUnbind.to_u64(), 19);
    }

    #[test]
    fn tcb_lifecycle_discriminants() {
        assert_eq!(OperationId::TcbSuspend.to_u64(), 20);
        assert_eq!(OperationId::TcbResume.to_u64(), 21);
    }

    #[test]
    fn tcb_priority_discriminants() {
        assert_eq!(OperationId::TcbSetPriority.to_u64(), 22);
        assert_eq!(OperationId::TcbSetMCPriority.to_u64(), 23);
    }

    #[test]
    fn tcb_ipc_buffer_discriminant() {
        assert_eq!(OperationId::TcbSetIPCBuffer.to_u64(), 24);
    }

    #[test]
    fn tcb_affinity_discriminant() {
        // WS-SM SM5.H.4: CPU-affinity configuration
        assert_eq!(OperationId::TcbSetAffinity.to_u64(), 25);
    }

    #[test]
    fn retired_tcb_set_fault_handler_number_is_reserved() {
        // WS-SX SX6.5: the fault endpoint is TcbSetSpace's extra capability 0.
        assert!(OperationId::RETIRED.contains(&34));
        assert!(OperationId::from_u64(34).is_none());
    }

    #[test]
    fn cspace_revoke_discriminant() {
        // WS-RR RR8.16 (`v0.35.190`): `seL4_CNode_Revoke`, appended so every
        // earlier discriminant is unchanged.
        assert_eq!(OperationId::CspaceRevoke.to_u64(), 35);
        assert_eq!(OperationId::from_u64(35), Some(OperationId::CspaceRevoke));
        assert_eq!(
            OperationId::CspaceRevoke.required_right(),
            Some(AccessRight::Write)
        );
    }

    #[test]
    fn untyped_retype_discriminant() {
        // WS-BP BP7.1 (`v0.36.5`): `seL4_Untyped_Retype`, appended so every
        // earlier discriminant is unchanged.
        assert_eq!(OperationId::UntypedRetype.to_u64(), 36);
        assert_eq!(OperationId::from_u64(36), Some(OperationId::UntypedRetype));
        // seL4 asks no right of an untyped capability.
        assert_eq!(OperationId::UntypedRetype.required_right(), None);
    }

    #[test]
    fn retired_reset_discriminant() {
        // WS-SX SX7.1: 37, the untyped reset, is retired (seL4 resets inside
        // Untyped_Retype); every other discriminant is unchanged.
        assert_eq!(OperationId::from_u64(37), None);
        assert_eq!(OperationId::from_u64(38), Some(OperationId::TcbSetSpace));
        assert_eq!(OperationId::from_u64(39), Some(OperationId::PageTableMap));
        assert_eq!(OperationId::from_u64(40), Some(OperationId::PageTableUnmap));
        // WS-ZA ZA4.3: the yield, appended the same way.
        assert_eq!(OperationId::from_u64(41), Some(OperationId::Yield));
        // WS-ZA ZA6.9: the Consumed invocation, appended the same way.
        assert_eq!(
            OperationId::from_u64(42),
            Some(OperationId::SchedContextConsumed)
        );
        // WS-ZA ZA6.29: the yieldTo invocation, appended the same way.
        assert_eq!(
            OperationId::from_u64(43),
            Some(OperationId::SchedContextYieldTo)
        );
        // WS-ZA ZA6.32: the interrupt acknowledge, appended the same way.
        assert_eq!(OperationId::from_u64(44), Some(OperationId::IrqHandlerAck));
        assert_eq!(
            OperationId::IrqHandlerAck.required_right(),
            Some(AccessRight::Write)
        );
        // WS-ZA ZA6.32: the handler issue, bind and unbind, appended the same way.
        assert_eq!(OperationId::from_u64(45), Some(OperationId::IrqControlGet));
        assert_eq!(
            OperationId::from_u64(46),
            Some(OperationId::IrqHandlerSetNotification)
        );
        assert_eq!(
            OperationId::from_u64(47),
            Some(OperationId::IrqHandlerClear)
        );
        for sid in [
            OperationId::IrqControlGet,
            OperationId::IrqHandlerSetNotification,
            OperationId::IrqHandlerClear,
        ] {
            assert_eq!(sid.required_right(), Some(AccessRight::Write));
        }
        // WS-SX SX8.3: the unbind-object invocation, appended the same way.
        assert_eq!(
            OperationId::from_u64(48),
            Some(OperationId::SchedContextUnbindObject)
        );
        assert_eq!(
            OperationId::SchedContextUnbindObject.required_right(),
            Some(AccessRight::Write)
        );
        assert_eq!(OperationId::SchedContextUnbindObject.label(), Some(36));
        // WS-SX SX53.2 part 3: the pool assign, appended the same way.
        assert_eq!(OperationId::from_u64(49), Some(OperationId::AsidPoolAssign));
        assert_eq!(
            OperationId::AsidPoolAssign.required_right(),
            Some(AccessRight::Write)
        );
        assert_eq!(OperationId::AsidPoolAssign.label(), Some(54));
        // WS-SX SX53.2 part 6: the MakePool, appended the same way.
        assert_eq!(
            OperationId::from_u64(50),
            Some(OperationId::AsidControlMakePool)
        );
        assert_eq!(
            OperationId::AsidControlMakePool.required_right(),
            Some(AccessRight::Write)
        );
        assert_eq!(OperationId::AsidControlMakePool.label(), Some(53));
        // WS-SX SX68.1: the timeout-endpoint invocation, appended the same way.
        assert_eq!(
            OperationId::from_u64(59),
            Some(OperationId::TcbSetTimeoutEndpoint)
        );
        assert_eq!(
            OperationId::TcbSetTimeoutEndpoint.required_right(),
            Some(AccessRight::Write)
        );
        assert_eq!(OperationId::TcbSetTimeoutEndpoint.label(), Some(9));
        assert_eq!(OperationId::from_u64(65), None);
        assert_eq!(OperationId::COUNT, 59);
        assert_eq!(OperationId::ENCODING_BOUND, 65);
    }

    #[test]
    fn required_right_tcb_lifecycle() {
        // D1: Suspend/Resume require Write (API.lean:387-388)
        assert_eq!(
            OperationId::TcbSuspend.required_right(),
            Some(AccessRight::Write)
        );
        assert_eq!(
            OperationId::TcbResume.required_right(),
            Some(AccessRight::Write)
        );
    }

    #[test]
    fn required_right_tcb_priority() {
        // D2: Priority management requires Write (API.lean:389-390)
        assert_eq!(
            OperationId::TcbSetPriority.required_right(),
            Some(AccessRight::Write)
        );
        assert_eq!(
            OperationId::TcbSetMCPriority.required_right(),
            Some(AccessRight::Write)
        );
    }

    #[test]
    fn required_right_tcb_ipc_buffer() {
        // D3: IPC buffer configuration requires Write (API.lean:391)
        assert_eq!(
            OperationId::TcbSetIPCBuffer.required_right(),
            Some(AccessRight::Write)
        );
    }

    #[test]
    fn required_right_tcb_affinity() {
        // WS-SM SM5.H.4: CPU-affinity configuration requires Write
        assert_eq!(
            OperationId::TcbSetAffinity.required_right(),
            Some(AccessRight::Write)
        );
    }

    /// The three that return nothing are seL4's numbers 5, 6 and 11, the
    /// numbers Lean's `Syscall.numberReturnsNothing` tests.
    #[test]
    fn returns_nothing_is_send_nbsend_yield() {
        for s in Syscall::ALL {
            assert_eq!(
                s.returns_nothing(),
                matches!(s.number(), 5 | 6 | 11),
                "{s:?}"
            );
        }
    }
}
