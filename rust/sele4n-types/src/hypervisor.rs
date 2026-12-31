// SPDX-License-Identifier: MIT
//! The hypervisor interface (WS-VZ VZ2.1 and VZ2.4) — 1:1 with
//! `SeLe4n/Kernel/Hypervisor/Interface/Spec.lean`.
//!
//! Types only: the kernel dispatches none of these operations yet.  Every
//! label is past the last one [`crate::OperationId::label`] answers (66), every
//! object tag past the retype tags, every target tag past the kernel's
//! capability target words, and `sele4n-abi`'s test
//! `hypervisor_interface` holds this module and the Lean one to
//! `tests/fixtures/hypervisor_interface.expected`, which the Lean suite
//! `tests/HypervisorInterfaceSuite.lean` writes from the specification.

use crate::rights::AccessRight;

/// The object kinds the hypervisor adds.  Lean: `HypervisorObjectType`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u64)]
pub enum HypervisorObjectType {
    /// A guest's address space: a stage-2 root table and its VMID.
    GuestSpace = 11,
    /// A virtual CPU.
    Vcpu = 12,
    /// What a translation unit lets its bound groups reach.
    DeviceSpace = 13,
}

impl HypervisorObjectType {
    /// Every kind, in tag order.
    pub const ALL: [Self; 3] = [Self::GuestSpace, Self::Vcpu, Self::DeviceSpace];

    /// The retype type tag.  Lean: `HypervisorObjectType.tag`.
    pub const fn tag(self) -> u64 {
        self as u64
    }

    /// The kind a retype tag names.  Lean: `HypervisorObjectType.ofTag?`.
    pub const fn from_tag(tag: u64) -> Option<Self> {
        match tag {
            11 => Some(Self::GuestSpace),
            12 => Some(Self::Vcpu),
            13 => Some(Self::DeviceSpace),
            _ => None,
        }
    }
}

/// A guest space's creation flags, read from the retype's object-size word.
/// Lean: `GuestSpaceFlags`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct GuestSpaceFlags {
    /// The VM's debug exceptions are routed to the monitor (`MDCR_EL2.TDE`).
    pub debugged: bool,
}

impl GuestSpaceFlags {
    /// The flags as a word: bit 0 is `debugged`.
    pub const fn word(self) -> u64 {
        if self.debugged {
            1
        } else {
            0
        }
    }

    /// The flags a word names; `None` for any bit past bit 0.
    pub const fn from_word(w: u64) -> Option<Self> {
        match w {
            0 => Some(Self { debugged: false }),
            1 => Some(Self { debugged: true }),
            _ => None,
        }
    }
}

/// P6: doorbells a guest space holds.  Lean: `maxDoorbells`.
pub const MAX_DOORBELLS: u64 = 32;
/// P6: interrupt routes a guest space holds.  Lean: `maxInterruptRoutes`.
pub const MAX_INTERRUPT_ROUTES: u64 = 64;
/// P6: virtual interrupts a VCPU's overflow set holds.  Lean:
/// `maxOverflowInterrupts`.
pub const MAX_OVERFLOW_INTERRUPTS: u64 = 32;

/// Whether a virtual interrupt identifier is valid (below 1020).
pub const fn virtual_int_id_valid(intid: u64) -> bool {
    intid < 1020
}

/// Whether a virtual interrupt is private (a PPI, 16 to 31).
pub const fn virtual_int_id_private(intid: u64) -> bool {
    intid >= 16 && intid < 32
}

/// Whether a virtual interrupt is shared (an SPI, 32 to 1019).
pub const fn virtual_int_id_shared(intid: u64) -> bool {
    intid >= 32 && intid < 1020
}

/// The capability targets the hypervisor adds, each one tag word and one
/// word.  Lean: `HypervisorCapTarget`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum HypervisorCapTarget {
    /// One shared virtual interrupt of the VM whose guest space has the
    /// 32-bit object code `space`.
    InterruptLine { space: u32, intid: u16 },
    /// A translation unit's control.
    DeviceControl { unit: u16 },
    /// A group of requesters of a translation unit.
    DeviceGroup { unit: u16, group: u32 },
    /// The authority to map the guest-memory frame with the 32-bit object
    /// code `frame` into one more guest space; it owns that one mapping.
    SharedRegion { frame: u32 },
}

impl HypervisorCapTarget {
    /// The constructor word: 8, 9, 10, 11.  Lean:
    /// `HypervisorCapTarget.tagWord`.
    pub const fn tag_word(self) -> u64 {
        match self {
            Self::InterruptLine { .. } => 8,
            Self::DeviceControl { .. } => 9,
            Self::DeviceGroup { .. } => 10,
            Self::SharedRegion { .. } => 11,
        }
    }

    /// The one word.  Lean: `HypervisorCapTarget.word`.
    pub const fn word(self) -> u64 {
        match self {
            Self::InterruptLine { space, intid } => (space as u64) | ((intid as u64) << 32),
            Self::DeviceControl { unit } => unit as u64,
            Self::DeviceGroup { unit, group } => (group as u64) | ((unit as u64) << 32),
            Self::SharedRegion { frame } => frame as u64,
        }
    }

    /// The target two words name.  Lean: `HypervisorCapTarget.ofTagWords`.
    pub const fn from_tag_words(k: u64, w: u64) -> Option<Self> {
        match k {
            8 if w < (1 << 48) => Some(Self::InterruptLine {
                space: w as u32,
                intid: (w >> 32) as u16,
            }),
            9 if w < (1 << 16) => Some(Self::DeviceControl { unit: w as u16 }),
            10 if w < (1 << 48) => Some(Self::DeviceGroup {
                unit: (w >> 32) as u16,
                group: w as u32,
            }),
            11 if w < (1 << 32) => Some(Self::SharedRegion { frame: w as u32 }),
            _ => None,
        }
    }
}

/// The rights a guest or device mapping is asked for.  Lean: `MapRights`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MapRights {
    /// The mapping may be read.
    pub read: bool,
    /// The mapping may be written.
    pub write: bool,
    /// The mapping may be executed (by a guest only).
    pub execute: bool,
}

impl MapRights {
    /// The rights as a word: bit 0 read, bit 1 write, bit 2 execute.
    pub const fn word(self) -> u64 {
        (self.read as u64) | ((self.write as u64) << 1) | ((self.execute as u64) << 2)
    }

    /// The rights a word names; `None` for any bit past bit 2.
    pub const fn from_word(w: u64) -> Option<Self> {
        if w < 8 {
            Some(Self {
                read: w & 1 != 0,
                write: w & 2 != 0,
                execute: w & 4 != 0,
            })
        } else {
            None
        }
    }

    /// Whether a device mapping accepts these rights: readable, never
    /// executable.
    pub const fn device_admissible(self) -> bool {
        self.read && !self.execute
    }
}

/// How a doorbell matches a guest store: an access width of
/// `1 << width_log2` bytes, and optionally the value written (the queue
/// index of a virtio-mmio notify write).  Lean: `DoorbellMatch`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DoorbellMatch {
    /// The access width's base-2 logarithm, below 4.
    pub width_log2: u8,
    /// Whether the entry matches only stores of its match value.
    pub match_value: bool,
}

impl DoorbellMatch {
    /// The match as a word: bits 0 and 1 the width's logarithm, bit 8
    /// whether a value is matched.  Lean: `DoorbellMatch.word`.
    pub const fn word(self) -> u64 {
        ((self.width_log2 & 3) as u64) | ((self.match_value as u64) << 8)
    }

    /// The match a word names; `None` for a bit outside 0, 1 and 8.  Lean:
    /// `DoorbellMatch.ofWord?`.
    pub const fn from_word(w: u64) -> Option<Self> {
        if w & !0x103 == 0 {
            Some(Self {
                width_log2: (w & 3) as u8,
                match_value: w & 0x100 != 0,
            })
        } else {
            None
        }
    }

    /// The access width in bytes.  Lean: `DoorbellMatch.width`.
    pub const fn width(self) -> u64 {
        1 << (self.width_log2 & 3)
    }
}

/// An injection's flags: a maintenance exit when the guest ends the
/// interrupt, and a software-generated interrupt's source VCPU.  Lean:
/// `InjectFlags`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InjectFlags {
    /// Ask for a maintenance exit when the guest ends the interrupt.
    pub notify_on_end: bool,
    /// A software-generated interrupt's source VCPU, 0 to 7.
    pub source: u8,
}

impl InjectFlags {
    /// The flags as a word: bit 0 `notify_on_end`, bits 8 to 10 `source`.
    /// Lean: `InjectFlags.word`.
    pub const fn word(self) -> u64 {
        (self.notify_on_end as u64) | (((self.source & 7) as u64) << 8)
    }

    /// The flags a word names; `None` for a bit outside 0 and 8 to 10.
    /// Lean: `InjectFlags.ofWord?`.
    pub const fn from_word(w: u64) -> Option<Self> {
        if w & !0x701 == 0 {
            Some(Self {
                notify_on_end: w & 1 != 0,
                source: ((w >> 8) & 7) as u8,
            })
        } else {
            None
        }
    }
}

/// A virtual interrupt's state, as the query answers it.  Lean:
/// `InterruptState`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u64)]
pub enum InterruptState {
    /// In neither the list registers nor the overflow set.
    Absent = 0,
    /// Pending.
    Pending = 1,
    /// Active.
    Active = 2,
    /// Active and pending.
    ActivePending = 3,
}

impl InterruptState {
    /// Every state, in word order.
    pub const ALL: [Self; 4] = [
        Self::Absent,
        Self::Pending,
        Self::Active,
        Self::ActivePending,
    ];

    /// The state's word.  Lean: `InterruptState.word`.
    pub const fn word(self) -> u64 {
        self as u64
    }

    /// The state a word names.  Lean: `InterruptState.ofWord?`.
    pub const fn from_word(w: u64) -> Option<Self> {
        if w < 4 {
            Some(Self::ALL[w as usize])
        } else {
            None
        }
    }
}

/// The VCPU registers a monitor reads and writes; indices 0 to 23 are seL4's
/// `seL4_VCPUReg` for aarch64.  Lean: `VcpuRegister`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u64)]
pub enum VcpuRegister {
    /// `SCTLR_EL1`.
    Sctlr = 0,
    /// `TTBR0_EL1`.
    Ttbr0 = 1,
    /// `TTBR1_EL1`.
    Ttbr1 = 2,
    /// `TCR_EL1`.
    Tcr = 3,
    /// `MAIR_EL1`.
    Mair = 4,
    /// `AMAIR_EL1`.
    Amair = 5,
    /// `CONTEXTIDR_EL1`.
    Contextidr = 6,
    /// `ACTLR_EL1`.
    Actlr = 7,
    /// `CPACR_EL1`.
    Cpacr = 8,
    /// `AFSR0_EL1`.
    Afsr0 = 9,
    /// `AFSR1_EL1`.
    Afsr1 = 10,
    /// `ESR_EL1`.
    Esr = 11,
    /// `FAR_EL1`.
    Far = 12,
    /// `ISR_EL1`, read only.
    Isr = 13,
    /// `VBAR_EL1`.
    Vbar = 14,
    /// `TPIDR_EL1`.
    TpidrEl1 = 15,
    /// `VMPIDR_EL2`.
    Vmpidr = 16,
    /// `SP_EL1`.
    SpEl1 = 17,
    /// `ELR_EL1`.
    ElrEl1 = 18,
    /// `SPSR_EL1`.
    SpsrEl1 = 19,
    /// `CNTV_CTL_EL0`.
    CntvCtl = 20,
    /// `CNTV_CVAL_EL0`.
    CntvCval = 21,
    /// `CNTVOFF_EL2`.
    Cntvoff = 22,
    /// `CNTKCTL_EL1`.
    Cntkctl = 23,
    /// `PAR_EL1`.
    Par = 24,
    /// `CSSELR_EL1`.
    Csselr = 25,
}

/// The number of VCPU registers.  Lean: `vcpuRegisterCount`.
pub const VCPU_REGISTER_COUNT: u64 = 26;

impl VcpuRegister {
    /// Every register, in index order.  Lean: `VcpuRegister.all`.
    pub const ALL: [Self; 26] = [
        Self::Sctlr,
        Self::Ttbr0,
        Self::Ttbr1,
        Self::Tcr,
        Self::Mair,
        Self::Amair,
        Self::Contextidr,
        Self::Actlr,
        Self::Cpacr,
        Self::Afsr0,
        Self::Afsr1,
        Self::Esr,
        Self::Far,
        Self::Isr,
        Self::Vbar,
        Self::TpidrEl1,
        Self::Vmpidr,
        Self::SpEl1,
        Self::ElrEl1,
        Self::SpsrEl1,
        Self::CntvCtl,
        Self::CntvCval,
        Self::Cntvoff,
        Self::Cntkctl,
        Self::Par,
        Self::Csselr,
    ];

    /// The register's index, its bit in a mask.  Lean: `VcpuRegister.index`.
    pub const fn index(self) -> u64 {
        self as u64
    }

    /// Whether a monitor may write it.  Lean: `VcpuRegister.writable`.
    pub const fn writable(self) -> bool {
        !matches!(self, Self::Isr)
    }

    /// Whether `mask` names the register.  Lean: `VcpuRegister.ofMask`.
    pub const fn in_mask(self, mask: u64) -> bool {
        (mask >> self.index()) & 1 == 1
    }
}

/// Whether a read accepts `mask`: no bit at or past the register count.
pub const fn read_mask_valid(mask: u64) -> bool {
    mask < (1 << VCPU_REGISTER_COUNT)
}

/// Whether a write accepts `mask`: a read's, naming no read-only register.
pub const fn write_mask_valid(mask: u64) -> bool {
    read_mask_valid(mask) && !VcpuRegister::Isr.in_mask(mask)
}

/// The type of a capability an operation is invoked on or names.  Lean:
/// `InterfaceCapType`, with the kernel's `CapType` cases this interface uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InterfaceCapType {
    /// A page table object capability.
    PageTable,
    /// A frame object capability.
    Frame,
    /// A notification object capability.
    Notification,
    /// A thread object capability.
    Tcb,
    /// A CNode object capability.
    CNode,
    /// An untyped object capability.
    Untyped,
    /// An interrupt handler capability.
    IrqHandler,
    /// A hypervisor object capability.
    Object(HypervisorObjectType),
    /// A virtual interrupt line.
    InterruptLine,
    /// A translation unit's control.
    DeviceControl,
    /// A group of requesters.
    DeviceGroup,
    /// A shared region.
    SharedRegion,
}

/// One message word an operation reads.  Lean: `ArgWord`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArgWord {
    /// A guest physical address.
    GuestAddress,
    /// A device address.
    DeviceAddress,
    /// A [`MapRights`] word.
    MapRights,
    /// Mapping attributes, 0 in this version.
    Attributes,
    /// A doorbell's index.
    DoorbellIndex,
    /// A [`DoorbellMatch`] word.
    DoorbellMatch,
    /// The value a doorbell matches.
    MatchValue,
    /// An interrupt route's index.
    RouteIndex,
    /// A virtual interrupt identifier.
    VirtualInterrupt,
    /// A virtual interrupt's priority.
    Priority,
    /// A virtual interrupt's group.
    Group,
    /// An [`InjectFlags`] word.
    InjectFlags,
    /// A VCPU register mask.
    RegisterMask,
    /// A counter value, 0 for none.
    Deadline,
    /// 1 to ask for a private interrupt's events, 0 to stop.
    Enable,
    /// A line's level.
    Level,
    /// A translation unit's group index.
    GroupIndex,
    /// The destination slot's index.
    DestIndex,
    /// The destination's depth.
    DestDepth,
}

/// Every operation of the hypervisor interface, its discriminant its
/// invocation label (67 to 90 and 93 to 97; 91 and 92 are the untyped
/// description and the slot query).  Lean: `HypervisorOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u64)]
pub enum HypervisorOp {
    /// Install a stage-2 intermediate table.
    GuestTableMap = 67,
    /// Take a stage-2 intermediate table out.
    GuestTableUnmap = 68,
    /// Map a frame or shared region at a guest address.
    GuestFrameMap = 69,
    /// Remove the guest mapping the frame or shared region owns.
    GuestFrameUnmap = 70,
    /// Issue a shared region for a guest-memory frame.
    GuestFrameShare = 71,
    /// Bind a doorbell.
    DoorbellRegister = 72,
    /// Free a doorbell.
    DoorbellUnregister = 73,
    /// Route a shared virtual interrupt to a VCPU.
    InterruptRouteSet = 74,
    /// Clear a route.
    InterruptRouteClear = 75,
    /// Bind a VCPU, a thread and a guest space.
    VcpuBind = 76,
    /// Undo a VCPU's binding.
    VcpuUnbind = 77,
    /// Read the VCPU registers a mask names.
    VcpuReadRegisters = 78,
    /// Write the VCPU registers a mask names.
    VcpuWriteRegisters = 79,
    /// Place a virtual interrupt.
    VcpuInject = 80,
    /// Answer a virtual interrupt's state.
    VcpuQueryInterrupt = 81,
    /// Take back a pending virtual interrupt.
    VcpuWithdrawInterrupt = 82,
    /// Inject a physical line hardware-linked.
    VcpuLinkInterrupt = 83,
    /// Undo a hardware link.
    VcpuUnlinkInterrupt = 84,
    /// Set the VCPU's deadline.
    VcpuSetDeadline = 85,
    /// Ask or stop asking to see a private virtual interrupt.
    VcpuWatchPrivate = 86,
    /// Re-arm a private virtual interrupt.
    VcpuAcknowledgeEvent = 87,
    /// Mint a line capability.
    InterruptLineMint = 88,
    /// Raise or lower a line's interrupt.
    InterruptLineSet = 89,
    /// Issue a group of a translation unit.
    DeviceGroupIssue = 90,
    /// Bind (or move) a group to a device space or a guest space.
    DeviceGroupBind = 93,
    /// Unbind a group.
    DeviceGroupUnbind = 94,
    /// Map a frame in a device space.
    DeviceFrameMap = 95,
    /// Remove a frame's device mapping.
    DeviceFrameUnmap = 96,
    /// Merge an untyped's empty children back into it.
    UntypedReclaim = 97,
}

impl HypervisorOp {
    /// Every operation, in label order.  Lean: `HypervisorOp.all`.
    pub const ALL: [Self; 29] = [
        Self::GuestTableMap,
        Self::GuestTableUnmap,
        Self::GuestFrameMap,
        Self::GuestFrameUnmap,
        Self::GuestFrameShare,
        Self::DoorbellRegister,
        Self::DoorbellUnregister,
        Self::InterruptRouteSet,
        Self::InterruptRouteClear,
        Self::VcpuBind,
        Self::VcpuUnbind,
        Self::VcpuReadRegisters,
        Self::VcpuWriteRegisters,
        Self::VcpuInject,
        Self::VcpuQueryInterrupt,
        Self::VcpuWithdrawInterrupt,
        Self::VcpuLinkInterrupt,
        Self::VcpuUnlinkInterrupt,
        Self::VcpuSetDeadline,
        Self::VcpuWatchPrivate,
        Self::VcpuAcknowledgeEvent,
        Self::InterruptLineMint,
        Self::InterruptLineSet,
        Self::DeviceGroupIssue,
        Self::DeviceGroupBind,
        Self::DeviceGroupUnbind,
        Self::DeviceFrameMap,
        Self::DeviceFrameUnmap,
        Self::UntypedReclaim,
    ];

    /// The invocation label.  Lean: `HypervisorOp.label`.
    pub const fn label(self) -> u64 {
        self as u64
    }

    /// The operation a label names.  Lean: `HypervisorOp.ofLabel?`.
    pub const fn from_label(label: u64) -> Option<Self> {
        match label {
            67..=90 => Some(Self::ALL[(label - 67) as usize]),
            93..=97 => Some(Self::ALL[(label - 69) as usize]),
            _ => None,
        }
    }

    /// The capability types it is invoked on.  Lean: `HypervisorOp.invokedOn`.
    pub const fn invoked_on(self) -> &'static [InterfaceCapType] {
        use HypervisorObjectType as K;
        use InterfaceCapType as C;
        match self {
            Self::GuestTableMap | Self::GuestTableUnmap => &[C::PageTable],
            Self::GuestFrameMap | Self::GuestFrameUnmap => &[C::Frame, C::SharedRegion],
            Self::GuestFrameShare | Self::DeviceFrameMap | Self::DeviceFrameUnmap => &[C::Frame],
            Self::DoorbellRegister
            | Self::DoorbellUnregister
            | Self::InterruptRouteSet
            | Self::InterruptRouteClear => &[C::Object(K::GuestSpace)],
            Self::VcpuBind
            | Self::VcpuUnbind
            | Self::VcpuReadRegisters
            | Self::VcpuWriteRegisters
            | Self::VcpuInject
            | Self::VcpuQueryInterrupt
            | Self::VcpuWithdrawInterrupt
            | Self::VcpuLinkInterrupt
            | Self::VcpuUnlinkInterrupt
            | Self::VcpuSetDeadline
            | Self::VcpuWatchPrivate
            | Self::VcpuAcknowledgeEvent
            | Self::InterruptLineMint => &[C::Object(K::Vcpu)],
            Self::InterruptLineSet => &[C::InterruptLine],
            Self::DeviceGroupIssue => &[C::DeviceControl],
            Self::DeviceGroupBind | Self::DeviceGroupUnbind => {
                &[C::Object(K::DeviceSpace), C::Object(K::GuestSpace)]
            }
            Self::UntypedReclaim => &[C::Untyped],
        }
    }

    /// The right the invoked capability must carry.  Lean:
    /// `HypervisorOp.requiredRight`.
    pub const fn required_right(self) -> Option<AccessRight> {
        match self {
            Self::GuestFrameMap
            | Self::GuestFrameUnmap
            | Self::DeviceFrameMap
            | Self::DeviceFrameUnmap
            | Self::UntypedReclaim => None,
            Self::GuestFrameShare => Some(AccessRight::Grant),
            Self::VcpuReadRegisters | Self::VcpuQueryInterrupt => Some(AccessRight::Read),
            _ => Some(AccessRight::Write),
        }
    }

    /// The message words it reads, in order.  Lean: `HypervisorOp.args`.
    pub const fn args(self) -> &'static [ArgWord] {
        use ArgWord as A;
        match self {
            Self::GuestTableMap => &[A::GuestAddress],
            Self::GuestFrameMap => &[A::GuestAddress, A::MapRights, A::Attributes],
            Self::GuestFrameShare => &[A::DestIndex, A::DestDepth],
            Self::DoorbellRegister => &[
                A::DoorbellIndex,
                A::GuestAddress,
                A::DoorbellMatch,
                A::MatchValue,
            ],
            Self::DoorbellUnregister => &[A::DoorbellIndex],
            Self::InterruptRouteSet => &[A::RouteIndex, A::VirtualInterrupt],
            Self::InterruptRouteClear => &[A::RouteIndex],
            Self::VcpuReadRegisters | Self::VcpuWriteRegisters => &[A::RegisterMask],
            Self::VcpuInject => &[A::VirtualInterrupt, A::Priority, A::Group, A::InjectFlags],
            Self::VcpuQueryInterrupt | Self::VcpuWithdrawInterrupt | Self::VcpuAcknowledgeEvent => {
                &[A::VirtualInterrupt]
            }
            Self::VcpuLinkInterrupt => &[A::VirtualInterrupt, A::Priority],
            Self::VcpuSetDeadline => &[A::Deadline],
            Self::VcpuWatchPrivate => &[A::VirtualInterrupt, A::Enable],
            Self::InterruptLineMint => &[A::VirtualInterrupt, A::DestIndex, A::DestDepth],
            Self::InterruptLineSet => &[A::Level],
            Self::DeviceGroupIssue => &[A::GroupIndex, A::DestIndex, A::DestDepth],
            Self::DeviceFrameMap => &[A::DeviceAddress, A::MapRights, A::Attributes],
            Self::GuestTableUnmap
            | Self::GuestFrameUnmap
            | Self::VcpuBind
            | Self::VcpuUnbind
            | Self::VcpuUnlinkInterrupt
            | Self::DeviceGroupBind
            | Self::DeviceGroupUnbind
            | Self::DeviceFrameUnmap
            | Self::UntypedReclaim => &[],
        }
    }

    /// Whether register values follow the listed words.  Lean:
    /// `HypervisorOp.trailingValues`.
    pub const fn trailing_values(self) -> bool {
        matches!(self, Self::VcpuWriteRegisters)
    }

    /// The extra capabilities it names, in order.  Lean:
    /// `HypervisorOp.extraCaps`.
    pub const fn extra_caps(self) -> &'static [InterfaceCapType] {
        use HypervisorObjectType as K;
        use InterfaceCapType as C;
        match self {
            Self::GuestTableMap | Self::GuestFrameMap => &[C::Object(K::GuestSpace)],
            Self::GuestFrameShare | Self::InterruptLineMint | Self::DeviceGroupIssue => &[C::CNode],
            Self::DoorbellRegister => &[C::Notification],
            Self::InterruptRouteSet => &[C::Object(K::Vcpu)],
            Self::VcpuBind => &[C::Tcb, C::Object(K::GuestSpace)],
            Self::VcpuLinkInterrupt | Self::VcpuUnlinkInterrupt => &[C::IrqHandler],
            Self::DeviceGroupBind | Self::DeviceGroupUnbind => &[C::DeviceGroup],
            Self::DeviceFrameMap => &[C::Object(K::DeviceSpace)],
            _ => &[],
        }
    }

    /// The right each extra capability must carry, in order.  Lean:
    /// `HypervisorOp.extraCapRights`.
    pub const fn extra_cap_rights(self) -> &'static [Option<AccessRight>] {
        const W: Option<AccessRight> = Some(AccessRight::Write);
        match self {
            Self::GuestTableMap
            | Self::GuestFrameMap
            | Self::DoorbellRegister
            | Self::InterruptRouteSet
            | Self::DeviceGroupBind
            | Self::DeviceGroupUnbind
            | Self::DeviceFrameMap => &[W],
            Self::VcpuBind => &[W, W],
            Self::GuestFrameShare
            | Self::InterruptLineMint
            | Self::DeviceGroupIssue
            | Self::VcpuLinkInterrupt
            | Self::VcpuUnlinkInterrupt => &[None],
            _ => &[],
        }
    }

    /// Whether a success answers message words.  Lean:
    /// `HypervisorOp.returnsMessage`.
    pub const fn returns_message(self) -> bool {
        matches!(self, Self::VcpuReadRegisters | Self::VcpuQueryInterrupt)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syscall::OperationId;

    #[test]
    fn labels_follow_every_kernel_label() {
        for raw in 0..OperationId::ENCODING_BOUND {
            if let Some(sid) = OperationId::from_u64(raw) {
                if let Some(l) = sid.label() {
                    for op in HypervisorOp::ALL {
                        assert_ne!(l, op.label(), "{sid:?} takes {op:?}'s label");
                    }
                }
            }
        }
    }

    #[test]
    fn label_round_trip() {
        for (i, op) in HypervisorOp::ALL.iter().enumerate() {
            let i = i as u64;
            assert_eq!(op.label(), if i < 24 { 67 + i } else { 69 + i });
            assert_eq!(HypervisorOp::from_label(op.label()), Some(*op));
        }
        for l in [66, 91, 92, 98] {
            assert_eq!(HypervisorOp::from_label(l), None);
        }
    }

    #[test]
    fn target_round_trip() {
        for t in [
            HypervisorCapTarget::InterruptLine {
                space: 0xdead_beef,
                intid: 1019,
            },
            HypervisorCapTarget::InterruptLine {
                space: u32::MAX,
                intid: u16::MAX,
            },
            HypervisorCapTarget::DeviceControl { unit: u16::MAX },
            HypervisorCapTarget::DeviceGroup {
                unit: 3,
                group: u32::MAX,
            },
            HypervisorCapTarget::SharedRegion { frame: u32::MAX },
        ] {
            assert!(t.tag_word() >= 8);
            assert_eq!(
                HypervisorCapTarget::from_tag_words(t.tag_word(), t.word()),
                Some(t)
            );
        }
        assert_eq!(HypervisorCapTarget::from_tag_words(8, 1 << 48), None);
        assert_eq!(HypervisorCapTarget::from_tag_words(9, 1 << 16), None);
        assert_eq!(HypervisorCapTarget::from_tag_words(11, 1 << 32), None);
        assert_eq!(HypervisorCapTarget::from_tag_words(7, 0), None);
    }

    #[test]
    fn flag_and_rights_round_trip() {
        for d in [false, true] {
            let f = GuestSpaceFlags { debugged: d };
            assert_eq!(GuestSpaceFlags::from_word(f.word()), Some(f));
        }
        assert_eq!(GuestSpaceFlags::from_word(2), None);
        for w in 0..8 {
            let r = MapRights::from_word(w).unwrap();
            assert_eq!(r.word(), w);
        }
        assert_eq!(MapRights::from_word(8), None);
        for w in 0..0x1000 {
            if let Some(m) = DoorbellMatch::from_word(w) {
                assert_eq!(m.word(), w);
            }
            if let Some(f) = InjectFlags::from_word(w) {
                assert_eq!(f.word(), w);
            }
            if let Some(s) = InterruptState::from_word(w) {
                assert_eq!(s.word(), w);
            }
        }
        assert_eq!(DoorbellMatch::from_word(4), None);
        assert_eq!(InjectFlags::from_word(2), None);
        assert_eq!(InterruptState::from_word(4), None);
    }

    #[test]
    fn register_indices_and_masks() {
        for (i, r) in VcpuRegister::ALL.iter().enumerate() {
            assert_eq!(r.index(), i as u64);
            assert_eq!(r.writable(), *r != VcpuRegister::Isr);
        }
        assert!(read_mask_valid((1 << 26) - 1));
        assert!(!read_mask_valid(1 << 26));
        assert!(!write_mask_valid(1 << 13));
        assert!(write_mask_valid((1 << 26) - 1 - (1 << 13)));
    }

    #[test]
    fn messages_fit() {
        for op in HypervisorOp::ALL {
            let words = op.args().len() as u64
                + if op.trailing_values() {
                    VCPU_REGISTER_COUNT
                } else {
                    0
                };
            assert!(words <= 120);
            assert!(op.extra_caps().len() <= 3);
            assert_eq!(op.extra_cap_rights().len(), op.extra_caps().len());
            assert!(!op.invoked_on().is_empty());
        }
    }
}
