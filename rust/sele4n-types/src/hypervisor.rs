// SPDX-License-Identifier: MIT
//! The hypervisor interface (WS-VZ VZ2.1 and VZ2.4) — 1:1 with
//! `SeLe4n/Kernel/Hypervisor/Interface/Spec.lean`.
//!
//! Types only: the kernel dispatches none of these operations yet.  Every
//! label is past the last one [`crate::SyscallId::label`] answers (66), every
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
}

impl HypervisorCapTarget {
    /// The constructor word: 8, 9, 10.  Lean: `HypervisorCapTarget.tagWord`.
    pub const fn tag_word(self) -> u64 {
        match self {
            Self::InterruptLine { .. } => 8,
            Self::DeviceControl { .. } => 9,
            Self::DeviceGroup { .. } => 10,
        }
    }

    /// The one word.  Lean: `HypervisorCapTarget.word`.
    pub const fn word(self) -> u64 {
        match self {
            Self::InterruptLine { space, intid } => (space as u64) | ((intid as u64) << 32),
            Self::DeviceControl { unit } => unit as u64,
            Self::DeviceGroup { unit, group } => (group as u64) | ((unit as u64) << 32),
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
    /// A doorbell range's size in bytes.
    RangeSize,
    /// An interrupt route's index.
    RouteIndex,
    /// A virtual interrupt identifier.
    VirtualInterrupt,
    /// A virtual interrupt's priority.
    Priority,
    /// A virtual interrupt's group.
    Group,
    /// A VCPU register mask.
    RegisterMask,
    /// A counter value, 0 for none.
    Deadline,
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
/// invocation label (67 to 90).  Lean: `HypervisorOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u64)]
pub enum HypervisorOp {
    /// Install a stage-2 intermediate table.
    GuestTableMap = 67,
    /// Take a stage-2 intermediate table out.
    GuestTableUnmap = 68,
    /// Map a frame at a guest address.
    GuestFrameMap = 69,
    /// Remove the mapping at a guest address.
    GuestUnmap = 70,
    /// Bind a doorbell.
    DoorbellRegister = 71,
    /// Free a doorbell.
    DoorbellUnregister = 72,
    /// Route a shared virtual interrupt to a VCPU.
    InterruptRouteSet = 73,
    /// Clear a route.
    InterruptRouteClear = 74,
    /// Bind a VCPU, a thread and a guest space.
    VcpuBind = 75,
    /// Undo a VCPU's binding.
    VcpuUnbind = 76,
    /// Read the VCPU registers a mask names.
    VcpuReadRegisters = 77,
    /// Write the VCPU registers a mask names.
    VcpuWriteRegisters = 78,
    /// Place a virtual interrupt.
    VcpuInject = 79,
    /// Inject a physical line hardware-linked.
    VcpuLinkInterrupt = 80,
    /// Undo a hardware link.
    VcpuUnlinkInterrupt = 81,
    /// Set the VCPU's deadline.
    VcpuSetDeadline = 82,
    /// Re-arm a private virtual interrupt.
    VcpuAcknowledgeEvent = 83,
    /// Mint a line capability.
    InterruptLineMint = 84,
    /// Raise or lower a line's interrupt.
    InterruptLineSet = 85,
    /// Issue a group of a translation unit.
    DeviceGroupIssue = 86,
    /// Bind a group to a device space or a guest space.
    DeviceGroupBind = 87,
    /// Unbind a group.
    DeviceGroupUnbind = 88,
    /// Map a frame in a device space.
    DeviceFrameMap = 89,
    /// Remove a frame's device mapping.
    DeviceFrameUnmap = 90,
}

impl HypervisorOp {
    /// Every operation, in label order.  Lean: `HypervisorOp.all`.
    pub const ALL: [Self; 24] = [
        Self::GuestTableMap,
        Self::GuestTableUnmap,
        Self::GuestFrameMap,
        Self::GuestUnmap,
        Self::DoorbellRegister,
        Self::DoorbellUnregister,
        Self::InterruptRouteSet,
        Self::InterruptRouteClear,
        Self::VcpuBind,
        Self::VcpuUnbind,
        Self::VcpuReadRegisters,
        Self::VcpuWriteRegisters,
        Self::VcpuInject,
        Self::VcpuLinkInterrupt,
        Self::VcpuUnlinkInterrupt,
        Self::VcpuSetDeadline,
        Self::VcpuAcknowledgeEvent,
        Self::InterruptLineMint,
        Self::InterruptLineSet,
        Self::DeviceGroupIssue,
        Self::DeviceGroupBind,
        Self::DeviceGroupUnbind,
        Self::DeviceFrameMap,
        Self::DeviceFrameUnmap,
    ];

    /// The invocation label.  Lean: `HypervisorOp.label`.
    pub const fn label(self) -> u64 {
        self as u64
    }

    /// The operation a label names.  Lean: `HypervisorOp.ofLabel?`.
    pub const fn from_label(label: u64) -> Option<Self> {
        if label >= 67 && label <= 90 {
            Some(Self::ALL[(label - 67) as usize])
        } else {
            None
        }
    }

    /// The capability types it is invoked on.  Lean: `HypervisorOp.invokedOn`.
    pub const fn invoked_on(self) -> &'static [InterfaceCapType] {
        use HypervisorObjectType as K;
        use InterfaceCapType as C;
        match self {
            Self::GuestTableMap | Self::GuestTableUnmap => &[C::PageTable],
            Self::GuestFrameMap | Self::DeviceFrameMap | Self::DeviceFrameUnmap => &[C::Frame],
            Self::GuestUnmap
            | Self::DoorbellRegister
            | Self::DoorbellUnregister
            | Self::InterruptRouteSet
            | Self::InterruptRouteClear => &[C::Object(K::GuestSpace)],
            Self::VcpuBind
            | Self::VcpuUnbind
            | Self::VcpuReadRegisters
            | Self::VcpuWriteRegisters
            | Self::VcpuInject
            | Self::VcpuLinkInterrupt
            | Self::VcpuUnlinkInterrupt
            | Self::VcpuSetDeadline
            | Self::VcpuAcknowledgeEvent
            | Self::InterruptLineMint => &[C::Object(K::Vcpu)],
            Self::InterruptLineSet => &[C::InterruptLine],
            Self::DeviceGroupIssue => &[C::DeviceControl],
            Self::DeviceGroupBind | Self::DeviceGroupUnbind => {
                &[C::Object(K::DeviceSpace), C::Object(K::GuestSpace)]
            }
        }
    }

    /// The right the invoked capability must carry.  Lean:
    /// `HypervisorOp.requiredRight`.
    pub const fn required_right(self) -> Option<AccessRight> {
        match self {
            Self::GuestFrameMap
            | Self::GuestUnmap
            | Self::DeviceFrameMap
            | Self::DeviceFrameUnmap => None,
            Self::VcpuReadRegisters => Some(AccessRight::Read),
            _ => Some(AccessRight::Write),
        }
    }

    /// The message words it reads, in order.  Lean: `HypervisorOp.args`.
    pub const fn args(self) -> &'static [ArgWord] {
        use ArgWord as A;
        match self {
            Self::GuestTableMap | Self::GuestUnmap => &[A::GuestAddress],
            Self::GuestFrameMap => &[A::GuestAddress, A::MapRights, A::Attributes],
            Self::DoorbellRegister => &[A::DoorbellIndex, A::GuestAddress, A::RangeSize],
            Self::DoorbellUnregister => &[A::DoorbellIndex],
            Self::InterruptRouteSet => &[A::RouteIndex, A::VirtualInterrupt],
            Self::InterruptRouteClear => &[A::RouteIndex],
            Self::VcpuReadRegisters | Self::VcpuWriteRegisters => &[A::RegisterMask],
            Self::VcpuInject => &[A::VirtualInterrupt, A::Priority, A::Group],
            Self::VcpuLinkInterrupt => &[A::VirtualInterrupt, A::Priority],
            Self::VcpuSetDeadline => &[A::Deadline],
            Self::VcpuAcknowledgeEvent => &[A::VirtualInterrupt],
            Self::InterruptLineMint => &[A::VirtualInterrupt, A::DestIndex, A::DestDepth],
            Self::InterruptLineSet => &[A::Level],
            Self::DeviceGroupIssue => &[A::GroupIndex, A::DestIndex, A::DestDepth],
            Self::DeviceFrameMap => &[A::DeviceAddress, A::MapRights],
            Self::GuestTableUnmap
            | Self::VcpuBind
            | Self::VcpuUnbind
            | Self::VcpuUnlinkInterrupt
            | Self::DeviceGroupBind
            | Self::DeviceGroupUnbind
            | Self::DeviceFrameUnmap => &[],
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
            Self::DoorbellRegister => &[C::Notification],
            Self::InterruptRouteSet => &[C::Object(K::Vcpu)],
            Self::VcpuBind => &[C::Tcb, C::Object(K::GuestSpace)],
            Self::VcpuLinkInterrupt | Self::VcpuUnlinkInterrupt => &[C::IrqHandler],
            Self::InterruptLineMint | Self::DeviceGroupIssue => &[C::CNode],
            Self::DeviceGroupBind | Self::DeviceGroupUnbind => &[C::DeviceGroup],
            Self::DeviceFrameMap => &[C::Object(K::DeviceSpace)],
            _ => &[],
        }
    }

    /// Whether a success answers message words.  Lean:
    /// `HypervisorOp.returnsMessage`.
    pub const fn returns_message(self) -> bool {
        matches!(self, Self::VcpuReadRegisters)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syscall::SyscallId;

    #[test]
    fn labels_follow_every_kernel_label() {
        for raw in 0..SyscallId::ENCODING_BOUND {
            if let Some(sid) = SyscallId::from_u64(raw) {
                if let Some(l) = sid.label() {
                    for op in HypervisorOp::ALL {
                        assert!(l < op.label(), "{sid:?} label {l} reaches {op:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn label_round_trip() {
        for (i, op) in HypervisorOp::ALL.iter().enumerate() {
            assert_eq!(op.label(), 67 + i as u64);
            assert_eq!(HypervisorOp::from_label(op.label()), Some(*op));
        }
        assert_eq!(HypervisorOp::from_label(66), None);
        assert_eq!(HypervisorOp::from_label(91), None);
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
        ] {
            assert!(t.tag_word() >= 8);
            assert_eq!(
                HypervisorCapTarget::from_tag_words(t.tag_word(), t.word()),
                Some(t)
            );
        }
        assert_eq!(HypervisorCapTarget::from_tag_words(8, 1 << 48), None);
        assert_eq!(HypervisorCapTarget::from_tag_words(9, 1 << 16), None);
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
            assert!(!op.invoked_on().is_empty());
        }
    }
}
