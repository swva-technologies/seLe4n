// SPDX-License-Identifier: MIT
//! A guest's exit messages and their reply (WS-VZ VZ2.2) — 1:1 with
//! `SeLe4n/Kernel/Hypervisor/ExitMessage/Spec.lean`.
//!
//! An exit is a fault message through the VCPU's bound thread's fault
//! endpoint: its label is the exit's tag (10 to 13, after seL4's fault tags,
//! whose 7, 8 and 9 stay reserved), its words the exit's.  A guest's memory
//! and instruction exits share one layout: the syndrome, the guest physical
//! address (0 where none) and the named register's value; an `HVC` or `SMC`
//! carries `X0`-`X3` in that place.  The reply is two words: flags (bit 0
//! advance the program counter, bit 1 write the named register) and the value.
//! Types only: the kernel sends none of these yet.

/// A stage-2 abort.  Lean: `ExitTag.guestMemory`.
pub const EXIT_GUEST_MEMORY: u64 = 10;
/// A trapped instruction, a call among them.  Lean: `ExitTag.guestInstruction`.
pub const EXIT_GUEST_INSTRUCTION: u64 = 11;
/// A maintenance exit.  Lean: `ExitTag.maintenance`.
pub const EXIT_MAINTENANCE: u64 = 12;
/// A private virtual-interrupt event.  Lean: `ExitTag.privateInterrupt`.
pub const EXIT_PRIVATE_INTERRUPT: u64 = 13;

/// The most words an exit carries.
pub const EXIT_MAX_WORDS: usize = 6;

/// Why a guest stopped.  Lean: `GuestExit`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GuestExit {
    /// A stage-2 abort.
    Memory {
        syndrome: u64,
        guest_address: u64,
        value: u64,
    },
    /// A trapped instruction other than a call.
    Instruction { syndrome: u64, value: u64 },
    /// An `HVC` or `SMC` and its arguments.
    Call { syndrome: u64, args: [u64; 4] },
    /// A maintenance exit for a virtual interrupt.
    Maintenance { intid: u64 },
    /// A private virtual-interrupt event.
    PrivateInterrupt { intid: u64 },
}

/// Whether a syndrome is a call's: exception class `0x16` (`HVC64`) or
/// `0x17` (`SMC64`).  Lean: `isCallSyndrome`.
pub const fn is_call_syndrome(syndrome: u64) -> bool {
    let ec = (syndrome >> 26) & 0x3F;
    ec == 0x16 || ec == 0x17
}

/// An exit as a message: its tag and its words.  Lean: `ExitMessage`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExitMessage {
    /// The fault label.
    pub tag: u64,
    /// How many of `words` the message carries.
    pub len: usize,
    /// The words, from the first message register.
    pub words: [u64; EXIT_MAX_WORDS],
}

impl ExitMessage {
    /// The words the message carries.
    pub fn words(&self) -> &[u64] {
        &self.words[..self.len]
    }
}

impl GuestExit {
    /// Whether the syndrome agrees with the layout.  Lean:
    /// `GuestExit.wellFormed`.
    pub const fn well_formed(self) -> bool {
        match self {
            Self::Instruction { syndrome, .. } => !is_call_syndrome(syndrome),
            Self::Call { syndrome, .. } => is_call_syndrome(syndrome),
            _ => true,
        }
    }

    /// The exit's message.  Lean: `GuestExit.encode`.
    pub const fn encode(self) -> ExitMessage {
        match self {
            Self::Memory {
                syndrome,
                guest_address,
                value,
            } => ExitMessage {
                tag: EXIT_GUEST_MEMORY,
                len: 3,
                words: [syndrome, guest_address, value, 0, 0, 0],
            },
            Self::Instruction { syndrome, value } => ExitMessage {
                tag: EXIT_GUEST_INSTRUCTION,
                len: 3,
                words: [syndrome, 0, value, 0, 0, 0],
            },
            Self::Call { syndrome, args } => ExitMessage {
                tag: EXIT_GUEST_INSTRUCTION,
                len: 6,
                words: [syndrome, 0, args[0], args[1], args[2], args[3]],
            },
            Self::Maintenance { intid } => ExitMessage {
                tag: EXIT_MAINTENANCE,
                len: 1,
                words: [intid, 0, 0, 0, 0, 0],
            },
            Self::PrivateInterrupt { intid } => ExitMessage {
                tag: EXIT_PRIVATE_INTERRUPT,
                len: 1,
                words: [intid, 0, 0, 0, 0, 0],
            },
        }
    }

    /// The exit a tag and words name; `None` for anything that is no exit's
    /// encoding.  Lean: `ExitMessage.decode`.
    pub fn decode(tag: u64, words: &[u64]) -> Option<Self> {
        match (tag, words) {
            (EXIT_GUEST_MEMORY, &[syndrome, guest_address, value]) => Some(Self::Memory {
                syndrome,
                guest_address,
                value,
            }),
            (EXIT_GUEST_INSTRUCTION, &[syndrome, 0, value]) if !is_call_syndrome(syndrome) => {
                Some(Self::Instruction { syndrome, value })
            }
            (EXIT_GUEST_INSTRUCTION, &[syndrome, 0, a0, a1, a2, a3])
                if is_call_syndrome(syndrome) =>
            {
                Some(Self::Call {
                    syndrome,
                    args: [a0, a1, a2, a3],
                })
            }
            (EXIT_MAINTENANCE, &[intid]) => Some(Self::Maintenance { intid }),
            (EXIT_PRIVATE_INTERRUPT, &[intid]) => Some(Self::PrivateInterrupt { intid }),
            _ => None,
        }
    }
}

/// The monitor's answer to an exit.  Lean: `ExitReply`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExitReply {
    /// Advance the program counter by one instruction.
    pub advance: bool,
    /// The value written to the named register, if any.
    pub write: Option<u64>,
}

impl ExitReply {
    /// The reply's two words.  Lean: `ExitReply.encode`.
    pub const fn encode(self) -> [u64; 2] {
        let flags = (self.advance as u64) | ((self.write.is_some() as u64) << 1);
        let value = match self.write {
            Some(v) => v,
            None => 0,
        };
        [flags, value]
    }

    /// The reply two words name.  Lean: `ExitReply.decode`.
    pub fn decode(words: &[u64]) -> Option<Self> {
        match *words {
            [0, 0] => Some(Self {
                advance: false,
                write: None,
            }),
            [1, 0] => Some(Self {
                advance: true,
                write: None,
            }),
            [2, v] => Some(Self {
                advance: false,
                write: Some(v),
            }),
            [3, v] => Some(Self {
                advance: true,
                write: Some(v),
            }),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const HVC: u64 = 0x16 << 26;
    const SMC: u64 = 0x17 << 26;
    const DABT: u64 = (0x24 << 26) | 0x0100_0000;

    fn samples() -> [GuestExit; 6] {
        [
            GuestExit::Memory {
                syndrome: DABT,
                guest_address: 0x4000_1000,
                value: 7,
            },
            GuestExit::Instruction {
                syndrome: 0x18 << 26,
                value: u64::MAX,
            },
            GuestExit::Call {
                syndrome: HVC,
                args: [0x8400_0000, 1, 2, 3],
            },
            GuestExit::Call {
                syndrome: SMC,
                args: [u64::MAX, 0, 0, 0],
            },
            GuestExit::Maintenance { intid: 40 },
            GuestExit::PrivateInterrupt { intid: 27 },
        ]
    }

    #[test]
    fn exit_round_trip() {
        for e in samples() {
            assert!(e.well_formed());
            let m = e.encode();
            assert_eq!(GuestExit::decode(m.tag, m.words()), Some(e));
        }
    }

    #[test]
    fn decode_refuses_what_no_exit_encodes() {
        assert_eq!(GuestExit::decode(11, &[HVC, 0, 5]), None);
        assert_eq!(GuestExit::decode(11, &[0x18 << 26, 0, 1, 2, 3, 4]), None);
        assert_eq!(GuestExit::decode(11, &[0x18 << 26, 1, 5]), None);
        assert_eq!(GuestExit::decode(9, &[1]), None);
        assert_eq!(GuestExit::decode(10, &[1, 2]), None);
    }

    #[test]
    fn reply_round_trip() {
        for r in [
            ExitReply {
                advance: false,
                write: None,
            },
            ExitReply {
                advance: true,
                write: None,
            },
            ExitReply {
                advance: false,
                write: Some(0),
            },
            ExitReply {
                advance: true,
                write: Some(u64::MAX),
            },
        ] {
            assert_eq!(ExitReply::decode(&r.encode()), Some(r));
        }
        assert_eq!(ExitReply::decode(&[0, 1]), None);
        assert_eq!(ExitReply::decode(&[4, 0]), None);
        assert_eq!(ExitReply::decode(&[3]), None);
    }
}
