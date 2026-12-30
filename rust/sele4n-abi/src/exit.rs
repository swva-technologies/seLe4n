// SPDX-License-Identifier: MIT
//! A guest's exit messages and their reply (WS-VZ VZ2.2) — 1:1 with
//! `SeLe4n/Kernel/Hypervisor/ExitMessage/Spec.lean`.
//!
//! An exit is a fault message through the VCPU's bound thread's fault
//! endpoint: its label is the exit's tag (10 to 15, after seL4's fault tags,
//! whose 7, 8 and 9 stay reserved), its words the exit's.  A memory exit
//! carries the syndrome, the guest physical address and the named register's
//! value; an instruction exit the syndrome and that value; an `HVC #0` (14)
//! or `SMC #0` (15) the arguments `X0`-`X3` and nothing else.  No exit
//! carries a constant word, so every exit fits four message registers.  The
//! reply is a flags word (bit 0 advance the program counter, bit 1 + n write
//! `Xn`) and one word per register written; a non-call exit's reply writes at
//! most the named register (`x0`).  Types only: the kernel sends none of
//! these yet.

/// A stage-2 abort.  Lean: `ExitTag.guestMemory`.
pub const EXIT_GUEST_MEMORY: u64 = 10;
/// A trapped instruction, a call with a nonzero immediate among them.  Lean:
/// `ExitTag.guestInstruction`.
pub const EXIT_GUEST_INSTRUCTION: u64 = 11;
/// A maintenance exit.  Lean: `ExitTag.maintenance`.
pub const EXIT_MAINTENANCE: u64 = 12;
/// A private virtual-interrupt event.  Lean: `ExitTag.privateInterrupt`.
pub const EXIT_PRIVATE_INTERRUPT: u64 = 13;
/// An `HVC #0`.  Lean: `ExitTag.hypervisorCall`.
pub const EXIT_HYPERVISOR_CALL: u64 = 14;
/// An `SMC #0`.  Lean: `ExitTag.secureCall`.
pub const EXIT_SECURE_CALL: u64 = 15;

/// The most words an exit carries.
pub const EXIT_MAX_WORDS: usize = 4;

/// The most words a reply carries: the flags and four values.
pub const REPLY_MAX_WORDS: usize = 5;

/// Which call instruction trapped.  Lean: `CallKind`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CallKind {
    /// `HVC #0`.
    Hypervisor,
    /// `SMC #0`.
    Secure,
}

/// Why a guest stopped.  Lean: `GuestExit`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GuestExit {
    /// A stage-2 abort.
    Memory {
        syndrome: u64,
        guest_address: u64,
        value: u64,
    },
    /// A trapped instruction other than a call with immediate 0.
    Instruction { syndrome: u64, value: u64 },
    /// An `HVC #0` or `SMC #0` and its arguments `X0`-`X3`.
    Call { kind: CallKind, args: [u64; 4] },
    /// A maintenance exit for a virtual interrupt.
    Maintenance { intid: u64 },
    /// A private virtual-interrupt event.
    PrivateInterrupt { intid: u64 },
}

/// Whether a syndrome is a call exit's: exception class `0x16` (`HVC64`) or
/// `0x17` (`SMC64`), immediate 0.  Lean: `isCallSyndrome`.
pub const fn is_call_syndrome(syndrome: u64) -> bool {
    let ec = (syndrome >> 26) & 0x3F;
    (ec == 0x16 || ec == 0x17) && syndrome & 0xFFFF == 0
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
            _ => true,
        }
    }

    /// Whether the exit is a call's, whose reply may write `X0`-`X3`.  Lean:
    /// `GuestExit.isCall`.
    pub const fn is_call(self) -> bool {
        matches!(self, Self::Call { .. })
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
                words: [syndrome, guest_address, value, 0],
            },
            Self::Instruction { syndrome, value } => ExitMessage {
                tag: EXIT_GUEST_INSTRUCTION,
                len: 2,
                words: [syndrome, value, 0, 0],
            },
            Self::Call { kind, args } => ExitMessage {
                tag: match kind {
                    CallKind::Hypervisor => EXIT_HYPERVISOR_CALL,
                    CallKind::Secure => EXIT_SECURE_CALL,
                },
                len: 4,
                words: args,
            },
            Self::Maintenance { intid } => ExitMessage {
                tag: EXIT_MAINTENANCE,
                len: 1,
                words: [intid, 0, 0, 0],
            },
            Self::PrivateInterrupt { intid } => ExitMessage {
                tag: EXIT_PRIVATE_INTERRUPT,
                len: 1,
                words: [intid, 0, 0, 0],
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
            (EXIT_GUEST_INSTRUCTION, &[syndrome, value]) if !is_call_syndrome(syndrome) => {
                Some(Self::Instruction { syndrome, value })
            }
            (EXIT_MAINTENANCE, &[intid]) => Some(Self::Maintenance { intid }),
            (EXIT_PRIVATE_INTERRUPT, &[intid]) => Some(Self::PrivateInterrupt { intid }),
            (EXIT_HYPERVISOR_CALL, &[a0, a1, a2, a3]) => Some(Self::Call {
                kind: CallKind::Hypervisor,
                args: [a0, a1, a2, a3],
            }),
            (EXIT_SECURE_CALL, &[a0, a1, a2, a3]) => Some(Self::Call {
                kind: CallKind::Secure,
                args: [a0, a1, a2, a3],
            }),
            _ => None,
        }
    }
}

/// The monitor's answer to an exit.  Lean: `ExitReply`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExitReply {
    /// Advance the program counter by one instruction.
    pub advance: bool,
    /// The values written to `X0`-`X3`; for a non-call exit, `x[0]` is the
    /// named register and nothing else is written.
    pub x: [Option<u64>; 4],
}

/// The words of an encoded reply.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ReplyWords {
    /// How many of `words` the reply carries.
    pub len: usize,
    /// The flags word, then each value written.
    pub words: [u64; REPLY_MAX_WORDS],
}

impl ReplyWords {
    /// The words the reply carries.
    pub fn words(&self) -> &[u64] {
        &self.words[..self.len]
    }
}

impl ExitReply {
    /// Whether the exit admits the reply: a call's writes any of `X0`-`X3`,
    /// any other exit's at most the named register.  Lean:
    /// `ExitReply.admissibleFor`.
    pub const fn admissible_for(self, exit: GuestExit) -> bool {
        exit.is_call() || (self.x[1].is_none() && self.x[2].is_none() && self.x[3].is_none())
    }

    /// The reply's words.  Lean: `ExitReply.encode`.
    pub const fn encode(self) -> ReplyWords {
        let mut words = [0u64; REPLY_MAX_WORDS];
        let mut flags = self.advance as u64;
        let mut len = 1;
        let mut n = 0;
        while n < 4 {
            if let Some(v) = self.x[n] {
                flags |= 1 << (n + 1);
                words[len] = v;
                len += 1;
            }
            n += 1;
        }
        words[0] = flags;
        ReplyWords { len, words }
    }

    /// The reply words name; `None` for a flag past bit 4, too few values or
    /// a word left over.  Lean: `ExitReply.decode`.
    pub fn decode(words: &[u64]) -> Option<Self> {
        let (&flags, mut rest) = words.split_first()?;
        if flags >= 32 {
            return None;
        }
        let mut x = [None; 4];
        for (n, slot) in x.iter_mut().enumerate() {
            if flags & (1 << (n + 1)) != 0 {
                let (&v, tail) = rest.split_first()?;
                *slot = Some(v);
                rest = tail;
            }
        }
        if !rest.is_empty() {
            return None;
        }
        Some(Self {
            advance: flags & 1 != 0,
            x,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const HVC: u64 = 0x16 << 26;
    const DABT: u64 = (0x24 << 26) | 0x0100_0000;

    fn samples() -> [GuestExit; 7] {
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
            GuestExit::Instruction {
                syndrome: HVC | 1,
                value: 0,
            },
            GuestExit::Call {
                kind: CallKind::Hypervisor,
                args: [0x8400_0000, 1, 2, 3],
            },
            GuestExit::Call {
                kind: CallKind::Secure,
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
            assert!(m.len <= EXIT_MAX_WORDS);
            assert_eq!(GuestExit::decode(m.tag, m.words()), Some(e));
        }
    }

    #[test]
    fn decode_refuses_what_no_exit_encodes() {
        assert_eq!(GuestExit::decode(11, &[HVC, 5]), None);
        assert_eq!(GuestExit::decode(11, &[0x18 << 26, 0, 5]), None);
        assert_eq!(GuestExit::decode(14, &[1, 2, 3]), None);
        assert_eq!(GuestExit::decode(9, &[1]), None);
        assert_eq!(GuestExit::decode(10, &[1, 2]), None);
        assert_eq!(GuestExit::decode(16, &[1]), None);
    }

    #[test]
    fn reply_round_trip() {
        for flags in 0u64..32 {
            let mut x = [None; 4];
            for (n, slot) in x.iter_mut().enumerate() {
                if flags & (1 << (n + 1)) != 0 {
                    *slot = Some(n as u64 + 100);
                }
            }
            let r = ExitReply {
                advance: flags & 1 != 0,
                x,
            };
            let w = r.encode();
            assert_eq!(w.words[0], flags);
            assert_eq!(ExitReply::decode(w.words()), Some(r));
        }
        assert_eq!(ExitReply::decode(&[0, 1]), None);
        assert_eq!(ExitReply::decode(&[32]), None);
        assert_eq!(ExitReply::decode(&[2]), None);
        assert_eq!(ExitReply::decode(&[]), None);
    }

    #[test]
    fn non_call_replies_write_one_register() {
        let mem = samples()[0];
        let call = samples()[3];
        let wide = ExitReply {
            advance: true,
            x: [Some(1), Some(2), None, None],
        };
        assert!(!wide.admissible_for(mem));
        assert!(wide.admissible_for(call));
    }
}
