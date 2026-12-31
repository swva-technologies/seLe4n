// SPDX-License-Identifier: MIT
//! Syscall request encoding — packs typed arguments into ARM64 registers.
//!
//! Register layout (from `SeLe4n.Machine.arm64DefaultLayout`):
//! - x0: capability pointer (CPtr)
//! - x1: MessageInfo (encoded as 64-bit word)
//! - x2–x5: message registers [0..3]
//! - x6: the reply register (seL4-MCS `replyRegister`): the reply capability
//!   a `Recv`, `NBRecv` or `ReplyRecv` names
//! - x7: seL4's syscall word (`Syscall::word`, `-1` for `Call` to `-11` for
//!   `Yield`)
//!
//! An operation is not a syscall (WS-SX SX7): an invocation is a `Call` on its
//! capability with the operation's invocation label in the message-info word
//! (`OperationId::label`), and the kernel selects the operation from the
//! syscall, the capability's type and the label.  The IPC operations carry the
//! caller's own label, which the receiver reads.

use crate::MessageInfo;
#[cfg(test)]
use sele4n_types::Syscall;
use sele4n_types::{CPtr, OperationId};

/// A syscall request, ready to be encoded into registers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyscallRequest {
    /// Capability address (→ x0).
    pub cap_addr: CPtr,
    /// Message info (→ x1, encoded).
    pub msg_info: MessageInfo,
    /// Message registers (→ x2–x5). At most 4 inline registers.
    pub msg_regs: [u64; 4],
    /// The reply capability (→ x6, seL4-MCS `replyRegister`): the reply object
    /// a `Recv` / `NBRecv` links a rendezvousing caller to and a `ReplyRecv`
    /// replies through.  [`CPtr::NULL`] for every syscall that reads none.
    pub reply_cap: CPtr,
    /// The operation (→ x7 as its syscall's word, `OperationId::syscall`, and,
    /// for a labelled operation, its label in x1, `OperationId::label`).
    pub operation: OperationId,
}

/// Register array indices for the ARM64 ABI.
///
/// `arm64DefaultLayout` reads the syscall word from x7, as seL4's aarch64
/// ABI does (distinct from Linux's x8).
pub const REG_CAP_ADDR: usize = 0; // x0
pub const REG_MSG_INFO: usize = 1; // x1
pub const REG_MSG_BASE: usize = 2; // x2–x5
pub const REG_REPLY: usize = 6; // x6
pub const REG_SYSCALL_NUM: usize = 7; // x7

/// Every operation's invocation label fits seL4's 52-bit label field, so
/// putting one into a message-info word cannot fail.  Checked over every
/// operation number when this crate compiles; it is what lets
/// [`encode_syscall`] be infallible.
const INVOCATION_LABELS_FIT: () = {
    let mut n = 0;
    while n < OperationId::ENCODING_BOUND {
        if let Some(id) = OperationId::from_u64(n) {
            if let Some(label) = id.label() {
                assert!(
                    label <= crate::message_info::MAX_LABEL,
                    "an invocation label must fit seL4's 52-bit label field"
                );
            }
        }
        n += 1;
    }
};

/// Encode a typed syscall request into an 8-element register array.
///
/// Layout: `[x0, x1, x2, x3, x4, x5, x6, x7]`, index `i` is register `xi`.
///
/// The reply capability is placed at index 6 (x6) and the syscall word at
/// index 7 (x7): the word of
/// the syscall the operation is issued by (`OperationId::syscall`).  A labelled
/// operation's label replaces the message info's (`OperationId::label`); an IPC
/// operation keeps the caller's.
///
/// Infallible: a [`MessageInfo`] is always in range, and every invocation
/// label fits its field (`INVOCATION_LABELS_FIT`).  `#[inline(always)]`, so a
/// wrapper whose operation is a constant folds the label and syscall-word
/// choice away and keeps the request in registers.
#[inline(always)]
pub fn encode_syscall(req: &SyscallRequest) -> [u64; 8] {
    let () = INVOCATION_LABELS_FIT;
    let msg_info = match req.operation.label() {
        Some(label) => req.msg_info.with_label(label),
        None => req.msg_info,
    };
    [
        req.cap_addr.raw(),             // x0: CPtr
        msg_info.encode(),              // x1: MessageInfo
        req.msg_regs[0],                // x2: msg_reg[0]
        req.msg_regs[1],                // x3: msg_reg[1]
        req.msg_regs[2],                // x4: msg_reg[2]
        req.msg_regs[3],                // x5: msg_reg[3]
        req.reply_cap.raw(),            // x6: the reply register
        req.operation.syscall().word(), // x7: seL4's syscall word
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_basic() {
        let req = SyscallRequest {
            cap_addr: CPtr::from(100u64),
            msg_info: MessageInfo::new(2, 0, 0).unwrap(),
            msg_regs: [10, 20, 0, 0],
            operation: OperationId::Send,
            reply_cap: CPtr::NULL,
        };
        let regs = encode_syscall(&req);
        assert_eq!(regs[0], 100); // x0 = CPtr
        assert_eq!(regs[1], 2); // x1 = MessageInfo(length=2)
        assert_eq!(regs[2], 10); // x2 = msg_reg[0]
        assert_eq!(regs[3], 20); // x3 = msg_reg[1]
        assert_eq!(regs[7], Syscall::Send.word()); // x7 = seL4_SysSend, -5
    }

    #[test]
    fn encode_cspace_mint() {
        let req = SyscallRequest {
            cap_addr: CPtr::from(42u64),
            // destIndex, destDepth, srcIndex, srcDepth; the rights and the
            // badge are the fifth and sixth words, in the IPC buffer, and the
            // source root is extra capability 0.
            msg_info: MessageInfo::new(6, 1, 0).unwrap(),
            msg_regs: [1, 2, 3, 4],
            operation: OperationId::CSpaceMint,
            reply_cap: CPtr::NULL,
        };
        let regs = encode_syscall(&req);
        assert_eq!(regs[7], Syscall::Call.word()); // x7 = seL4_SysCall, -1
        assert_eq!(regs[1] >> 12, 22); // CNodeMint's invocation label
    }

    /// A labelled operation's word keeps the caller's length and extra-cap
    /// count and replaces the label, whatever label the caller set; an IPC
    /// operation's word is the caller's, unchanged.
    #[test]
    fn encode_label_replaces_only_the_label() {
        let caller = MessageInfo::new(5, 2, crate::message_info::MAX_LABEL).unwrap();
        let mut req = SyscallRequest {
            cap_addr: CPtr::from(1u64),
            msg_info: caller,
            msg_regs: [0; 4],
            operation: OperationId::CSpaceMint,
            reply_cap: CPtr::NULL,
        };
        let x1 = MessageInfo::decode(encode_syscall(&req)[1]).unwrap();
        assert_eq!(
            (x1.length(), x1.extra_caps(), x1.label()),
            (5, 2, OperationId::CSpaceMint.label().unwrap())
        );
        assert_eq!(x1.caps_unwrapped(), 0);
        req.operation = OperationId::Call;
        assert_eq!(encode_syscall(&req)[1], caller.encode());
    }
}
