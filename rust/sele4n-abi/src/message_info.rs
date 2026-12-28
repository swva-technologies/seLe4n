// SPDX-License-Identifier: MIT
//! MessageInfo bitfield — matches `SeLe4n.Model.MessageInfo` encoding.
//!
//! Lean source: `SeLe4n/Model/Object/Types.lean` lines 717–860.
//!
//! Bit layout (seL4's `seL4_MessageInfo_t`):
//! - bits 0–6:   length (7 bits, max 120)
//! - bits 7–8:   extraCaps (2 bits, max 3)
//! - bits 9–11:  capsUnwrapped (3 bits, set by the kernel on delivery)
//! - bits 12–63: label (52 bits, user-defined)

use sele4n_types::KernelError;

/// Maximum message length in registers (seL4_MsgMaxLength).
pub const MAX_MSG_LENGTH: u64 = 120;

/// Maximum extra capabilities per message (seL4_MsgMaxExtraCaps).
pub const MAX_EXTRA_CAPS: u64 = 3;

/// Maximum label value: 2^52 - 1 (52 bits), seL4's 64-bit
/// `seL4_MessageInfo_t` label field, bits 12-63 (Lean: `MessageInfo.maxLabel`).
pub const MAX_LABEL: u64 = (1u64 << 52) - 1;

// W6-G (LOW-1): compile-time pins on the three bounds' values.  They do NOT read
// the Lean model, so on their own they cannot notice a Lean-side change: what
// ties these constants — and the encoder's field layout — to
// `SeLe4n/Model/Object/Types.lean` is WS-BP BP0.3's shared table
// `tests/fixtures/abi_layout.expected`, which the Lean suite emits and
// `tests/conformance.rs::abi_layout_matches_the_lean_table` renders from this
// crate and compares byte for byte.
const _: () = {
    assert!(
        MAX_LABEL == 4_503_599_627_370_495,
        "MAX_LABEL must be 2^52 - 1 (Lean: maxLabel)"
    );
    assert!(
        MAX_MSG_LENGTH == 120,
        "MAX_MSG_LENGTH must be 120 (Lean: maxMessageRegisters)"
    );
    assert!(
        MAX_EXTRA_CAPS == 3,
        "MAX_EXTRA_CAPS must be 3 (Lean: maxExtraCaps)"
    );
};

/// Field masks and shifts of the word (seL4's `seL4_MessageInfo_t`).
const LENGTH_MASK: u64 = 0x7F;
const EXTRA_CAPS_SHIFT: u32 = 7;
const EXTRA_CAPS_MASK: u64 = 0x3;
const CAPS_UNWRAPPED_SHIFT: u32 = 9;
const CAPS_UNWRAPPED_MASK: u64 = 0x7;
const LABEL_SHIFT: u32 = 12;

/// A message-info word, `seL4_MessageInfo_t`.
///
/// **It is the encoded word itself**, as seL4's `seL4_MessageInfo_t` is: the
/// value that travels in `x1` is the value held, so encoding is the identity
/// and every accessor is a shift and a mask.  It was a four-field struct (16
/// bytes, three of them padding) re-packed on every trap, and its `encode`
/// returned a `Result` for a label the constructors had already bounded: an
/// error path no input could reach, carried by every wrapper.
///
/// The only ways in are validated: [`MessageInfo::new`] and
/// [`MessageInfo::new_const`] bound every field, and [`MessageInfo::decode`]
/// refuses a word whose length exceeds [`MAX_MSG_LENGTH`].  A word's
/// `extraCaps` field is two bits and its label 52, so those bounds hold of
/// every word and need no check.  A held value therefore always satisfies
/// `length ≤ 120`, `extraCaps ≤ 3` and `label ≤ 2^52 - 1`.
///
/// Lean: `SeLe4n.Model.MessageInfo` (Types.lean:717)
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct MessageInfo(u64);

impl core::fmt::Debug for MessageInfo {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("MessageInfo")
            .field("length", &self.length())
            .field("extra_caps", &self.extra_caps())
            .field("caps_unwrapped", &self.caps_unwrapped())
            .field("label", &self.label())
            .finish()
    }
}

impl MessageInfo {
    /// Create a new MessageInfo with bounds checking.
    ///
    /// Returns `InvalidMessageInfo` if length > 120, extraCaps > 3,
    /// or label >= 2^52.
    #[inline]
    pub const fn new(length: u8, extra_caps: u8, label: u64) -> Result<Self, KernelError> {
        if length as u64 > MAX_MSG_LENGTH || extra_caps as u64 > MAX_EXTRA_CAPS || label > MAX_LABEL
        {
            Err(KernelError::InvalidMessageInfo)
        } else {
            Ok(Self::pack(length, extra_caps, label))
        }
    }

    /// V1-D (M-RS-2): Infallible constructor for compile-time-known-valid
    /// arguments. Panics at compile time (const eval) if bounds are violated,
    /// but this can never happen for valid constant arguments.
    pub const fn new_const(length: u8, extra_caps: u8, label: u64) -> Self {
        assert!(
            length as u64 <= MAX_MSG_LENGTH,
            "length exceeds MAX_MSG_LENGTH"
        );
        assert!(
            extra_caps as u64 <= MAX_EXTRA_CAPS,
            "extra_caps exceeds MAX_EXTRA_CAPS"
        );
        assert!(label <= MAX_LABEL, "label exceeds MAX_LABEL");
        Self::pack(length, extra_caps, label)
    }

    /// The word of in-range fields, `capsUnwrapped` zero (a sender's value is
    /// ignored by the kernel).  Private: callers bound the fields first.
    #[inline(always)]
    const fn pack(length: u8, extra_caps: u8, label: u64) -> Self {
        Self((length as u64) | ((extra_caps as u64) << EXTRA_CAPS_SHIFT) | (label << LABEL_SHIFT))
    }

    /// This word with its label replaced by `label`, which must be at most
    /// [`MAX_LABEL`]; the length and extra-capability count are kept and
    /// `capsUnwrapped` is cleared, as [`MessageInfo::new`] would build it.
    /// Private: the encoder calls it with the operation's own invocation
    /// label, which `encode::INVOCATION_LABELS_FIT` checks fits.
    #[inline(always)]
    pub(crate) const fn with_label(self, label: u64) -> Self {
        Self(
            (self.0 & (LENGTH_MASK | (EXTRA_CAPS_MASK << EXTRA_CAPS_SHIFT)))
                | (label << LABEL_SHIFT),
        )
    }

    /// Number of message registers (0..=120).
    #[inline]
    pub const fn length(&self) -> u8 {
        (self.0 & LENGTH_MASK) as u8
    }

    /// Number of extra capability addresses (0..=3).
    #[inline]
    pub const fn extra_caps(&self) -> u8 {
        ((self.0 >> EXTRA_CAPS_SHIFT) & EXTRA_CAPS_MASK) as u8
    }

    /// User-defined label (0..=2^52-1; seL4's 52-bit field).
    #[inline]
    pub const fn label(&self) -> u64 {
        self.0 >> LABEL_SHIFT
    }

    /// Which extra capabilities a delivery unwrapped to their badge (bit `i`
    /// for capability `i`); the badge is in the receiver's IPC buffer's
    /// `caps_or_badges[i]`.
    #[inline]
    pub const fn caps_unwrapped(&self) -> u8 {
        ((self.0 >> CAPS_UNWRAPPED_SHIFT) & CAPS_UNWRAPPED_MASK) as u8
    }

    /// The 64-bit register word.  Infallible: the value *is* the word.
    ///
    /// ## Bit layout (U3-H / U-L10)
    ///
    /// ```text
    /// 63                                12 11  9  8  7  6                  0
    /// ┌───────────────────────────────────┬─────┬────┬────────────────────┐
    /// │          label (52 bits)          │ cu  │ ec │  length (7 bits)   │
    /// └───────────────────────────────────┴─────┴────┴────────────────────┘
    ///              bits 12–63: label      9–11   7–8   bits 0–6: length
    ///                                     caps_unwrapped, extra_caps
    /// ```
    ///
    /// Lean: `MessageInfo.encode` (Types.lean:737)
    #[inline(always)]
    pub const fn encode(self) -> u64 {
        self.0
    }

    /// Decode a raw 64-bit word into MessageInfo.
    ///
    /// Returns `InvalidMessageInfo` if length > 120.  Every word's
    /// `extraCaps` (two bits) and label (52 bits) are in range, so the length
    /// is the one field to check.
    ///
    /// Lean: `MessageInfo.decode` (Types.lean:742)
    #[inline(always)]
    pub const fn decode(raw: u64) -> Result<Self, KernelError> {
        if raw & LENGTH_MASK <= MAX_MSG_LENGTH {
            Ok(Self(raw))
        } else {
            Err(KernelError::InvalidMessageInfo)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_decode_roundtrip() {
        let mi = MessageInfo::new(42, 2, 0x1234).unwrap();
        let encoded = mi.encode();
        let decoded = MessageInfo::decode(encoded).unwrap();
        assert_eq!(decoded, mi);
    }

    #[test]
    fn roundtrip_zero() {
        let mi = MessageInfo::new(0, 0, 0).unwrap();
        assert_eq!(MessageInfo::decode(mi.encode()).unwrap(), mi);
    }

    #[test]
    fn roundtrip_max_valid() {
        let mi = MessageInfo::new(120, 3, 0xFFFF).unwrap();
        assert_eq!(MessageInfo::decode(mi.encode()).unwrap(), mi);
    }

    #[test]
    fn decode_invalid_length() {
        // length = 127 (0x7F) > 120
        let raw: u64 = 127;
        assert_eq!(
            MessageInfo::decode(raw),
            Err(KernelError::InvalidMessageInfo)
        );
    }

    #[test]
    fn bit_layout_length() {
        let mi = MessageInfo::new(42, 0, 0).unwrap();
        assert_eq!(mi.encode(), 42);
    }

    #[test]
    fn bit_layout_extra_caps() {
        let mi = MessageInfo::new(0, 3, 0).unwrap();
        assert_eq!(mi.encode(), 3 << 7);
    }

    #[test]
    fn bit_layout_label() {
        let mi = MessageInfo::new(0, 0, 5).unwrap();
        assert_eq!(mi.encode(), 5 << 12);
    }

    #[test]
    fn caps_unwrapped_decodes_and_reencodes() {
        let raw: u64 = (0x1234 << 12) | (0b101 << 9) | (2 << 7) | 3;
        let mi = MessageInfo::decode(raw).unwrap();
        assert_eq!(mi.caps_unwrapped(), 0b101);
        assert_eq!(mi.extra_caps(), 2);
        assert_eq!(mi.label(), 0x1234);
        assert_eq!(mi.encode(), raw);
    }

    #[test]
    fn new_bounds_check() {
        assert!(MessageInfo::new(120, 3, 0).is_ok());
        assert!(MessageInfo::new(121, 0, 0).is_err());
        assert!(MessageInfo::new(0, 4, 0).is_err());
    }

    // Label bound enforcement tests (seL4's 52-bit field)
    #[test]
    fn new_rejects_oversized_label() {
        assert!(MessageInfo::new(0, 0, MAX_LABEL).is_ok());
        assert!(MessageInfo::new(0, 0, MAX_LABEL + 1).is_err());
        assert!(MessageInfo::new(0, 0, 1u64 << 52).is_err());
        assert!(MessageInfo::new(0, 0, u64::MAX).is_err());
    }

    #[test]
    fn encode_max_label_succeeds() {
        let mi = MessageInfo::new(0, 0, MAX_LABEL).unwrap();
        assert_eq!(mi.encode(), MAX_LABEL << 12);
    }

    // The label is the whole word above bit 12: every label a word carries
    // decodes, the widest included.
    #[test]
    fn decode_accepts_the_widest_label() {
        let raw: u64 = MAX_LABEL << 12;
        assert_eq!(MessageInfo::decode(raw).map(|mi| mi.label()), Ok(MAX_LABEL));
        assert_eq!(MessageInfo::decode(raw).map(|mi| mi.encode()), Ok(raw));
    }

    // U3-B: Accessor method tests
    #[test]
    fn accessor_methods() {
        let mi = MessageInfo::new(42, 2, 0x1234).unwrap();
        assert_eq!(mi.length(), 42);
        assert_eq!(mi.extra_caps(), 2);
        assert_eq!(mi.label(), 0x1234);
    }
}
