/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.Architecture.RegisterDecode
import SeLe4n.Kernel.Architecture.SyscallReturn

/-!
# A message read in the sender's registers

WS-ZA ZA4.7.  A send, call or reply whose words all sit in registers carries
the body `regMessageBody`: the layout's message registers, read and cut to the
declared length.  Its length (`regMessageBody_size`), each word
(`regMessageBody_word`) and the frame it delivers
(`returnFrameOfMessage_regMessageBody`) are read straight from the register
file, so a delivery that needs only those builds no array.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- The layout's message registers, read. -/
@[inline] def regMessageRegs (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile) :
    Array SeLe4n.RegValue :=
  layout.msgRegs.map (SeLe4n.readReg rf)

/-- The body of a register-routed message: the layout's message registers,
read and cut to the declared length (`extractMessageRegisters`,
`regMessageBody_eq_extract`).  It takes the message info's length field, the
only one it reads. -/
@[inline] def regMessageBody (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) : Array SeLe4n.RegValue :=
  (regMessageRegs layout rf).extract 0
    (min len (min maxMessageRegisters (regMessageRegs layout rf).size))

theorem regMessageBody_eq_extract (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (mi : MessageInfo) :
    regMessageBody layout rf mi.length =
      RegisterDecode.extractMessageRegisters (regMessageRegs layout rf) mi := rfl

/-- The body's length, from the declared length and the layout alone.  It takes
the message info's length field rather than the record, so a path that needs
only the length never holds the record. -/
@[inline] def regMessageLength (layout : SeLe4n.SyscallRegisterLayout) (len : Nat) : Nat :=
  min len (min maxMessageRegisters layout.msgRegs.size)

/-- A general-purpose register's word, `x31` and beyond reading `0`
(`RegisterFile.gpr` without the round trip through `Nat`). -/
@[inline] def regWord (rf : SeLe4n.RegisterFile) (r : SeLe4n.RegName) : UInt64 :=
  if r.val < 31 then rf.word r.val else 0

/-- Word `i` of the body, `0` past its length.  Out of line: it returns a bare
machine word, so a frame built from such words is built after every branch, not
at a join of them. -/
@[noinline] def regMessageWord (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (i : Nat) : UInt64 :=
  if h : i < regMessageLength layout len then
    regWord rf (layout.msgRegs[i]'(Nat.lt_of_lt_of_le h
      (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))))
  else 0

/-- Word `j` of the layout's message registers, `0` past them: the word
`regMessageRegs` holds there, read straight from the register file.  Out of
line, as `regMessageWord`. -/
@[noinline] def regLayoutWord (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (j : Nat) : UInt64 :=
  if h : j < layout.msgRegs.size then regWord rf (layout.msgRegs[j]'h) else 0

/-- Within the body, its word is the layout's. -/
theorem regMessageWord_eq_regLayoutWord (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len j : Nat) (h : j < regMessageLength layout len) :
    regMessageWord layout rf len j = regLayoutWord layout rf j := by
  have hj : j < layout.msgRegs.size := by unfold regMessageLength at h; omega
  unfold regMessageWord regLayoutWord
  rw [dite_eq_left h, dite_eq_left hj]

/-- The layout's message registers, read, hold its words. -/
theorem regMessageRegs_word (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (j : Nat) :
    (((regMessageRegs layout rf)[j]?).map SeLe4n.RegValue.word).getD 0 =
      regLayoutWord layout rf j := by
  unfold regLayoutWord
  split
  · next h =>
    have hs : j < (regMessageRegs layout rf).size := by
      simp only [regMessageRegs, Array.size_map]; exact h
    rw [Array.getElem?_eq_getElem hs]
    simp only [regMessageRegs, Array.getElem_map, Option.map_some, Option.getD_some,
      SeLe4n.readReg, SeLe4n.RegisterFile.gpr, regWord]
    split <;> simp
  · next h =>
    have hs : (regMessageRegs layout rf).size ≤ j := by
      simp only [regMessageRegs, Array.size_map]; omega
    rw [Array.getElem?_eq_none hs]
    rfl

theorem regMessageBody_size (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) : (regMessageBody layout rf len).size = regMessageLength layout len := by
  simp only [regMessageBody, regMessageRegs, regMessageLength,
    Array.size_extract, Array.size_map]
  omega

theorem regMessageBody_word (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (i : Nat) :
    (((regMessageBody layout rf len)[i]?).map SeLe4n.RegValue.word).getD 0 =
      regMessageWord layout rf len i := by
  unfold regMessageWord
  split
  · next h =>
    have hs : i < (regMessageBody layout rf len).size := by
      rw [regMessageBody_size]; exact h
    rw [Array.getElem?_eq_getElem hs]
    simp only [regMessageBody, regMessageRegs, Array.getElem_extract,
      Nat.zero_add, Array.getElem_map, Option.map_some, Option.getD_some, SeLe4n.readReg,
      SeLe4n.RegisterFile.gpr, regWord]
    split <;> simp
  · next h =>
    have hs : (regMessageBody layout rf len).size ≤ i := by
      rw [regMessageBody_size]; omega
    rw [Array.getElem?_eq_none hs]
    rfl

/-- The badge word a frame carries, `0` for none.  Out of line, as
`regMessageWord`. -/
@[noinline] def badgeWordOrZero (badge : Option SeLe4n.Badge) : UInt64 :=
  (badge.map SeLe4n.Badge.word).getD 0

/-- `badgeWordOrZero` of the badge a word and flag stand for, read from the two
(`badgeWordOrZero_opt`), so no `Option` is built. -/
@[inline] def badgeWordIf (w : SeLe4n.Badge) (b : Bool) : UInt64 := if b then w.word else 0

theorem badgeWordOrZero_opt (w : SeLe4n.Badge) (b : Bool) :
    badgeWordOrZero (SeLe4n.Badge.opt w b) = badgeWordIf w b := by
  cases b <;> rfl

/-- The message-info word a frame of a register-routed message carries.  Out of
line, as `regMessageWord`. -/
@[noinline] def regMessageInfoWord (layout : SeLe4n.SyscallRegisterLayout) (len : Nat) :
    UInt64 :=
  (({ length := min (min (regMessageLength layout len) 4) maxMessageRegisters
      extraCaps := 0 % 4
      label := min 0 (errorLabelBase - 1)
      capsUnwrapped := 0 / 4 % 8 } : MessageInfo).encode).toUInt64

/-- The frame a register-routed message of at most four words delivers:
`returnFrameOfMessage` of its body (`returnFrameOfMessage_regMessageBody`), each
word read from the register file. -/
@[inline] def regMessageFrame (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badge : Option SeLe4n.Badge) : SyscallReturnFrame :=
  { x0 := badgeWordOrZero badge
    x1 := regMessageInfoWord layout len
    x2 := regMessageWord layout rf len 0
    x3 := regMessageWord layout rf len 1
    x4 := regMessageWord layout rf len 2
    x5 := regMessageWord layout rf len 3 }

/-- `regMessageFrame` of the badge a word and flag stand for, its badge word
read from the two (`regMessageFrameW_eq`). -/
@[inline] def regMessageFrameW (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) : SyscallReturnFrame :=
  { x0 := badgeWordIf badgeWord badged
    x1 := regMessageInfoWord layout len
    x2 := regMessageWord layout rf len 0
    x3 := regMessageWord layout rf len 1
    x4 := regMessageWord layout rf len 2
    x5 := regMessageWord layout rf len 3 }

theorem regMessageFrameW_eq (layout : SeLe4n.SyscallRegisterLayout) (rf : SeLe4n.RegisterFile)
    (len : Nat) (badgeWord : SeLe4n.Badge) (badged : Bool) :
    regMessageFrameW layout rf len badgeWord badged =
      regMessageFrame layout rf len (SeLe4n.Badge.opt badgeWord badged) := by
  simp only [regMessageFrameW, regMessageFrame, badgeWordOrZero_opt]

theorem returnFrameOfMessage_regMessageBody (layout : SeLe4n.SyscallRegisterLayout)
    (rf : SeLe4n.RegisterFile) (len : Nat) (badge : Option SeLe4n.Badge) :
    returnFrameOfMessage
        { registers := regMessageBody layout rf len, badge := badge } 0 0 =
      regMessageFrame layout rf len badge := by
  simp only [returnFrameOfMessage, returnMessageInfo, regMessageFrame, badgeWordOrZero,
    regMessageInfoWord, regMessageBody_size,
    regMessageBody_word, Nat.add_zero]

/-- The message-info word of a delivered message of `length` words carrying the
capability transfer's report `capInfo` (`returnMessageInfo`: label 0, the count
of capabilities processed in bits 7-8 and the mask of those unwrapped in bits
9-11), computed on words (`deliveredInfoWord_eq`). -/
@[inline] def deliveredInfoWord (length capInfo : UInt64) : UInt64 :=
  length ||| ((capInfo &&& 3) <<< 7) ||| (((capInfo >>> 2) &&& 7) <<< 9)

/-- `MessageInfo.encode` of a delivered message's info is `deliveredInfoWord`. -/
theorem deliveredInfoWord_eq (len c : Nat) (h : len < 128) :
    (({ length := len, extraCaps := c % 4, label := min 0 (errorLabelBase - 1),
        capsUnwrapped := c / 4 % 8 } : MessageInfo).encode).toUInt64 =
      deliveredInfoWord (UInt64.ofNat len) (UInt64.ofNat c) := by
  apply UInt64.toNat_inj.mp
  have hA : (UInt64.ofNat c &&& 3).toNat = c % 4 := by
    rw [UInt64.toNat_and, UInt64.toNat_ofNat']
    show c % 2 ^ 64 &&& 3 = c % 4
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide)]
  have hB : ((UInt64.ofNat c >>> 2) &&& 7).toNat = c / 4 % 8 := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      UInt64.reduceToNat, Nat.reduceMod]
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    rw [show (2 : Nat) ^ 64 = 4 * (8 * 2 ^ 59) by decide, Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod]
  have hmin : min 0 (errorLabelBase - 1) = 0 := Nat.zero_min _
  simp only [MessageInfo.encode, hmin, Nat.zero_shiftLeft, Nat.or_zero, deliveredInfoWord,
    UInt64.toNat_or, UInt64.toNat_shiftLeft, hA, hB, UInt64.toNat_ofNat', Nat.toUInt64_eq,
    UInt64.reduceToNat, Nat.reduceMod]
  have h1 : c % 4 < 2 ^ 2 := Nat.mod_lt _ (by decide)
  have h2 : c / 4 % 8 < 2 ^ 3 := Nat.mod_lt _ (by decide)
  have e1 : ((c % 4) <<< 7) % 2 ^ 64 = (c % 4) <<< 7 := Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega)
  have e2 : ((c / 4 % 8) <<< 9) % 2 ^ 64 = (c / 4 % 8) <<< 9 := Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega)
  have e0 : len % 2 ^ 64 = len := Nat.mod_eq_of_lt (by omega)
  have hT : (len ||| (c % 4) <<< 7 ||| (c / 4 % 8) <<< 9) < 2 ^ 64 := by
    apply Nat.or_lt_two_pow
    · apply Nat.or_lt_two_pow <;> (try rw [Nat.shiftLeft_eq]) <;> omega
    · rw [Nat.shiftLeft_eq]; omega
  rw [e0, e1, e2, Nat.mod_eq_of_lt hT]

end SeLe4n.Kernel.Architecture
