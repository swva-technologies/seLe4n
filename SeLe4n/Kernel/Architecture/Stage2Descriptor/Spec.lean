-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.PageTable

/-!
# The stage-2 translation descriptor (WS-VZ VZ3.1)

The descriptor of the second translation stage, the one a guest's physical
addresses pass through, in the VMSAv8-64 long-descriptor format with the
4 KiB granule (Arm ARM DDI 0487, D8.3 and D8.6.5), and its encoding to and
from the 64-bit word the hardware reads.  It sits beside the native
descriptor (`PageTableDescriptor`): the type bits, the output address field
and the shareability field are the same, and they are read through the same
masks and encoders; what differs is the attribute half.

- `S2AP[1:0]` (bits 7:6) grants a guest read and write separately, with no
  EL0/EL1 split: the guest's own stage 1 makes that split.
- `MemAttr[3:0]` (bits 5:2) states the memory type directly, as
  `HCR_EL2.FWB = 0` reads it, instead of indexing `MAIR`.
- `XN` is bit 54; bit 53 (`XN[0]` under FEAT_XNX) stays 0, so execute-never
  applies at both of the guest's levels.
- Bit 11 is 0: stage 2 has no not-global bit.

Block descriptors (bits 1:0 = `0b01`, at levels 1 and 2) are modelled here
too, so that the decoder is faithful to every word the hardware accepts; the
2 MiB frames that use them arrive with VZ5.17 and VZ5.18.

Specification only: every definition is `noncomputable`, so nothing here
is compiled into the kernel image until a later row (VZ3.14) gives the
encoder a fast form joined to it by a proved equality.
-/

namespace SeLe4n.Kernel.Architecture.Stage2

open SeLe4n
open SeLe4n.Kernel.Architecture

/-- A guest's access to a stage-2 mapping, `S2AP[1:0]` (Arm ARM D8.4.2). -/
inductive Stage2Access where
  /-- `0b00`: no access. -/
  | none
  /-- `0b01`: read only. -/
  | readOnly
  /-- `0b10`: write only. -/
  | writeOnly
  /-- `0b11`: read and write. -/
  | readWrite

/-- The cacheability of one level, inner or outer, of Normal memory in a
stage-2 `MemAttr` field (Arm ARM D8.6.5, `FWB = 0`). -/
inductive Stage2Cacheability where
  /-- `0b01`: non-cacheable. -/
  | nonCacheable
  /-- `0b10`: write-through. -/
  | writeThrough
  /-- `0b11`: write-back. -/
  | writeBack

/-- The four Device memory types a stage-2 `MemAttr` field names, with its
outer half `0b00` (Arm ARM D8.6.5). -/
inductive Stage2DeviceType where
  /-- `0b00`: Device-nGnRnE. -/
  | nGnRnE
  /-- `0b01`: Device-nGnRE. -/
  | nGnRE
  /-- `0b10`: Device-nGRE. -/
  | nGRE
  /-- `0b11`: Device-GRE. -/
  | gRE

/-- The memory type a stage-2 mapping states (`MemAttr[3:0]`). -/
inductive Stage2MemoryType where
  /-- Device memory of the given type. -/
  | device (type : Stage2DeviceType)
  /-- Normal memory with the given outer and inner cacheability. -/
  | normal (outer inner : Stage2Cacheability)

/-- The attribute fields of a stage-2 block or page descriptor. -/
structure Stage2Attributes where
  /-- `MemAttr[3:0]`, bits 5:2. -/
  memType    : Stage2MemoryType
  /-- `S2AP[1:0]`, bits 7:6. -/
  access     : Stage2Access
  /-- `SH[1:0]`, bits 9:8, encoded as the native descriptor's. -/
  sh         : Shareability
  /-- The access flag, bit 10. -/
  af         : Bool
  /-- Execute-never, bit 54. -/
  xn         : Bool
  /-- The contiguous hint, bit 52. -/
  contiguous : Bool

/-- A stage-2 descriptor (Arm ARM D8.3): the same four shapes as the native
`PageTableDescriptor`, with stage-2 attributes. -/
inductive Stage2Descriptor where
  /-- Bit 0 clear: no translation (a stage-2 fault). -/
  | invalid
  /-- Bits 1:0 = `0b01` at level 1 or 2: a 1 GiB or 2 MiB block. -/
  | block (outputAddr : PAddr) (attrs : Stage2Attributes)
  /-- Bits 1:0 = `0b11` at level 1 or 2: the next level's table. -/
  | table (nextTableAddr : PAddr)
  /-- Bits 1:0 = `0b11` at level 3: a 4 KiB page. -/
  | page (outputAddr : PAddr) (attrs : Stage2Attributes)

/-- `S2AP[1:0]`'s two-bit value. -/
noncomputable def encodeStage2Access : Stage2Access → UInt64
  | .none => 0
  | .readOnly => 1
  | .writeOnly => 2
  | .readWrite => 3

/-- One level's two cacheability bits. -/
noncomputable def encodeStage2Cacheability : Stage2Cacheability → UInt64
  | .nonCacheable => 1
  | .writeThrough => 2
  | .writeBack => 3

/-- A Device type's two bits, the low half of `MemAttr` under an outer half
of `0b00`. -/
noncomputable def encodeStage2DeviceType : Stage2DeviceType → UInt64
  | .nGnRnE => 0
  | .nGnRE => 1
  | .nGRE => 2
  | .gRE => 3

/-- `MemAttr[3:0]`'s four-bit value: outer half in bits 3:2, inner half (or
the Device type) in bits 1:0. -/
noncomputable def encodeStage2MemoryType : Stage2MemoryType → UInt64
  | .device t => encodeStage2DeviceType t
  | .normal o i => (encodeStage2Cacheability o <<< 2) ||| encodeStage2Cacheability i

/-- The attribute bits of a stage-2 block or page descriptor, every field at
its position. -/
noncomputable def encodeStage2Attributes (a : Stage2Attributes) : UInt64 :=
  (encodeStage2MemoryType a.memType <<< 2)
  ||| (encodeStage2Access a.access <<< 6)
  ||| (encodeShareability a.sh <<< 8)
  ||| (if a.af then (1 : UInt64) <<< 10 else 0)
  ||| (if a.contiguous then (1 : UInt64) <<< 52 else 0)
  ||| (if a.xn then (1 : UInt64) <<< 54 else 0)

/-- Every bit a stage-2 attribute field occupies: bits 10:2, 52 and 54. -/
noncomputable def stage2AttributeMask : UInt64 := 0x00500000000007FC

/-- Encode a stage-2 descriptor to the word the hardware reads.  The address
fields use the native masks (`outputAddrMask`, `tableAddrMask`, bits 47:12). -/
noncomputable def stage2DescriptorToUInt64 : Stage2Descriptor → UInt64
  | .invalid => 0
  | .table next => (next.word &&& tableAddrMask) ||| 0b11
  | .block out a => (out.word &&& outputAddrMask) ||| encodeStage2Attributes a ||| 0b01
  | .page out a => (out.word &&& outputAddrMask) ||| encodeStage2Attributes a ||| 0b11

/-- `S2AP` from its two bits. -/
noncomputable def decodeStage2Access (bits : UInt64) : Stage2Access :=
  match bits.toNat with
  | 1 => .readOnly
  | 2 => .writeOnly
  | 3 => .readWrite
  | _ => .none

/-- One level's cacheability from its two bits; `0b00` is not a Normal
cacheability and reads as `none`. -/
noncomputable def decodeStage2Cacheability (bits : UInt64) : Option Stage2Cacheability :=
  match bits.toNat with
  | 1 => some .nonCacheable
  | 2 => some .writeThrough
  | 3 => some .writeBack
  | _ => none

/-- A Device type from its two bits. -/
noncomputable def decodeStage2DeviceType (bits : UInt64) : Stage2DeviceType :=
  match bits.toNat with
  | 1 => .nGnRE
  | 2 => .nGRE
  | 3 => .gRE
  | _ => .nGnRnE

/-- `MemAttr` from its four bits.  An outer half of `0b00` is Device memory.
A Normal outer half with an inner half of `0b00` is reserved (Arm ARM D8.6.5),
and reads as Device-nGnRnE, the most restrictive type, so the decoder is
total and never grants more than the word could mean. -/
noncomputable def decodeStage2MemoryType (bits : UInt64) : Stage2MemoryType :=
  match decodeStage2Cacheability ((bits >>> 2) &&& 0x3),
        decodeStage2Cacheability (bits &&& 0x3) with
  | some o, some i => .normal o i
  | some _, none => .device .nGnRnE
  | none, _ => .device (decodeStage2DeviceType (bits &&& 0x3))

/-- The attribute fields of a word that holds only attribute bits. -/
noncomputable def decodeStage2AttributeBits (raw : UInt64) : Stage2Attributes :=
  { memType    := decodeStage2MemoryType ((raw >>> 2) &&& 0xF)
    access     := decodeStage2Access ((raw >>> 6) &&& 0x3)
    sh         := decodeShareability ((raw >>> 8) &&& 0x3)
    af         := ((raw >>> 10) &&& 0x1) == 1
    contiguous := ((raw >>> 52) &&& 0x1) == 1
    xn         := ((raw >>> 54) &&& 0x1) == 1 }

/-- The attribute fields of a descriptor word: it reads the attribute bits
alone, so an address, a type field or a bit outside every attribute field
never changes them. -/
noncomputable def decodeStage2Attributes (raw : UInt64) : Stage2Attributes :=
  decodeStage2AttributeBits (raw &&& stage2AttributeMask)

/-- Decode the word at a level of a stage-2 walk.  Bit 0 clear is a fault;
`0b01` is a block at level 1 or 2 (at level 0 and level 3 the 4 KiB granule
has no block, and it reads as a fault, Arm ARM D8.3.1); `0b11` is a table
above level 3 and a page at level 3.  A block's address is read from bits
47:12 like a page's; the bits below a block's size are RES0, and VZ5.18
states what a block's alignment requires. -/
noncomputable def uint64ToStage2Descriptor (raw : UInt64) (level : PageTableLevel) :
    Stage2Descriptor :=
  let typeBits := raw &&& 0b11
  if typeBits == 0 || typeBits == 0b10 then .invalid
  else if typeBits == 0b01 then
    match level with
    | .l1 | .l2 => .block (PAddr.ofNat (raw &&& outputAddrMask).toNat) (decodeStage2Attributes raw)
    | _ => .invalid
  else
    match level with
    | .l3 => .page (PAddr.ofNat (raw &&& outputAddrMask).toNat) (decodeStage2Attributes raw)
    | _ => .table (PAddr.ofNat (raw &&& tableAddrMask).toNat)

end SeLe4n.Kernel.Architecture.Stage2
