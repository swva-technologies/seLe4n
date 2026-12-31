/-
seLe4n  - A Lean Microkernel
Copyright (C) 2026  Adam Hall
This program comes with ABSOLUTELY NO WARRANTY.
This is free software, and you are welcome to redistribute it
under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Prelude

/-!
# The narrow-literal gate's planted witnesses

Each `…Wrapped` declaration holds one numeral its type cannot hold, in one of
the shapes the gate reads; each `…Fits` declaration holds the largest numeral
that type can hold.  The gate (`tests/NarrowLiteralGate.lean`) fails unless it
reports every `…Wrapped` witness and no `…Fits` one.  They are `noncomputable`:
the gate reads their elaborated terms, and nothing runs them.
-/

namespace SeLe4n.Testing.NarrowLiteralWitnesses

/-- A 32-bit word written with a 33-bit numeral: it reads `0`. -/
noncomputable def word32Wrapped : UInt32 := 0x1_0000_0000

/-- The largest 32-bit word. -/
noncomputable def word32Fits : UInt32 := 0xFFFF_FFFF

/-- A comparison written for a 64-bit word against a 32-bit one: it compares
with `0xFFFF_FFFF`. -/
noncomputable def comparisonWrapped (w : UInt32) : Bool := w == 0xFFFF_FFFF_FFFF_FFFF

/-- A byte written with a 9-bit numeral. -/
noncomputable def byteWrapped : UInt8 := 256

/-- A 64-bit word written past 64 bits. -/
noncomputable def word64Wrapped : UInt64 := 0x1_0000_0000_0000_0000

/-- The largest 64-bit word. -/
noncomputable def word64Fits : UInt64 := 0xFFFF_FFFF_FFFF_FFFF

/-- A `Fin` numeral past its size. -/
noncomputable def finWrapped : Fin 4 := 7

/-- An object id built from a numeral past 32 bits: it is the reserved id. -/
noncomputable def objIdWrapped : SeLe4n.ObjId := SeLe4n.ObjId.ofNat 0x1_0000_0000

/-- The largest object id. -/
noncomputable def objIdFits : SeLe4n.ObjId := SeLe4n.ObjId.ofNat 0xFFFF_FFFF

/-- A thread id built from a numeral past 32 bits. -/
noncomputable def threadIdWrapped : SeLe4n.ThreadId := SeLe4n.ThreadId.ofNat 0x1_0000_0001

/-- A word's own `ofNat` given a numeral past its width. -/
noncomputable def ofNatWrapped : UInt16 := UInt16.ofNat 0x1_0000

/-- A domain id past the number of domains (`Fin numDomains`). -/
noncomputable def domainWrapped : SeLe4n.DomainId := ⟨Fin.ofNat SeLe4n.numDomains 1000⟩

end SeLe4n.Testing.NarrowLiteralWitnesses
