-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.RetypePerform

/-!
# The retype window: `count` objects in one `seL4_Untyped_Retype`

WS-SX SX6.3 (D9): seL4's `Untyped_Retype` creates up to
`CONFIG_RETYPE_FAN_OUT_LIMIT` objects of one kind in one call.  Object `i` takes
the window's slot `offset + i` (`retypeChildSlot`) and, in the model, an
object id the kernel chooses (WS-SX SX53.1, D87): the `i`-th free id of the
id range the untyped's own id lies in (`windowObjId`), so the caller names no
id and the call takes seL4's six words.  The ids are read from the pools at the
state the call is handed, and the window draws them (`drawObjIds`) once its
carves are made; no carve reads the pools (`untypedRetypePerformAt_idPools`).

seL4 splits the call into `decodeUntypedInvocation`, which checks everything,
and `invokeUntyped`, which cannot fail.  The model splits it the same way:
`untypedRetypeWindowRefusal` is every check, read from the state the call is
handed, in seL4's order — every slot of the window empty, then the region
holding all `count` objects — and then the model's own checks of all `count`
ids (the range holding enough free ids, then each of them), of the object
store's capacity, of the VSpace roots' ASIDs and of the
kernel heap; `untypedRetypeWindowWrites` is the carves, one
`untypedRetypePerformAt` per object.  Each carve still reads its own admission
(`untypedRetypeAdmittedAt`) before it writes; under the store's table
invariants an admitted window admits every carve, each at a fresh id
(`untypedRetypeWindow_admitsEveryCarve`, `untypedRetypeWindowResult_steps`), so the window either refuses before
any write and returns the state it was handed, or makes all `count` objects.

Only the first carve may reset the untyped: it leaves a derivation child in the
invoked capability's slot, so every later carve starts at the capability's free
index (`retypeFreeIndex`), as seL4 lays the objects out one after another from
`alignUp(freeRef, objectSize)`.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- The window's objects
-- ============================================================================

/-- **The slot of object `i` of a window** whose first slot is `dst`: slot
`offset + i` of the same CNode, as seL4's `invokeUntyped_Retype` fills
`destSlots[i]`. -/
@[inline] def retypeChildSlot (dst : CSpaceAddr) (i : Nat) : CSpaceAddr :=
  { cnode := dst.cnode, slot := dst.slot.offset i }

@[simp] theorem retypeChildSlot_zero (dst : CSpaceAddr) : retypeChildSlot dst 0 = dst := by
  simp [retypeChildSlot]

-- ============================================================================
-- The kernel heap a window takes
-- ============================================================================

/-- **What a window of `count` objects needs of the kernel heap**,
over-approximated once for all of them: the reserve and `count` carved objects
(WS-SX SX53.2 part 4: a carved VSpace root is unassigned, so no carve inserts
an ASID; WS-UC UC6: no carve grows the object store).  It is at least what each
carve of the window asks (`CarveRequest.heapBytes`), so the heap admits every
carve of an admitted window. -/
noncomputable def CarveRequest.windowHeapBytes (req : CarveRequest) (count : Nat) : Nat :=
  retypeHeapReserveBytes + count * req.objectHeapBytes

/-- `CarveRequest.objectHeapBytes` of the words. -/
@[inline] def CarveRequest.objectHeapBytesW (k n : Nat) : Nat :=
  match k with
  | 2 => carvedVSpaceRootHeapBytes
  -- `carvedPageTableHeapBytes` (`carvedPageTableHeapBytes_eq`), as a literal
  | 3 => 13312
  | 4 => carvedTcbHeapBytes
  | 7 => carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ (min n maxCSpaceDepth)
  | 10 => carvedAsidPoolHeapBytes
  | _ => carvedObjectHeapBytes

/-- `CarveRequest.windowHeapBytes` of the words. -/
@[inline] def CarveRequest.windowHeapBytesW (k n count : Nat) : Nat :=
  retypeHeapReserveBytes + count * CarveRequest.objectHeapBytesW k n

theorem CarveRequest.windowHeapBytesW_eq (k n count : Nat)
    (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) :
    CarveRequest.windowHeapBytesW k n count =
      (CarveRequest.ofWords k n dom core).windowHeapBytes count := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

-- ============================================================================
-- Every check of the window, before any write
-- ============================================================================

/-- **The first refusal of the window's slots** `i, i + 1, …` (`k` of them) in
the CNode `dstCnode` from slot `dstSlot`: each an addressable, empty slot
(`cspaceDstRefusal`, read inlined as `untypedRetypeDstRefusal` so no slot
reference is built), as seL4's `decodeUntypedInvocation` asks `ensureEmptySlot`
of every slot before it reads the untyped (`seL4_DeleteFirst`). -/
noncomputable def retypeWindowSlotsRefusal (st : SystemState) (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) :
    Nat → Nat → Option KernelError
  | _, 0 => none
  | i, k + 1 =>
    match untypedRetypeDstRefusal ⟨dstCnode, dstSlot.offset i⟩ st with
    | .error e => some e
    | .ok () => retypeWindowSlotsRefusal st dstCnode dstSlot (i + 1) k

/-- The window's slot refusal is `cspaceDstRefusal` of each slot in turn. -/
theorem retypeWindowSlotsRefusal_eq (st : SystemState) (dst : CSpaceAddr) (i k : Nat) :
    retypeWindowSlotsRefusal st dst.cnode dst.slot i (k + 1) =
      match cspaceDstRefusal (retypeChildSlot dst i) st with
      | .error e => some e
      | .ok () => retypeWindowSlotsRefusal st dst.cnode dst.slot (i + 1) k := by
  rw [retypeWindowSlotsRefusal, untypedRetypeDstRefusal_eq]; rfl

/-- **The first of the window's object ids outside the machine's physical
address space** — the draws `windowObjId st.idPools untypedId i`, `… (i + 1)`,
… (`k` of them).  The window asks nothing else of its ids: they are the
kernel's own draws from the untyped's range, free and so held by no object,
distinct, and clear of the untyped's own id, the interrupt nodes' ids, every
child the untyped records and the sentinel, which the store's bookkeeping
carries (`SystemState.bookkeepingAgrees`: `idPoolsFresh`, `idPoolsPlaced`) and
the window's admission takes in their place
(`untypedRetypeWindowRefusal_none_frame`). -/
noncomputable def retypeWindowAddressRefusal (st : SystemState) (untypedId : SeLe4n.ObjId) :
    Nat → Nat → Option KernelError
  | _, 0 => none
  | i, k + 1 =>
    if !objectIdInAddressSpace st.machine (windowObjId st.idPools untypedId i) then
      some .addressOutOfBounds
    else retypeWindowAddressRefusal st untypedId (i + 1) k

/-- **`retypeWindowSlotsRefusal` counted in words** (WS-UC UC7): the slot `i`
and the slots left `k` are words, so the loop makes no number
(`retypeWindowSlotsRefusalW_eq`). -/
def retypeWindowSlotsRefusalW (st : SystemState) (dstCnode : SeLe4n.ObjId)
    (dstSlot : SeLe4n.Slot) (i k : UInt64) : Option KernelError :=
  if _hk : k = 0 then none
  else
    match untypedRetypeDstRefusal ⟨dstCnode, ⟨dstSlot.word + i⟩⟩ st with
    | .error e => some e
    | .ok () => retypeWindowSlotsRefusalW st dstCnode dstSlot (i + 1) (k - 1)
  termination_by k.toNat
  decreasing_by
    have hk' : ¬ k = 0 := by assumption
    have h0 : k.toNat ≠ 0 := fun h => hk' (UInt64.toNat_inj.mp (by simpa using h))
    have h1 : (1 : UInt64) ≤ k := UInt64.le_iff_toNat_le.mpr (by simp; omega)
    rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_one]
    omega

/-- A word count below `2 ^ 64` steps down as its number does. -/
private theorem toUInt64_succ_sub_one (k : Nat) (h : k + 1 < 2 ^ 64) :
    UInt64.ofNat (k + 1) - 1 = UInt64.ofNat k ∧ UInt64.ofNat (k + 1) ≠ 0 := by
  constructor
  · apply UInt64.toNat_inj.mp
    have h1 : (1 : UInt64) ≤ UInt64.ofNat (k + 1) := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, UInt64.toNat_one]; omega)
    rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_one,
      UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h0
    have := congrArg UInt64.toNat h0
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h] at this
    simp at this

/-- The word loop is the window's slot refusal, for a count below `2 ^ 64`. -/
theorem retypeWindowSlotsRefusalW_eq (st : SystemState) (dstCnode : SeLe4n.ObjId)
    (dstSlot : SeLe4n.Slot) : ∀ (k i : Nat), k < 2 ^ 64 →
    retypeWindowSlotsRefusalW st dstCnode dstSlot (UInt64.ofNat i) (UInt64.ofNat k) =
      retypeWindowSlotsRefusal st dstCnode dstSlot i k
  | 0, i, _ => by rw [retypeWindowSlotsRefusalW]; rfl
  | k + 1, i, hk => by
    obtain ⟨hs, hne⟩ := toUInt64_succ_sub_one k hk
    rw [retypeWindowSlotsRefusalW, dite_eq_right hne, retypeWindowSlotsRefusal, hs]
    have hi : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_one]
    rw [hi, ← retypeWindowSlotsRefusalW_eq st dstCnode dstSlot k (i + 1) (by omega)]
    rfl

/-- **`retypeWindowAddressRefusal` counted in words** (WS-UC UC7): the draw `i`
read at a word index (`windowObjIdW`) and the draws left `k` a word
(`retypeWindowAddressRefusalW_eq`). -/
def retypeWindowAddressRefusalW (st : SystemState) (untypedId : SeLe4n.ObjId)
    (i k : UInt64) : Option KernelError :=
  if _hk : k = 0 then none
  else if !objectIdInAddressSpace st.machine (windowObjIdW st.idPools untypedId i) then
    some .addressOutOfBounds
  else retypeWindowAddressRefusalW st untypedId (i + 1) (k - 1)
  termination_by k.toNat
  decreasing_by
    have hk' : ¬ k = 0 := by assumption
    have h0 : k.toNat ≠ 0 := fun h => hk' (UInt64.toNat_inj.mp (by simpa using h))
    have h1 : (1 : UInt64) ≤ k := UInt64.le_iff_toNat_le.mpr (by simp; omega)
    rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_one]
    omega

/-- The word loop is the window's address refusal, for draws below `2 ^ 64`. -/
theorem retypeWindowAddressRefusalW_eq (st : SystemState) (untypedId : SeLe4n.ObjId) :
    ∀ (k i : Nat), i + k < 2 ^ 64 →
    retypeWindowAddressRefusalW st untypedId (UInt64.ofNat i) (UInt64.ofNat k) =
      retypeWindowAddressRefusal st untypedId i k
  | 0, i, _ => by rw [retypeWindowAddressRefusalW]; rfl
  | k + 1, i, hk => by
    obtain ⟨hs, hne⟩ := toUInt64_succ_sub_one k (by omega)
    rw [retypeWindowAddressRefusalW, dite_eq_right hne, retypeWindowAddressRefusal, hs]
    have hi : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_one]
    have hw : windowObjIdW st.idPools untypedId (UInt64.ofNat i) = windowObjId st.idPools untypedId i := by
      rw [windowObjIdW_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hi, hw, ← retypeWindowAddressRefusalW_eq st untypedId k (i + 1) (by omega)]

/-- **The untyped the capability in `src` names**, whose id range the window's
ids are drawn from (the sentinel when it names none, which the window's
refusal answers first). -/
@[inline] def windowUntypedId (st : SystemState) (src : CSpaceAddr) : SeLe4n.ObjId :=
  match SystemState.lookupSlotCap st src with
  | some cap =>
    match cap.target with
    | .object untypedId => untypedId
    | _ => SeLe4n.ObjId.sentinel
  | none => SeLe4n.ObjId.sentinel

/-- **Every refusal of a window of `count` objects of kind `ty` and `size`
bytes**, read from the state it is handed, before any write: the invoked
capability (it must name an untyped; no right is asked of it), then seL4's checks in seL4's
order — every slot of the window empty, then the untyped (the reset's own
refusal, the region holding all `count` objects from the rounded free index,
`seL4_NotEnoughMemory`, and the device rule) — then the model's: the id range
the untyped lies in holding `count` free ids (`drawableObjIds`, its label's
quota, which also bounds the object store: no store holds more objects than
its free ids leave room for, `SystemState.idPoolsCounted`), every object id
the window draws inside the physical address space, and the kernel heap for
all of them (`heapOk`).  Both memory refusals answer the untyped's own bytes
left (`untypedMemoryLeft`, seL4's `memoryLeft`), never the kernel heap's free
bytes, which every security label shares.
`none` is an admitted window. -/
noncomputable def untypedRetypeWindowRefusalWith (st : SystemState) (src dst : CSpaceAddr)
    (ty : KernelObjectType) (size : Nat) (heapOk : Bool)
    (count : Nat) : Option KernelError :=
  match SystemState.lookupSlotCap st src with
  | none =>
    match st.getCNode? src.cnode with
    | some _ => some .invalidCapabilityZero
    | none => some .objectNotFound
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | none => some .untypedTypeMismatch
      | some ut =>
        match retypeWindowSlotsRefusal st dst.cnode dst.slot 0 count with
        | some e => some e
        | none =>
          if !retypeResetAdmitted st src untypedId then some .revocationRequired
          else
          -- The free index read once, for the check and for the bytes left.
          let idx := retypeFreeIndexWord st src utCap
          if !carveFits ty size count ut idx then
            some (.untypedRegionExhausted (untypedMemoryLeftAt ut idx))
          else if ut.isDevice && !ty.deviceBackable then some .untypedDeviceRestriction
          else if size < objectTypeAllocSize ty then some .untypedAllocSizeTooSmall
          else if drawableObjIds st.idPools untypedId < count then
            some .objectStoreCapacityExceeded
          else
            match retypeWindowAddressRefusal st untypedId 0 count with
            | some e => some e
            | none =>
              if !heapOk then
                some (.untypedRegionExhausted (untypedMemoryLeftAt ut idx))
              else none
    | _ => some .invalidCapabilityZero

/-- **`untypedRetypeWindowRefusalWith` with its loops counted in words**
(WS-UC UC7): `countW` is the count's word, which the slot and address loops
count down, and the size is its word `s` and whether it fits one (`fits`), so
no number is formed (`untypedRetypeWindowRefusalWithW_eq`). -/
@[inline] def untypedRetypeWindowRefusalWithW (st : SystemState) (src dst : CSpaceAddr)
    (ty : KernelObjectType) (fits : Bool) (s : UInt64) (heapOk : Bool)
    (count : Nat) (countW : UInt64) : Option KernelError :=
  match SystemState.lookupSlotCap st src with
  | none =>
    match st.getCNode? src.cnode with
    | some _ => some .invalidCapabilityZero
    | none => some .objectNotFound
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | none => some .untypedTypeMismatch
      | some ut =>
        match retypeWindowSlotsRefusalW st dst.cnode dst.slot 0 countW with
        | some e => some e
        | none =>
          if !retypeResetAdmitted st src untypedId then some .revocationRequired
          else
          -- The free index read once, for the check and for the bytes left.
          let idx := retypeFreeIndexWord st src utCap
          if !carveFitsWord ty fits s count ut idx then
            some (.untypedRegionExhausted (untypedMemoryLeftAt ut idx))
          else if ut.isDevice && !ty.deviceBackable then some .untypedDeviceRestriction
          else if fits && decide (s < UInt64.ofNat (objectTypeAllocSize ty)) then
            some .untypedAllocSizeTooSmall
          else if drawableObjIds st.idPools untypedId < count then
            some .objectStoreCapacityExceeded
          else
            match retypeWindowAddressRefusalW st untypedId 0 countW with
            | some e => some e
            | none =>
              if !heapOk then
                some (.untypedRegionExhausted (untypedMemoryLeftAt ut idx))
              else none
    | _ => some .invalidCapabilityZero

theorem untypedRetypeWindowRefusalWithW_eq (st : SystemState) (src dst : CSpaceAddr)
    (ty : KernelObjectType) (size : Nat) (fits : Bool) (s : UInt64) (heapOk : Bool) (count : Nat)
    (hf : fits = decide (size < 2 ^ 64)) (hs : size < 2 ^ 64 → s = UInt64.ofNat size)
    (h : count < 2 ^ 64) :
    untypedRetypeWindowRefusalWithW st src dst ty fits s heapOk count (UInt64.ofNat count) =
      untypedRetypeWindowRefusalWith st src dst ty size heapOk count := by
  have hS : ∀ c s, retypeWindowSlotsRefusalW st c s 0 (UInt64.ofNat count) =
      retypeWindowSlotsRefusal st c s 0 count := fun c s =>
    retypeWindowSlotsRefusalW_eq st c s count 0 h
  have hA : ∀ u, retypeWindowAddressRefusalW st u 0 (UInt64.ofNat count) =
      retypeWindowAddressRefusal st u 0 count := fun u =>
    retypeWindowAddressRefusalW_eq st u count 0 (by omega)
  have hC : ∀ ut idx, carveFitsWord ty fits s count ut idx = carveFits ty size count ut idx :=
    fun ut idx => carveFitsWord_eq ty size count ut idx fits s hf hs
  unfold untypedRetypeWindowRefusalWithW untypedRetypeWindowRefusalWith
  simp only [hS, hA, hC, allocSizeBelow_word ty size fits s hf hs, decide_eq_true_eq]

/-- **Every refusal of a window of `count` objects `req` names**
(`untypedRetypeWindowRefusalWith` at the request's kind and size, and its
heap). -/
noncomputable def untypedRetypeWindowRefusal (st : SystemState) (src dst : CSpaceAddr)
    (req : CarveRequest) (count : Nat) : Option KernelError :=
  untypedRetypeWindowRefusalWith st src dst req.objectType req.size
    (decide (req.windowHeapBytes count ≤ st.machine.kernelHeapFreeBytes)) count

/-- `untypedRetypeWindowRefusal` read off the request's words. -/
noncomputable def untypedRetypeWindowRefusalCode (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) : Option KernelError :=
  untypedRetypeWindowRefusalWith st src dst (CarveRequest.objectTypeW k)
    (CarveRequest.sizeW k n)
    (decide (CarveRequest.windowHeapBytesW k n count ≤ st.machine.kernelHeapFreeBytes)) count

theorem untypedRetypeWindowRefusalCode_eq (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) :
    untypedRetypeWindowRefusalCode st src dst k n count =
      untypedRetypeWindowRefusal st src dst (CarveRequest.ofWords k n dom core)
        count := by
  unfold untypedRetypeWindowRefusalCode untypedRetypeWindowRefusal
  rw [CarveRequest.objectTypeW_eq k n dom core, CarveRequest.sizeW_eq k n dom core,
    CarveRequest.windowHeapBytesW_eq k n count dom core]

/-- **`untypedRetypeWindowRefusalCode` with its loops counted in words**
(WS-UC UC7), at the count's word `countW`. -/
@[inline] def untypedRetypeWindowRefusalCodeW (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) (countW : UInt64) : Option KernelError :=
  untypedRetypeWindowRefusalWithW st src dst (CarveRequest.objectTypeW k)
    (CarveRequest.sizeFitsW k n) (CarveRequest.sizeWordW k n)
    (decide (CarveRequest.windowHeapBytesW k n count ≤ st.machine.kernelHeapFreeBytes)) count
    countW

theorem untypedRetypeWindowRefusalCodeW_eq (st : SystemState) (src dst : CSpaceAddr)
    (k n count : Nat) (h : count < 2 ^ 64) :
    untypedRetypeWindowRefusalCodeW st src dst k n count (UInt64.ofNat count) =
      untypedRetypeWindowRefusalCode st src dst k n count :=
  untypedRetypeWindowRefusalWithW_eq _ _ _ _ _ _ _ _ _ (CarveRequest.sizeFitsW_eq k n)
    CarveRequest.sizeWordW_eq_ofNat h

/-- **A window's refusal reads the kernel heap's free bytes only through its
admission bit** `heapOk`: two states that differ only in the heap's free bytes
answer the same refusal for the same bit, so the count itself never reaches the
caller.  What remains is the one bit, refused by the heap or not. -/
theorem untypedRetypeWindowRefusalWith_heapFree (st : SystemState) (src dst : CSpaceAddr)
    (ty : KernelObjectType) (size : Nat) (heapOk : Bool) (count free : Nat) :
    untypedRetypeWindowRefusalWith
        { st with machine := { st.machine with kernelHeapFreeBytes := free } }
        src dst ty size heapOk count =
      untypedRetypeWindowRefusalWith st src dst ty size heapOk count := by
  have hSlots : ∀ i k, retypeWindowSlotsRefusal
      { st with machine := { st.machine with kernelHeapFreeBytes := free } } dst.cnode dst.slot i k =
      retypeWindowSlotsRefusal st dst.cnode dst.slot i k := by
    intro i k
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [retypeWindowSlotsRefusal, ih]; rfl
  have hAddr : ∀ untypedId i k, retypeWindowAddressRefusal
      { st with machine := { st.machine with kernelHeapFreeBytes := free } } untypedId i k =
      retypeWindowAddressRefusal st untypedId i k := by
    intro untypedId i k
    induction k generalizing i with
    | zero => rfl
    | succ k ih => simp only [retypeWindowAddressRefusal, ih]; rfl
  unfold untypedRetypeWindowRefusalWith
  simp only [hSlots, hAddr]
  rfl

/-- **Two windows that differ only in the heap's free bytes are refused alike
whenever the heap answers both the same** — in particular whenever the heap
refuses both: the heap refusal's payload is the untyped's own bytes left
(`untypedMemoryLeft`) in both. -/
theorem untypedRetypeWindowRefusal_heapFree (st : SystemState) (src dst : CSpaceAddr)
    (req : CarveRequest) (count free : Nat)
    (hBit : decide (req.windowHeapBytes count ≤ free) =
        decide (req.windowHeapBytes count ≤ st.machine.kernelHeapFreeBytes)) :
    untypedRetypeWindowRefusal
        { st with machine := { st.machine with kernelHeapFreeBytes := free } } src dst req count =
      untypedRetypeWindowRefusal st src dst req count :=
  (untypedRetypeWindowRefusalWith_heapFree st src dst req.objectType req.size _ count free).trans
    (congrArg (fun b => untypedRetypeWindowRefusalWith st src dst req.objectType req.size b count)
      hBit)

-- ============================================================================
-- The carves
-- ============================================================================

/-- **The window's carves** `i, i + 1, …` (`k` of them), seL4's
`invokeUntyped_Retype`: object `i` carved at the state the carves before it
left (`untypedRetypePerformAt`), its id `ids i` and its
slot `retypeChildSlot`.  Each carve reads its own admission
(`untypedRetypeAdmittedAt`) before it writes, so every carve made is a
successful `untypedRetypeObject`; a carve not admitted ends the window where it
stands, which an admitted window never reaches under the store's table
invariants (`untypedRetypeWindow_admitsEveryCarve`). -/
noncomputable def untypedRetypeWindowWrites (src dst : CSpaceAddr) (ids : Nat → SeLe4n.ObjId)
    (req : CarveRequest) : Nat → Nat → SystemState → SystemState
  | _, 0, st => st
  | i, k + 1, st =>
    if untypedRetypeAdmittedAt st src (retypeChildSlot dst i) (ids i)
        req then
      untypedRetypeWindowWrites src dst ids req (i + 1) k
        (untypedRetypePerformAt src (retypeChildSlot dst i) (ids i)
          req st)
    else st

/-- **The state an admitted window leaves**: its carves, object `i` at the
`i`-th free id of its untyped's range (`windowObjId`, read at the state the
call is handed), and then those `count` ids drawn from the range's pool
(`drawObjIds`). -/
noncomputable def untypedRetypeWindowResult (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat)
    (st : SystemState) : SystemState :=
  { untypedRetypeWindowWrites src dst (windowObjId st.idPools (windowUntypedId st src)) req 0
      count st with
    idPools := drawObjIds st.idPools (windowUntypedId st src) count }

/-- **WS-SX SX6.3 (D9): a window of `count` objects carved out of the untyped
the capability in `src` names — seL4's `seL4_Untyped_Retype`.**  Every refusal
first (`untypedRetypeWindowRefusal`), read from the state it is handed, so
a refused window writes nothing; then the carves, object `i` at the kernel's
`i`-th free id of the untyped's range into slot `dst + i`, and the draw of
those ids (`untypedRetypeWindowResult`, WS-SX SX53.1, D87). -/
noncomputable def untypedRetypeWindow (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat) :
    Kernel Unit :=
  fun st =>
    match untypedRetypeWindowRefusal st src dst req count with
    | some e => .error e
    | none => .ok ((), untypedRetypeWindowResult src dst req count st)

-- ============================================================================
-- No carve reads or writes the id pools
-- ============================================================================

theorem storedState_idPools (id : SeLe4n.ObjId) (obj : KernelObject) (st : SystemState) :
    (storedState id obj st).idPools = st.idPools := by
  unfold storedState storeObject; split <;> rename_i h <;> (try split at h) <;> cases h <;> rfl

theorem storeCNodeWith_idPools (st : SystemState) (id : SeLe4n.ObjId) (f : CNode → CNode) :
    (st.storeCNodeWith id f).idPools = st.idPools := by
  unfold SystemState.storeCNodeWith
  split
  · split
    · unfold SystemState.modifyObject; (try split) <;> rfl
    · exact storedState_idPools _ _ _
  · rfl

theorem cdtAddChild_idPools (st : SystemState) (p c : SlotRef) (op : DerivationOp) :
    (st.cdtAddChild p c op).idPools = st.idPools := by rw [SystemState.cdtAddChild_fields]

theorem recordCarve_idPools (st : SystemState) (u : SeLe4n.ObjId) (ch : UntypedChild) :
    (st.recordCarve u ch).idPools = st.idPools := rfl

theorem CarveRequest.scrub_idPools (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) : (req.scrub st ut idx).idPools = st.idPools := by
  cases req <;> simp only [CarveRequest.scrub, carveZeroFrame] <;> (try split) <;> rfl

/-- **A carve leaves the id pools as they were**: its stores, the scrub, the
capability's insert and the derivation edge write none of them. -/
theorem untypedRetypePerformAt_idPools (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) :
    (untypedRetypePerformAt src dst childId req st).idPools = st.idPools := by
  unfold untypedRetypePerformAt
  split
  · split
    · split
      · simp only [recordCarve_idPools, cdtAddChild_idPools, storeCNodeWith_idPools, CarveRequest.scrub_idPools,
          untypedStageWrites, setCapFreeIndex, storedState_idPools]
      · rfl
    · rfl
  · rfl

/-- **A window's carves leave the id pools as they were**: each carve does
(`untypedRetypePerformAt_idPools`); the draw comes after them
(`untypedRetypeWindowResult`). -/
theorem untypedRetypeWindowWrites_idPools (src dst : CSpaceAddr) (ids : Nat → SeLe4n.ObjId)
    (req : CarveRequest) : ∀ (i k : Nat) (st : SystemState),
    (untypedRetypeWindowWrites src dst ids req i k st).idPools = st.idPools
  | _, 0, _ => rfl
  | i, k + 1, st => by
    unfold untypedRetypeWindowWrites
    split
    · exact (untypedRetypeWindowWrites_idPools src dst ids req (i + 1) k _).trans
        (untypedRetypePerformAt_idPools _ _ _ _ _)
    · rfl

/-- **A chain of successful carves, each at a fresh child id**, from one state
to another: what an admitted window writes on a store whose bookkeeping agrees
(`untypedRetypeWindowResult_steps`, WS-SX SX53.1 part 5).  An invariant every
single carve at a fresh id keeps is kept by the chain
(`RetypeCarveChain.preserves`). -/
inductive RetypeCarveChain : SystemState → SystemState → Prop
  | done (st : SystemState) : RetypeCarveChain st st
  | carve {st st1 st' : SystemState} (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
      (req : CarveRequest) (hF : carveIdFresh st childId)
      (h : untypedRetypeObject src childId dst req st = .ok ((), st1))
      (rest : RetypeCarveChain st1 st') : RetypeCarveChain st st'

/-- **A carve keeps the object table well formed**: its stores, the scrub
(which moves no object), the capability's insert and the derivation edge each
do. -/
theorem untypedRetypeObject_preserves_objects_invExt {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {req : CarveRequest} {st st' : SystemState}
    (hInv : st.objects.invExt)
    (hIdFresh : carveIdFresh st childId)
    (hStep : untypedRetypeObject src childId dst req st = .ok ((), st')) :
    st'.objects.invExt := by
  obtain ⟨utCap, untypedId, ut, st1, st2, _, _, _, hRt, hIns, rfl⟩ :=
    untypedRetypeObject_ok_decompose src dst childId req st st' hInv hIdFresh hStep
  obtain ⟨_, _, stCh, _, _, _, _, _, _, _, _, _, _, _, hStCh, _, hStIdx⟩ :=
    untypedStage_ok_stores st st1 src untypedId childId _ _ hInv hRt
  have hInvCh := storeObject_preserves_objects_invExt _ _ _ _ hInv hStCh
  have hInv1 := storeObject_preserves_objects_invExt _ _ _ _ hInvCh hStIdx
  have hInvZ : (req.scrub st1 ut (req.carveIndex ut (retypeFreeIndex st src utCap))).objects.invExt := by
    rw [CarveRequest.scrub_objects]; exact hInv1
  exact (SystemState.cdtAddChild_agreeObjects (cspaceInsertSlot_preserves_objects_invExt _ _ _ _ hInvZ hIns)
    _ _ _).2

/-- **What every single carve does, the chain does**: a relation that is
reflexive and transitive and holds across each successful carve from a state
satisfying `P`, where every carve keeps `P`, holds across the chain. -/
theorem RetypeCarveChain.rel {P : SystemState → Prop} {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    {st st' : SystemState} (h : RetypeCarveChain st st') (hP : P st) : R st st' := by
  induction h with
  | done s => exact hRefl s
  | carve src dst childId req hF hC _ ih => exact hTrans (hStep hP hF hC) (ih (hKeep hP hF hC))

/-- **An invariant every single carve keeps, the chain keeps.** -/
theorem RetypeCarveChain.preserves {P : SystemState → Prop}
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    {st st' : SystemState} (h : RetypeCarveChain st st') (hP : P st) : P st' := by
  induction h with
  | done _ => exact hP
  | carve _ _ _ _ hF hC _ ih => exact ih (hKeep hP hF hC)

/-- **What a successful window writes**: a chain of successful carves, then a
draw of ids from the pools (WS-SX SX53.1, D87).  What the carves keep and the
draw keeps, the window keeps (`RetypeWindowSteps.rel`,
`RetypeWindowSteps.preserves`). -/
inductive RetypeWindowSteps : SystemState → SystemState → Prop
  | mk {st s1 : SystemState} (chain : RetypeCarveChain st s1) (pools : Array ObjIdPool) :
      RetypeWindowSteps st { s1 with idPools := pools }

/-- **What every single carve and the draw do, the window does.** -/
theorem RetypeWindowSteps.rel {P : SystemState → Prop} {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    (hDraw : ∀ {s : SystemState} (pools : Array ObjIdPool), P s → R s { s with idPools := pools })
    {st st' : SystemState} (h : RetypeWindowSteps st st') (hP : P st) : R st st' := by
  cases h with
  | mk chain pools =>
    exact hTrans (chain.rel hRefl hTrans hKeep hStep hP) (hDraw pools (chain.preserves hKeep hP))

/-- **An invariant every single carve and the draw keep, the window keeps.** -/
theorem RetypeWindowSteps.preserves {P : SystemState → Prop}
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hDraw : ∀ {s : SystemState} (pools : Array ObjIdPool), P s → P { s with idPools := pools })
    {st st' : SystemState} (h : RetypeWindowSteps st st') (hP : P st) : P st' := by
  cases h with
  | mk chain pools => exact hDraw pools (chain.preserves hKeep hP)

/-- **A successful window is a refusal-free check and its result.** -/
theorem untypedRetypeWindow_ok {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (h : untypedRetypeWindow src dst req count st = .ok ((), st')) :
    untypedRetypeWindowRefusal st src dst req count = none ∧
      st' = untypedRetypeWindowResult src dst req count st := by
  unfold untypedRetypeWindow at h
  cases hR : untypedRetypeWindowRefusal st src dst req count with
  | some e => rw [hR] at h; cases h
  | none =>
    rw [hR] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨rfl, h.symm⟩


-- ============================================================================
-- The window as compiled
-- ============================================================================

/-- `untypedRetypeAdmittedCode` is the admission of the request its words name. -/
theorem untypedRetypeAdmittedCode_eq_ofWords (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) :
    untypedRetypeAdmittedCode st src dst childId k n =
      untypedRetypeAdmittedAt st src dst childId (CarveRequest.ofWords k n dom core) := by
  unfold untypedRetypeAdmittedCode untypedRetypeAdmittedAt
  simp only [untypedStageAdmittedW_size _ _ _ _ _ _ _ _ _ _ _
    (CarveRequest.sizeFitsW_eq _ _) CarveRequest.sizeWordW_eq_ofNat]
  rw [CarveRequest.heapAdmittedW_eq k n dom core st childId,
    CarveRequest.objectTypeW_eq k n dom core, CarveRequest.sizeW_eq k n dom core]
  cases SystemState.lookupSlotCap st src with
  | none => rfl
  | some utCap =>
    cases utCap.target with
    | object untypedId => cases st.getUntyped? untypedId <;> rfl
    | _ => rfl

/-- **The window as compiled**: `untypedRetypeWindowWrites` read off the
request's words — the kind `k`, the size `n`, and a thread's domain and core —
with each slot as words, each id the `i`-th free id of the
range the untyped `untypedId` lies in, read from the pools of the state the
carve is made in (no carve changes them, `untypedRetypePerformAt_idPools`),
each carve's admission and writes the single carve's compiled forms
(`untypedRetypeAdmittedCode`, `untypedRetypePerformCode`); where
the carves stop, the draw of the window's `count` ids from those pools, popped
in place.  The draw is made here, at the end of the carves, so that no value
read from the state the carves start from is held across them.  It builds no
request, slot reference or list: each carve allocates only what its own object
and capability take (`untypedRetypeWindowCodeNat_eq_ofWords`).  The carve's
admission it reads is never false behind an admitted window on a store whose
tables are well formed (`untypedRetypeWindow_admitsEveryCarve`); it is read so
that this form is the window's result on every state, which is what lets the
dispatch use it without a proof of those invariants in hand. -/
noncomputable def untypedRetypeWindowCodeNat (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (count : Nat) : Nat → Nat → SystemState → SystemState
  | _, 0, st => { st with idPools := drawObjIds st.idPools untypedId count }
  | i, c + 1, st =>
    if h : untypedRetypeAdmittedCode st ⟨srcCnode, srcSlot⟩
        ⟨dstCnode, dstSlot.offset i⟩ (windowObjId st.idPools untypedId i)
        k n = true then
      untypedRetypeWindowCodeNat srcCnode srcSlot dstCnode dstSlot untypedId k n dom core
        count (i + 1) c
        (untypedRetypePerformCode srcCnode srcSlot dstCnode (dstSlot.offset i)
          (windowObjId st.idPools untypedId i) k n dom core st
          (untypedRetypeAdmittedCode_room h))
    else { st with idPools := drawObjIds st.idPools untypedId count }

/-- **The compiled window is the window's carves and draw**, at the pools of
the state the window starts in. -/
theorem untypedRetypeWindowCodeNat_eq_ofWords (src dst : CSpaceAddr) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (pools : Array ObjIdPool) (count : Nat) :
    ∀ (i c : Nat) (st : SystemState), st.idPools = pools →
    untypedRetypeWindowCodeNat src.cnode src.slot dst.cnode dst.slot untypedId k n dom core
        count i c st =
      { untypedRetypeWindowWrites src dst (windowObjId pools untypedId)
          (CarveRequest.ofWords k n dom core) i c st with
        idPools := drawObjIds pools untypedId count }
  | _, 0, st, hP => by
    unfold untypedRetypeWindowCodeNat untypedRetypeWindowWrites
    rw [hP]
  | i, c + 1, st, hP => by
    subst hP
    unfold untypedRetypeWindowCodeNat untypedRetypeWindowWrites
    have hA := untypedRetypeAdmittedCode_eq_ofWords st src (retypeChildSlot dst i)
      (windowObjId st.idPools untypedId i) k n dom core
    unfold retypeChildSlot at hA ⊢
    have hW := untypedRetypePerformAt_eq_words src (retypeChildSlot dst i)
      (windowObjId st.idPools untypedId i) (CarveRequest.ofWords k n dom core) st
    unfold retypeChildSlot at hW
    by_cases hAdm : untypedRetypeAdmittedCode st ⟨src.cnode, src.slot⟩
        ⟨dst.cnode, dst.slot.offset i⟩ (windowObjId st.idPools untypedId i) k n = true
    · -- The carve is admitted, so its compiled writes are its writes.
      rw [dite_eq_left hAdm, ite_eq_left (hA ▸ hAdm)]
      have hPf := untypedRetypePerformCode_eq_words src.cnode src.slot dst.cnode
        (dst.slot.offset i) (windowObjId st.idPools untypedId i) k n dom core st hAdm
      rw [hPf, ← hW]
      exact untypedRetypeWindowCodeNat_eq_ofWords src dst untypedId k n dom core st.idPools count
        (i + 1) c _ (by rw [untypedRetypePerformAt_idPools])
    · rw [dite_eq_right hAdm, ite_eq_right (by rw [← hA]; exact hAdm)]

/-- **`untypedRetypeWindowCodeNat` counted in words** (WS-UC UC7): the carve `i`
and the carves left `c` are words, the slot read off the destination's word
and the id at a word index (`windowObjIdW`), so the loop makes no number
(`untypedRetypeWindowCode_eq_natCode`). -/
def untypedRetypeWindowCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (count : Nat) (i c : UInt64) (st : SystemState) : SystemState :=
  if _hc : c = 0 then { st with idPools := drawObjIds st.idPools untypedId count }
  else if h : untypedRetypeAdmittedCode st ⟨srcCnode, srcSlot⟩
      ⟨dstCnode, ⟨dstSlot.word + i⟩⟩ (windowObjIdW st.idPools untypedId i) k n = true then
    untypedRetypeWindowCode srcCnode srcSlot dstCnode dstSlot untypedId k n dom core
      count (i + 1) (c - 1)
      (untypedRetypePerformCode srcCnode srcSlot dstCnode ⟨dstSlot.word + i⟩
        (windowObjIdW st.idPools untypedId i) k n dom core st
        (untypedRetypeAdmittedCode_room h))
  else { st with idPools := drawObjIds st.idPools untypedId count }
  termination_by c.toNat
  decreasing_by
    have hc' : ¬ c = 0 := by assumption
    have h0 : c.toNat ≠ 0 := fun h => hc' (UInt64.toNat_inj.mp (by simpa using h))
    have h1 : (1 : UInt64) ≤ c := UInt64.le_iff_toNat_le.mpr (by simp; omega)
    rw [UInt64.toNat_sub_of_le _ _ h1, UInt64.toNat_one]
    omega

/-- The word loop is the compiled window, for carves below `2 ^ 64`. -/
theorem untypedRetypeWindowCode_eq_natCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (count : Nat) : ∀ (c i : Nat) (st : SystemState), i + c < 2 ^ 64 →
    untypedRetypeWindowCode srcCnode srcSlot dstCnode dstSlot untypedId k n dom core count
        (UInt64.ofNat i) (UInt64.ofNat c) st =
      untypedRetypeWindowCodeNat srcCnode srcSlot dstCnode dstSlot untypedId k n dom core count
        i c st
  | 0, i, st, _ => by rw [untypedRetypeWindowCode]; rfl
  | c + 1, i, st, hc => by
    obtain ⟨hs, hne⟩ := toUInt64_succ_sub_one c (by omega)
    have hi : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
      simp only [UInt64.ofNat_add, UInt64.ofNat_one]
    have hw : windowObjIdW st.idPools untypedId (UInt64.ofNat i) =
        windowObjId st.idPools untypedId i := by
      rw [windowObjIdW_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [untypedRetypeWindowCode, dite_eq_right hne, hs, hi, untypedRetypeWindowCodeNat]
    have hP : ∀ (a b : SeLe4n.ObjId) (hab : a = b) p q,
        untypedRetypePerformCode srcCnode srcSlot dstCnode ⟨dstSlot.word + UInt64.ofNat i⟩ a k n
            dom core st p =
          untypedRetypePerformCode srcCnode srcSlot dstCnode ⟨dstSlot.word + UInt64.ofNat i⟩ b k n
            dom core st q :=
      by intro a b hab p q; subst hab; rfl
    split
    · next hAW =>
      split
      · next hA =>
        rw [hP _ _ hw _ (untypedRetypeAdmittedCode_room hA)]
        exact untypedRetypeWindowCode_eq_natCode srcCnode srcSlot dstCnode dstSlot untypedId k n dom
          core count c (i + 1) _ (by omega)
      · next hA => exact absurd (hw ▸ hAW) hA
    · next hAW =>
      split
      · next hA => exact absurd (hw ▸ hA) hAW
      · rfl

/-- **The compiled window is the window's carves and draw**, counted in words,
for carves below `2 ^ 64`. -/
theorem untypedRetypeWindowCode_eq_ofWords (src dst : CSpaceAddr) (untypedId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (pools : Array ObjIdPool) (count i c : Nat) (st : SystemState) (hP : st.idPools = pools)
    (h : i + c < 2 ^ 64) :
    untypedRetypeWindowCode src.cnode src.slot dst.cnode dst.slot untypedId k n dom core
        count (UInt64.ofNat i) (UInt64.ofNat c) st =
      { untypedRetypeWindowWrites src dst (windowObjId pools untypedId)
          (CarveRequest.ofWords k n dom core) i c st with
        idPools := drawObjIds pools untypedId count } :=
  (untypedRetypeWindowCode_eq_natCode _ _ _ _ _ _ _ _ _ _ c i st h).trans
    (untypedRetypeWindowCodeNat_eq_ofWords src dst untypedId k n dom core pools count i c st hP)

/-- **An admitted window as compiled**: the compiled window
(`untypedRetypeWindowCodeNat`, its carves and then their ids' draw) at the
untyped the invoked capability names. -/
noncomputable def untypedRetypeWindowResultCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (count : Nat)
    (st : SystemState) : SystemState :=
  untypedRetypeWindowCodeNat srcCnode srcSlot dstCnode dstSlot
    (windowUntypedId st ⟨srcCnode, srcSlot⟩) k n dom core count 0 count st

/-- **The compiled window is the window's result**, at a request's own words. -/
theorem untypedRetypeWindowResultCode_eq (src dst : CSpaceAddr)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) (count : Nat) (st : SystemState) :
    untypedRetypeWindowResultCode src.cnode src.slot dst.cnode dst.slot req.kindWord req.sizeWord
        (req.domainWord dom0) (req.coreWord core0) count st =
      untypedRetypeWindowResult src dst req count st := by
  unfold untypedRetypeWindowResultCode untypedRetypeWindowResult
  have hW := untypedRetypeWindowCodeNat_eq_ofWords src dst (windowUntypedId st src) req.kindWord
    req.sizeWord (req.domainWord dom0) (req.coreWord core0) st.idPools
    count 0 count st rfl
  rw [CarveRequest.ofWords_words] at hW
  exact hW

/-- **An admitted window as compiled, counted in words** (WS-UC UC7), at the
count's word `countW`. -/
@[inline] def untypedRetypeWindowResultCodeW (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (count : Nat) (countW : UInt64)
    (st : SystemState) : SystemState :=
  untypedRetypeWindowCode srcCnode srcSlot dstCnode dstSlot
    (windowUntypedId st ⟨srcCnode, srcSlot⟩) k n dom core count 0 countW st

theorem untypedRetypeWindowResultCodeW_eq (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) (count : Nat) (st : SystemState)
    (h : count < 2 ^ 64) :
    untypedRetypeWindowResultCodeW srcCnode srcSlot dstCnode dstSlot k n dom core count
        (UInt64.ofNat count) st =
      untypedRetypeWindowResultCode srcCnode srcSlot dstCnode dstSlot k n dom core count st :=
  untypedRetypeWindowCode_eq_natCode _ _ _ _ _ _ _ _ _ _ count 0 st (by omega)

/-- **The compiled refusal is the window's**, at a request's own words. -/
theorem untypedRetypeWindowRefusalCode_eq_req (st : SystemState) (src dst : CSpaceAddr)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) (count : Nat) :
    untypedRetypeWindowRefusalCode st src dst req.kindWord req.sizeWord count =
      untypedRetypeWindowRefusal st src dst req count := by
  rw [untypedRetypeWindowRefusalCode_eq st src dst _ _ count (req.domainWord dom0)
    (req.coreWord core0), CarveRequest.ofWords_words]

/-- **A window as compiled**: the compiled refusal, then the compiled carves
and their ids' draw at the request's own words, with the loops counted in words
(`untypedRetypeWindowRefusalCodeW`, `untypedRetypeWindowResultCodeW`).  The
syscall arm runs the same two at the count its decode bounds
(`dispatchRetypeByR_eq`) (the suites run its test copy). -/
noncomputable def untypedRetypeWindowCompiled (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat) :
    Kernel Unit :=
  fun st =>
    match untypedRetypeWindowRefusalCodeW st src dst req.kindWord req.sizeWord count
        (UInt64.ofNat count) with
    | some e => .error e
    | none => .ok ((), untypedRetypeWindowResultCodeW src.cnode src.slot dst.cnode dst.slot
        req.kindWord req.sizeWord (req.domainWord default) (req.coreWord default) count
        (UInt64.ofNat count) st)

/-- **The compiled window is the window**, for any count below `2 ^ 64` (every
count the syscall decode admits is below `windowWordBound`). -/
theorem untypedRetypeWindowCompiled_eq (src dst : CSpaceAddr) (req : CarveRequest)
    (count : Nat) (st : SystemState) (h : count < 2 ^ 64) :
    untypedRetypeWindowCompiled src dst req count st = untypedRetypeWindow src dst req count st := by
  unfold untypedRetypeWindow untypedRetypeWindowCompiled
  rw [untypedRetypeWindowRefusalCodeW_eq _ _ _ _ _ _ h,
    untypedRetypeWindowRefusalCode_eq_req st src dst default default req count,
    untypedRetypeWindowResultCodeW_eq _ _ _ _ _ _ _ _ count st h,
    untypedRetypeWindowResultCode_eq src dst default default req count st]

end SeLe4n.Kernel
