-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped
import SeLe4n.Kernel.Lifecycle.Operations.CarveRegion

/-!
# The carve split into its checks and its writes

WS-ZA ZA5.4: `untypedRetypeObject` as seL4 splits `Untyped_Retype` into
`decodeUntypedInvocation` and `invokeUntyped`.  `untypedRetypeAdmittedAt` is
every refusal the carve makes, read from the state it is handed before anything
is written; `untypedRetypePerformAt` is the carve's writes, total.  An admitted
carve is its writes (`untypedRetypeObject_of_admitted`), so the dispatcher hands
the state to the writes alone and every table they write is written in place.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **A carve the kernel heap cannot hold is not admitted**, so its writes
never run and the carve answers its own refusal
(`untypedRetypeObject_heapRefused`). -/
theorem untypedRetypeAdmittedAt_heapRefused {src dst : CSpaceAddr} {childId : SeLe4n.ObjId}
    {req : CarveRequest} {st : SystemState} (hHeap : req.heapAdmitted st childId = false) :
    untypedRetypeAdmittedAt st src dst childId req = false := by
  unfold untypedRetypeAdmittedAt
  simp only [hHeap, Bool.false_and]

/-- WS-UC UC10: **the page a table carved at `base` walks**: the top page of its
range (`tablePageOffset`).  A table's cells are built from `base` up, below it. -/
@[inline] def tablePageAt (base : SeLe4n.PAddr) : SeLe4n.PAddr :=
  SeLe4n.PAddr.ofWord (base.word + tablePageOffsetWord)

/-- The carved frame's table page is the frame builder's page at the offset. -/
theorem tablePageAt_untypedNextFrame (ut : UntypedObject) (idx : Nat) :
    tablePageAt (untypedNextFrame ut idx).base = (untypedNextFrame ut (idx + tablePageOffset)).base := by
  simp only [tablePageAt, untypedNextFrame, SeLe4n.PAddr.word_ofWord,
    toUInt64_add_tablePageOffset_nat, UInt64.add_assoc]

/-- WS-ZA ZA5.4: `CarveRequest.scrub` with the carved page's base and memory
kind read as words, so the scrub builds no frame record. -/
@[inline] def CarveRequest.scrubAt (st : SystemState) (base : SeLe4n.PAddr) (isDevice : Bool) :
    CarveRequest → SystemState
  | .frame =>
      if isDevice then st
      else { st with
              machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
              physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
                (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
              physicalWritesDrained := false }
  | .untyped _ => st
  | .vspaceRoot =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine (tablePageAt base) SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage (tablePageAt base))
          physicalWritesDrained := false }
  | .pageTable =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine (tablePageAt base) SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage (tablePageAt base))
          physicalWritesDrained := false }
  | .tcb _ _ | .endpoint | .notification | .cnode _ _ | .reply | .schedContext _ => st
  | .asidPool _ => st

/-- WS-SX SX53.2 part 8: **the capability a request hands back, written into
slot `slot` of `cn`** field by field (`CNode.insert`), so the carve
builds no capability record (`insertCap_eq`). -/
@[inline] noncomputable def CarveRequest.insertCap (req : CarveRequest) (cn : CNode) (slot : SeLe4n.Slot)
    (childId : SeLe4n.ObjId) : CNode :=
  match req with
  | .asidPool _ => cn.insert slot (Capability.of (.asidPool childId) req.rights)
  | _ => cn.insert slot (Capability.of (.object childId) req.rights)

theorem CarveRequest.insertCap_eq (req : CarveRequest) (cn : CNode) (slot : SeLe4n.Slot)
    (childId : SeLe4n.ObjId) :
    req.insertCap cn slot childId = cn.insert slot (req.capability childId) := by
  cases req <;>
    rfl

theorem CarveRequest.scrub_eq_scrubAt (st : SystemState) (ut : UntypedObject) (idx : Nat)
    (req : CarveRequest) :
    req.scrub st ut idx = req.scrubAt st (untypedNextFrame ut idx).base ut.isDevice := by
  cases req with
  | vspaceRoot | pageTable =>
      simp only [CarveRequest.scrub, CarveRequest.scrubAt, tablePageAt_untypedNextFrame]
  | _ => rfl

/-- WS-ZA ZA5.4: `untypedRetypePerformAt` as compiled.  Everything the carve
reads of the untyped and of the invoked capability — the free index, the new
object, the page's base and kind — is read before either is written, so the
capability
takes its advanced index in its own cell (`CNode.setFreeIndexCells`); the scrub
reads words (`CarveRequest.scrubAt`), and the new capability goes into its
slot's own words (`CNode.insert`). -/
noncomputable def untypedRetypePerformWords (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) : SystemState :=
  match SystemState.lookupSlotCap st ⟨srcCnode, srcSlot⟩ with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        let idx := req.carveIndex ut (retypeFreeIndex st ⟨srcCnode, srcSlot⟩ utCap)
        let newObj := req.object childId ut idx
        let base := (untypedNextFrame ut idx).base
        let isDevice := ut.isDevice
        let size := req.size
        let st2 := storedState childId newObj st
        let st3 := st2.storeCNodeWith srcCnode (·.setFreeIndexCells srcSlot (idx + size))
        (((req.scrubAt st3 base isDevice).storeCNodeWith dstCnode
          (req.insertCap · dstSlot childId)).cdtAddChild
            ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩ .retype).recordCarve
              untypedId ⟨childId, idx, size⟩
      | none => st
    | _ => st
  | none => st

/-- `untypedRetypePerformAt` is its words form, with the slots handed on as
words. -/
theorem untypedRetypePerformAt_eq_words (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (req : CarveRequest) (st : SystemState) :
    untypedRetypePerformAt src dst childId req st =
      untypedRetypePerformWords src.cnode src.slot dst.cnode dst.slot childId req st := by
  obtain ⟨sc, ss⟩ := src
  obtain ⟨dc, ds⟩ := dst
  unfold untypedRetypePerformAt untypedRetypePerformWords
  dsimp only
  cases hL : SystemState.lookupSlotCap st ⟨sc, ss⟩ with
  | none => rfl
  | some utCap =>
    dsimp only
    cases hT : utCap.target with
    | object untypedId =>
      dsimp only
      cases hU : st.getUntyped? untypedId with
      | none => rfl
      | some ut =>
        dsimp only
        unfold untypedStageWrites
        rw [CarveRequest.scrub_eq_scrubAt]
        rw [setCapFreeIndex_eq_impl]
        unfold setCapFreeIndexImpl
        have hF : ∀ cn : CNode, req.insertCap cn ds childId =
            cn.insert ds (req.capability childId) := fun cn => req.insertCap_eq cn ds childId
        simp only [hF]
    | _ => rfl

/-! ## The carve read from its request's words

WS-ZA ZA6.35: a decoded request is words, as seL4's `decodeUntypedInvocation`
hands `invokeUntyped` the object type and size it read from the message
registers: the kind's code, the size, and the thread's domain and core.  The compiled dispatch carries the words and reads each function of
the request off them, so it builds no request (`untypedRetypePerformCode_eq`,
`untypedRetypeAdmittedCode_eq`). -/

/-- The request the words name: kind `k` (0 frame, 1 untyped, 2 VSpace root,
3 page table, 4 thread, 5 endpoint, 6 notification, 7 CNode, 8 reply, 10 ASID
pool — the MakePool's, which the retype decode never names — and 9 and every
other code scheduling context), size or radix `n` (a pool's table slot), and a
thread's `dom` and `core`.  A CNode's radix is read below `maxCSpaceDepth`. -/
noncomputable def CarveRequest.ofWords (k n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) : CarveRequest :=
  match k with
  | 0 => .frame
  | 1 => .untyped n
  | 2 => .vspaceRoot
  | 3 => .pageTable
  | 4 => .tcb dom core
  | 5 => .endpoint
  | 6 => .notification
  | 7 => .cnode (min n maxCSpaceDepth) (Nat.min_le_right _ _)
  | 8 => .reply
  | 10 => .asidPool n
  | _ => .schedContext n

/-- A request's kind code. -/
noncomputable def CarveRequest.kindWord : CarveRequest → Nat
  | .frame => 0
  | .untyped _ => 1
  | .vspaceRoot => 2
  | .pageTable => 3
  | .tcb _ _ => 4
  | .endpoint => 5
  | .notification => 6
  | .cnode _ _ => 7
  | .reply => 8
  | .schedContext _ => 9
  | .asidPool _ => 10

/-- A request's size or radix word (`0` for a fixed-size kind). -/
noncomputable def CarveRequest.sizeWord : CarveRequest → Nat
  | .untyped b => b
  | .cnode r _ => r
  | .schedContext b => b
  | .asidPool k => k
  | _ => 0

/-- A request's domain word (`dom0` for a kind other than a thread). -/
noncomputable def CarveRequest.domainWord (dom0 : SeLe4n.DomainId) : CarveRequest → SeLe4n.DomainId
  | .tcb d _ => d
  | _ => dom0

/-- A request's core word (`core0` for a kind other than a thread). -/
noncomputable def CarveRequest.coreWord (core0 : SeLe4n.Kernel.Concurrency.CoreId) :
    CarveRequest → SeLe4n.Kernel.Concurrency.CoreId
  | .tcb _ c => c
  | _ => core0

/-- **A request is the request its words name.** -/
theorem CarveRequest.ofWords_words (dom0 : SeLe4n.DomainId)
    (core0 : SeLe4n.Kernel.Concurrency.CoreId) (req : CarveRequest) :
    CarveRequest.ofWords req.kindWord req.sizeWord (req.domainWord dom0) (req.coreWord core0)
      = req := by
  cases req with
  | cnode r h =>
    simp only [ofWords, kindWord, sizeWord]
    congr 1
    exact Nat.min_eq_left h
  | _ => rfl

/-- `CarveRequest.objectType` of the words. -/
@[inline] def CarveRequest.objectTypeW (k : Nat) : KernelObjectType :=
  match k with
  | 0 => .frame | 1 => .untyped | 2 => .vspaceRoot | 3 => .pageTable | 4 => .tcb
  | 5 => .endpoint | 6 => .notification | 7 => .cnode | 8 => .reply | 10 => .asidPool
  | _ => .schedContext

/-- `CarveRequest.size` of the words, its fixed sizes written as literals so
no closed constant of them reaches the image. -/
@[inline] def CarveRequest.sizeW (k n : Nat) : Nat :=
  match k with
  | 0 => 4096 | 1 => 2 ^ n | 2 => 16384 | 3 => 16384
  | 4 => 2048 | 5 => 512 | 6 => 512
  | 7 => 2 ^ (min n maxCSpaceDepth + cnodeSlotBits)
  | 8 => 512 | 10 => 8192 | _ => 2 ^ n

/-- `CarveRequest.sizeW` as a word: a shift for the sized kinds, so no power
is formed.  It is the size wherever the size is below the word's width
(`CarveRequest.sizeWordW_toNat`), which every admitted carve's is. -/
@[inline] def CarveRequest.sizeWordW (k n : Nat) : UInt64 :=
  match k with
  | 0 => 4096 | 1 => 1 <<< UInt64.ofNat n | 2 => 16384 | 3 => 16384
  | 4 => 2048 | 5 => 512 | 6 => 512
  | 7 => 1 <<< (UInt64.ofNat (min n maxCSpaceDepth) + 8)
  | 8 => 512 | 10 => 8192 | _ => 1 <<< UInt64.ofNat n

theorem CarveRequest.sizeWordW_toNat {k n : Nat} (h : CarveRequest.sizeW k n < 2 ^ 64) :
    (CarveRequest.sizeWordW k n).toNat = CarveRequest.sizeW k n := by
  have hpow : ∀ m : Nat, 2 ^ m < 2 ^ 64 →
      ((1 : UInt64) <<< UInt64.ofNat m).toNat = 2 ^ m := by
    intro m hm
    have hm64 : m < 64 := (Nat.pow_lt_pow_iff_right (by decide)).mp hm
    rw [UInt64.toNat_shiftLeft,
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hm64 (by decide)), Nat.mod_eq_of_lt hm64,
      UInt64.toNat_one, Nat.one_shiftLeft, Nat.mod_eq_of_lt hm]
  unfold CarveRequest.sizeWordW
  unfold CarveRequest.sizeW at h ⊢
  match k with
  | 0 | 2 | 3 | 4 | 5 | 6 | 8 | 10 => rfl
  | 1 => exact hpow n h
  | 9 => exact hpow n h
  | 7 =>
    have hw : UInt64.ofNat (min n maxCSpaceDepth) + 8 =
        UInt64.ofNat (min n maxCSpaceDepth + cnodeSlotBits) := by
      rw [UInt64.ofNat_add]; rfl
    show ((1 : UInt64) <<< (UInt64.ofNat (min n maxCSpaceDepth) + 8)).toNat = _
    rw [hw]; exact hpow _ h
  | _ + 11 => exact hpow n h

/-- Whether `CarveRequest.sizeW` is below `2 ^ 64`, read off its exponent, so
no power is formed (`CarveRequest.sizeFitsW_eq`). -/
@[inline] def CarveRequest.sizeFitsW (k n : Nat) : Bool :=
  match k with
  | 0 | 2 | 3 | 4 | 5 | 6 | 8 | 10 => true
  | 7 => decide (min n maxCSpaceDepth < 64 - cnodeSlotBits)
  | _ => decide (n < 64)

theorem CarveRequest.sizeFitsW_eq (k n : Nat) :
    CarveRequest.sizeFitsW k n = decide (CarveRequest.sizeW k n < 2 ^ 64) := by
  have hp : ∀ m : Nat, decide (m < 64) = decide (2 ^ m < 2 ^ 64) := fun m => by
    simp only [Nat.pow_lt_pow_iff_right (by decide : 1 < 2)]
  unfold CarveRequest.sizeFitsW CarveRequest.sizeW
  match k with
  | 0 | 2 | 3 | 4 | 5 | 6 | 8 | 10 => rfl
  | 1 => exact hp n
  | 9 => exact hp n
  | 7 =>
    show decide (min n maxCSpaceDepth < 64 - cnodeSlotBits) =
      decide (2 ^ (min n maxCSpaceDepth + cnodeSlotBits) < 2 ^ 64)
    rw [← hp]
    unfold cnodeSlotBits
    exact decide_eq_decide.mpr (by omega)
  | _ + 11 => exact hp n

/-- `CarveRequest.sizeWordW` is the size's word wherever the size fits one. -/
theorem CarveRequest.sizeWordW_eq_ofNat {k n : Nat} (h : CarveRequest.sizeW k n < 2 ^ 64) :
    CarveRequest.sizeWordW k n = UInt64.ofNat (CarveRequest.sizeW k n) :=
  UInt64.toNat_inj.mp (by rw [CarveRequest.sizeWordW_toNat h, UInt64.toNat_ofNat_of_lt' h])

/-- `CarveRequest.rights` of the words. -/
@[inline] def CarveRequest.rightsW (k : Nat) : AccessRightSet :=
  match k with
  | 0 => AccessRightSet.ofList [.read, .write, .grant]
  | 1 => AccessRightSet.ofList [.read, .write, .retype]
  | 2 => AccessRightSet.ofList [.read, .write]
  | 3 => AccessRightSet.ofList [.read, .write]
  | 10 => AccessRightSet.ofList [.write]
  | _ => kernelObjectRights

/-- `CarveRequest.objectImpl` of the words: the object a carve makes, which the
proofs read.  Since WS-UC UC9 no compiled carve builds it: a kind carved outside
its range is built by `CarveRequest.objectPageW` and one carved into it by
`buildCarvedObject`, each proved equal to this (`CarveRequest.objectPageW_eq`,
`carvedRegionObject_eq_objectW`). -/
noncomputable def CarveRequest.objectW (childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx : UInt64) (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) :
    KernelObject :=
  match k with
  | 0 => .frame (untypedNextFrameW ut idx)
  | 1 => .untyped (untypedNextChildW ut idx n)
  | 2 => (KernelObject.vspaceRoot (untypedNextVSpaceRootW ut idx)).unshareFresh
  | 3 => .pageTable (untypedNextPageTableW ut idx)
  | 4 => (KernelObject.tcb (carvedTcb childId dom core)).unshareFresh
  | 5 => (KernelObject.endpoint (({} : Endpoint))).unshareFresh
  | 6 => (KernelObject.notification ({ state := .idle } : Notification)).unshareFresh
  | 7 => .cnode (carvedCNode (min n maxCSpaceDepth))
  | 8 => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
  | 10 => .asidPool { slot := n, entries := AsidPoolTable.freshPool asidPoolSize (SeLe4n.WordVec.fits_of_le (by decide)) }
  | _ => .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))

/-- WS-UC UC9: **`CarveRequest.objectW` of the kinds carved outside their
range**: a frame and a child untyped, whose memory is handed out as memory
(UC10 moved the VSpace root, the page table and the ASID pool into their
ranges).  The kinds a carve builds in its range (`carvesIntoRange`) are never
asked of it; its last arm answers them with a frame record, which no carve
reads (`CarveRequest.objectPageW_eq`). -/
@[noinline] def CarveRequest.objectPageW (ut : UntypedObject) (idx : UInt64) (k n : Nat) :
    KernelObject :=
  match k with
  | 1 => .untyped (untypedNextChildW ut idx n)
  | _ => .frame (untypedNextFrameW ut idx)

/-- `objectPageW` is `objectW` at every kind carved outside its range. -/
theorem CarveRequest.objectPageW_eq {k : Nat} (hk : carvesIntoRange k = false)
    (childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : UInt64) (n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) :
    CarveRequest.objectPageW ut idx k n = CarveRequest.objectW childId ut idx k n dom core := by
  unfold carvesIntoRange at hk
  match k, hk with
  | 0, _ | 1, _ => rfl

/-- The region builder's object is `objectW`'s at every kind carved in its
range, built at the range's base `regionBase + idx`. -/
theorem carvedRegionObject_eq_objectW {k : Nat} (hk : carvesIntoRange k = true)
    (childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : UInt64) (n : Nat) (dom : SeLe4n.DomainId)
    (core : SeLe4n.Kernel.Concurrency.CoreId) :
    carvedRegionObject childId (ut.regionBase.word + idx) k n dom core =
      some (CarveRequest.objectW childId ut idx k n dom core) := by
  unfold carvesIntoRange at hk
  match k, hk with
  | 2, _ => simp only [carvedRegionObject, carvedVSpaceRootAt, CarveRequest.objectW, untypedNextVSpaceRootW,
      untypedNextFrameW, SeLe4n.PAddr.word_ofWord, UInt64.add_assoc]
  | 3, _ => simp only [carvedRegionObject, carvedPageTableAt, CarveRequest.objectW, untypedNextPageTableW,
      untypedNextFrameW, UInt64.add_assoc]
  | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => rfl
  | m + 11, _ => rfl

/-- WS-UC UC9: **the size bits of a carve built in its range**: the range the
region allocator begins is the carve's own, `2 ^ bits` bytes
(`CarveRequest.sizeWordW`). -/
@[inline] def CarveRequest.regionLog2W (k n : Nat) : UInt8 :=
  match k with
  | 2 => 14 | 3 => 14 | 10 => 13
  | 4 => 11 | 5 => 9 | 6 => 9 | 8 => 9
  | 7 => UInt8.ofNat (min n maxCSpaceDepth) + 8
  | _ => UInt8.ofNat n

/-- WS-UC UC9: **the carve's object stored**: a kind carved in its range is
built there by the region extern, at the base its admission's index word
places, and its cell stored as it is (`storedCellStateRoom`); any other kind's
record is built here and stored (`storedStateRoom`).  Both are the store of
`objectW`'s object (`CarveRequest.storedW_eq`). -/
@[inline] def CarveRequest.storedW (childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : UInt64)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) (hRoom : childId.val < st.objects.capacity) : SystemState :=
  if carvesIntoRange k then
    storedCellStateRoom childId
      (buildCarvedObject (ut.regionBase.word + idx) (CarveRequest.regionLog2W k n) childId k n dom
        core (regionPageW k)) st hRoom
  else storedStateRoom childId (CarveRequest.objectPageW ut idx k n) st hRoom

/-- The carve's store is the store of `objectW`'s object. -/
theorem CarveRequest.storedW_eq (childId : SeLe4n.ObjId) (ut : UntypedObject) (idx : UInt64)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) (hRoom : childId.val < st.objects.capacity) :
    CarveRequest.storedW childId ut idx k n dom core st hRoom =
      storedStateRoom childId (CarveRequest.objectW childId ut idx k n dom core) st hRoom := by
  unfold CarveRequest.storedW
  cases hk : carvesIntoRange k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [CarveRequest.objectPageW_eq hk childId ut idx n dom core]
  · simp only [↓reduceIte]
    rw [buildCarvedObject_eq, carvedRegionObject_eq_objectW hk childId ut idx n dom core,
      storedCellStateRoom_some]

/-- `CarveRequest.scrubAt` of the words. -/
@[inline] def CarveRequest.scrubAtW (st : SystemState) (base : SeLe4n.PAddr) (isDevice : Bool)
    (k : Nat) : SystemState :=
  match k with
  | 0 =>
      if isDevice then st
      else { st with
              machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
              physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
                (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
              physicalWritesDrained := false }
  | 2 | 3 =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine (tablePageAt base) SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage (tablePageAt base))
          physicalWritesDrained := false }
  | _ => st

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

/-- **`CarveRequest.objectHeapBytesW` as a word**, for every kind but a CNode
of `56` radix bits or more, whose bytes (`256 * 2 ^ 56` and up) no word holds
(`objectHeapWordW_toNat`). -/
@[inline] def CarveRequest.objectHeapWordW (k n : Nat) : UInt64 :=
  match k with
  | 2 => 17408
  | 3 => 13312
  | 4 => 8192
  | 7 => (1024 : UInt64) + ((256 : UInt64) <<< (min n maxCSpaceDepth).toUInt64)
  | 10 => 10240
  | _ => 1024

/-- The word is the kind's bytes wherever it holds them. -/
theorem CarveRequest.objectHeapWordW_toNat (k n : Nat) (h : k = 7 → min n maxCSpaceDepth < 56) :
    (CarveRequest.objectHeapWordW k n).toNat = CarveRequest.objectHeapBytesW k n := by
  match k with
  | 0 | 1 | 5 | 6 | 8 | 9 => rfl
  | 2 | 3 | 4 | 10 => rfl
  | _ + 11 => rfl
  | 7 =>
    have hm := h rfl
    have hr : (min n maxCSpaceDepth).toUInt64.toNat = min n maxCSpaceDepth := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hp : 2 ^ min n maxCSpaceDepth ≤ 2 ^ 55 := Nat.pow_le_pow_right (by decide) (by omega)
    have hs : ((256 : UInt64) <<< (min n maxCSpaceDepth).toUInt64).toNat =
        256 * 2 ^ min n maxCSpaceDepth := by
      rw [UInt64.toNat_shiftLeft, hr, Nat.mod_eq_of_lt (a := min n maxCSpaceDepth) (by omega),
        Nat.shiftLeft_eq]
      show 256 * 2 ^ min n maxCSpaceDepth % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    show ((1024 : UInt64) + ((256 : UInt64) <<< (min n maxCSpaceDepth).toUInt64)).toNat =
      carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ (min n maxCSpaceDepth)
    rw [UInt64.toNat_add, hs]
    show (1024 + 256 * 2 ^ min n maxCSpaceDepth) % 2 ^ 64 = 1024 + 256 * 2 ^ min n maxCSpaceDepth
    exact Nat.mod_eq_of_lt (by omega)

/-- A CNode of `56` radix bits or more asks more bytes than a word holds. -/
theorem CarveRequest.objectHeapBytesW_large (n : Nat) (h : ¬ min n maxCSpaceDepth < 56) :
    2 ^ 64 ≤ CarveRequest.objectHeapBytesW 7 n := by
  show 2 ^ 64 ≤ carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ (min n maxCSpaceDepth)
  have hp : 2 ^ 56 ≤ 2 ^ min n maxCSpaceDepth := Nat.pow_le_pow_right (by decide) (by omega)
  unfold carvedObjectHeapBytes cnodeSlotHeapBytes; omega

/-- **Does the heap's free word hold a window of `count` objects?**
(`CarveRequest.windowHeapBytesW` against `free`), answered in words so it makes
no number: the reserve first, then the objects as a quotient of what is left,
so no product is formed, and a CNode too large for a word's bytes refused
(`windowHeapFitsW_eq`). -/
@[inline] def CarveRequest.windowHeapFitsW (k n count : Nat) (free : UInt64) : Bool :=
  decide (count < 2 ^ 64) && 65536 ≤ free &&
    (count == 0 ||
      ((k != 7 || decide (min n maxCSpaceDepth < 56)) &&
        CarveRequest.objectHeapWordW k n ≤ (free - 65536) / UInt64.ofNat count))

/-- Every kind asks at least one byte. -/
theorem CarveRequest.objectHeapBytesW_pos (k n : Nat) : 1 ≤ CarveRequest.objectHeapBytesW k n := by
  match k with
  | 2 => show 1 ≤ carvedVSpaceRootHeapBytes; decide
  | 3 => show 1 ≤ 13312; decide
  | 4 => show 1 ≤ carvedTcbHeapBytes; decide
  | 10 => show 1 ≤ carvedAsidPoolHeapBytes; decide
  | 0 | 1 | 5 | 6 | 8 | 9 => show 1 ≤ carvedObjectHeapBytes; decide
  | _ + 11 => show 1 ≤ carvedObjectHeapBytes; decide
  | 7 => show 1 ≤ carvedObjectHeapBytes + _; unfold carvedObjectHeapBytes; omega

/-- The word answer is the heap's comparison. -/
theorem CarveRequest.windowHeapFitsW_eq (k n count : Nat) (free : UInt64) :
    CarveRequest.windowHeapFitsW k n count free =
      decide (CarveRequest.windowHeapBytesW k n count ≤ free.toNat) := by
  have hF := free.toNat_lt
  have hP := CarveRequest.objectHeapBytesW_pos k n
  unfold CarveRequest.windowHeapFitsW CarveRequest.windowHeapBytesW
  have hR : retypeHeapReserveBytes = 65536 := rfl
  rw [hR]
  by_cases hc : count < 2 ^ 64
  · have hcN : (UInt64.ofNat count).toNat = count := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hc
    simp only [hc, decide_true, Bool.true_and]
    by_cases hr : (65536 : UInt64) ≤ free
    · have hr' : 65536 ≤ free.toNat := UInt64.le_iff_toNat_le.mp hr
      have hsub : (free - 65536).toNat = free.toNat - 65536 := UInt64.toNat_sub_of_le _ _ hr
      simp only [hr, decide_true, Bool.true_and]
      by_cases h0 : count = 0
      · subst h0; simp; omega
      · have h0' : (count == 0) = false := by simpa using h0
        rw [h0', Bool.false_or]
        by_cases hK : k = 7 → min n maxCSpaceDepth < 56
        · have hO := CarveRequest.objectHeapWordW_toNat k n hK
          have hk : (k != 7 || decide (min n maxCSpaceDepth < 56)) = true := by
            by_cases h7 : k = 7
            · simp [h7, hK h7]
            · simp [h7]
          rw [hk, Bool.true_and, decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.toNat_div, hsub,
            hcN, hO, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
          omega
        · have h7 : k = 7 := Classical.byContradiction fun h => hK (fun h' => absurd h' h)
          have hm : ¬ min n maxCSpaceDepth < 56 := fun h => hK (fun _ => h)
          subst h7
          simp only [bne_self_eq_false, hm, decide_false, Bool.or_false, Bool.false_and]
          symm; rw [decide_eq_false_iff_not]
          have hL := CarveRequest.objectHeapBytesW_large n hm
          have : CarveRequest.objectHeapBytesW 7 n ≤ count * CarveRequest.objectHeapBytesW 7 n :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
    · have hr' : ¬ 65536 ≤ free.toNat := fun h => hr (UInt64.le_iff_toNat_le.mpr h)
      simp only [hr, decide_false, Bool.false_and]
      symm; rw [decide_eq_false_iff_not]; omega
  · simp only [hc, decide_false, Bool.false_and]
    symm; rw [decide_eq_false_iff_not]
    have : count ≤ count * CarveRequest.objectHeapBytesW k n := Nat.le_mul_of_pos_right _ hP
    omega

/-- `CarveRequest.heapAdmitted` of the words. -/
@[inline] def CarveRequest.heapAdmittedW (st : SystemState) (childId : SeLe4n.ObjId) (k n : Nat) :
    Bool :=
  CarveRequest.windowHeapFitsW k n 1 st.machine.kernelHeapFreeBytes && st.objects.fits childId

section CarveWords
variable (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)

theorem CarveRequest.objectTypeW_eq :
    CarveRequest.objectTypeW k = (CarveRequest.ofWords k n dom core).objectType := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

theorem CarveRequest.sizeW_eq :
    CarveRequest.sizeW k n = (CarveRequest.ofWords k n dom core).size := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

theorem CarveRequest.objectW_eq (childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx : UInt64) :
    CarveRequest.objectW childId ut idx k n dom core =
      (CarveRequest.ofWords k n dom core).object childId ut idx.toNat := by
  rw [CarveRequest.object_eq_impl]
  match k with
  | 0 => show KernelObject.frame _ = _; rw [untypedNextFrameW_eq]; rfl
  | 1 => show KernelObject.untyped _ = _; rw [untypedNextChildW_eq]; rfl
  | 2 => show (KernelObject.vspaceRoot _).unshareFresh = _; rw [untypedNextVSpaceRootW_eq]; rfl
  | 3 => show KernelObject.pageTable _ = _; rw [untypedNextPageTableW_eq]; rfl
  | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

theorem CarveRequest.scrubAtW_eq (st : SystemState) (base : SeLe4n.PAddr) (isDevice : Bool) :
    CarveRequest.scrubAtW st base isDevice k =
      (CarveRequest.ofWords k n dom core).scrubAt st base isDevice := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

/-- `CarveRequest.insertCap` of the words. -/
@[inline] def CarveRequest.insertCapW (cn : CNode) (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (k : Nat) : CNode :=
  match k with
  | 10 => cn.insert slot (Capability.of (.asidPool childId) (CarveRequest.rightsW k))
  | _ => cn.insert slot (Capability.of (.object childId) (CarveRequest.rightsW k))

theorem CarveRequest.insertCapW_eq (cn : CNode) (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId) :
    CarveRequest.insertCapW cn slot childId k =
      (CarveRequest.ofWords k n dom core).insertCap cn slot childId := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

/-- **The capability write of the words, one CNode store per kind of
capability**: the kind is read before the store, so each store's write is a
single cell write over the CNode it is handed, and the CNode's object record is
reused in place (`storeCapW_eq`).  Matching on the kind inside the store would
leave one branch without the record it reuses, and every carve of an object
kind would then build a new object record for the CNode. -/
@[inline] def CarveRequest.storeCapW (st : SystemState) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId) (k : Nat) : SystemState :=
  if k = 10 then st.storeCNodeWith cnode (·.insert slot (Capability.of (.asidPool childId) (CarveRequest.rightsW 10)))
  else st.storeCNodeWith cnode (·.insert slot (Capability.of (.object childId) (CarveRequest.rightsW k)))

theorem CarveRequest.storeCapW_eq (st : SystemState) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (childId : SeLe4n.ObjId) :
    CarveRequest.storeCapW st cnode slot childId k =
      st.storeCNodeWith cnode (CarveRequest.insertCapW · slot childId k) := by
  unfold CarveRequest.storeCapW CarveRequest.insertCapW
  by_cases hk : k = 10
  · subst hk; rfl
  · rw [ite_eq_right hk]
    congr 1
    funext cn
    split
    · exact absurd rfl hk
    · rfl

theorem CarveRequest.heapAdmittedW_eq (st : SystemState) (childId : SeLe4n.ObjId) :
    CarveRequest.heapAdmittedW st childId k n =
      (CarveRequest.ofWords k n dom core).heapAdmitted st childId := by
  unfold CarveRequest.heapAdmittedW CarveRequest.heapAdmitted
  rw [CarveRequest.windowHeapFitsW_eq, CarveRequest.windowHeapBytesW_eq k n 1 dom core]
  unfold CarveRequest.windowHeapBytes CarveRequest.heapBytes
  rw [Nat.one_mul]

end CarveWords

/-- **`untypedRetypePerformWords` read off the request's words**, so no request
is built: the compiled carve's writes.  WS-UC UC6: the child's id has a slot
(`hRoom`, from the carve's admission, `untypedRetypeAdmittedCode_room`), so the
object is stored without growing the store (`storedStateRoom`).  WS-UC UC9:
the carve's aligned index `idxW` is the word its admission returned
(`untypedRetypeAdmittedIndexW`), not one recomputed here, so every write the
carve makes at its range, the region build's included, depends on the
admission's result as data. -/
def untypedRetypePerformCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (idxW : UInt64) (st : SystemState) (hRoom : childId.val < st.objects.capacity) :
    SystemState :=
  match SystemState.lookupSlotCap st ⟨srcCnode, srcSlot⟩ with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        -- The size, the index and its rounding up read in words; each is the
        -- carve's own wherever the carve is admitted
        -- (`CarveRequest.sizeWordW_toNat`, `alignedCarveIndexWord_toNat`).
        let sizeW := CarveRequest.sizeWordW k n
        let size := sizeW.toNat
        let idx := idxW.toNat
        let base := (untypedNextFrameW ut idxW).base
        let isDevice := ut.isDevice
        let st2 := CarveRequest.storedW childId ut idxW k n dom core st hRoom
        let st3 := st2.storeCNodeWith srcCnode
          (·.setFreeIndexCellsWord srcSlot (idxW + sizeW))
        ((CarveRequest.storeCapW (CarveRequest.scrubAtW st3 base isDevice k) dstCnode dstSlot
          childId k).cdtAddChild
            ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩ .retype).recordCarve
              untypedId ⟨childId, idx, size⟩
      | none => st
    | _ => st
  | none => st

/-- **`untypedRetypeAdmittedAt` read off the request's words.** -/
@[inline] def untypedRetypeAdmittedCode (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) : Bool :=
  CarveRequest.heapAdmittedW st childId k n &&
  match SystemState.lookupSlotCap st src with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut =>
        cspaceDstAdmitted dst st &&
        untypedStageAdmittedW st src.cnode src.slot (lifecycleRetypeAuthority utCap untypedId)
          utCap.freeIndexWord untypedId childId (CarveRequest.objectTypeW k)
          (CarveRequest.sizeFitsW k n) (CarveRequest.sizeWordW k n) ut
      | none => false
    | _ => false
  | none => false

/-- An admitted carve's child id has a slot of the object store. -/
theorem untypedRetypeAdmittedCode_room {st : SystemState} {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {k n : Nat} (h : untypedRetypeAdmittedCode st src dst childId k n = true) :
    childId.val < st.objects.capacity := by
  unfold untypedRetypeAdmittedCode CarveRequest.heapAdmittedW at h
  simp only [Bool.and_eq_true] at h
  have := h.1.2
  unfold SeLe4n.Model.ObjectStore.fits at this
  simpa [SeLe4n.Model.ObjectStore.capacity] using this

/-- WS-UC UC9: **the carve's aligned index word**, read off the state as the
carve reads it: the free index of the authority capability rounded up to the
object's boundary (`alignedCarveIndexAt`). -/
@[inline] def untypedRetypeIndexW (st : SystemState) (src : CSpaceAddr) (k n : Nat) : UInt64 :=
  match SystemState.lookupSlotCap st src with
  | some utCap =>
    match utCap.target with
    | .object untypedId =>
      match st.getUntyped? untypedId with
      | some ut => alignedCarveIndexAt (CarveRequest.objectTypeW k) (CarveRequest.sizeWordW k n) ut
          (retypeFreeIndexWord st src utCap)
      | none => 0
    | _ => 0
  | none => 0

/-- WS-UC UC9: the admission word of a refused carve.  No aligned index is this
word (`untypedRetypeIndexW_ne_refused`): an admitted carve ends inside its
untyped, whose size is a word. -/
def carveRefusedIndex : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- A carve that fits starts below the last word. -/
theorem carveFits_aligned_ne_refused {ty : KernelObjectType} {size : Nat} {ut : UntypedObject}
    {idx : UInt64} (h : carveFits ty size 1 ut idx = true) :
    alignedCarveIndexAt ty (UInt64.ofNat size) ut idx ≠ carveRefusedIndex := by
  unfold carveFits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨-, -⟩, ⟨⟨⟨⟨hs0, -⟩, hir⟩, hpr⟩, hc⟩⟩ := h
  unfold alignedCarveIndexAt carveRefusedIndex
  generalize carvePadWord ut.regionBase.word idx (carveAlignmentWord ty (UInt64.ofNat size)) = p at *
  generalize UInt64.ofNat size = s at *
  generalize ut.regionSizeWord = r at *
  have hs : 0 < s.toNat := by
    have : s.toNat ≠ 0 := fun e => hs0 (UInt64.toNat_inj.mp (by simpa using e))
    omega
  have hir' := UInt64.le_iff_toNat_le.mp hir
  have hpr' := UInt64.le_iff_toNat_le.mp hpr
  rw [UInt64.toNat_sub_of_le _ _ hir] at hpr'
  have hc' := UInt64.le_iff_toNat_le.mp hc
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ hpr, UInt64.toNat_sub_of_le _ _ hir,
    UInt64.toNat_ofNat'] at hc'
  have hge : s.toNat ≤ r.toNat - idx.toNat - p.toNat := by
    have := (Nat.le_div_iff_mul_le hs).mp (by simpa using hc')
    omega
  intro e
  have e' := congrArg UInt64.toNat e
  rw [UInt64.toNat_add] at e'
  have hr : r.toNat < 2 ^ 64 := r.toNat_lt
  simp at e'
  omega

/-- An admitted carve's index word is no refusal. -/
theorem untypedRetypeIndexW_ne_refused {st : SystemState} {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {k n : Nat}
    (h : untypedRetypeAdmittedCode st src dst childId k n = true) :
    untypedRetypeIndexW st src k n ≠ carveRefusedIndex := by
  unfold untypedRetypeAdmittedCode at h
  unfold untypedRetypeIndexW
  cases hL : SystemState.lookupSlotCap st src with
  | none => rw [hL] at h; simp at h
  | some utCap =>
    rw [hL] at h
    cases hT : utCap.target with
    | object untypedId =>
      cases hU : st.getUntyped? untypedId with
      | none => simp [hT, hU] at h
      | some ut =>
        simp only [hT, hU, Bool.and_eq_true] at h
        have hFit := h.2.2
        rw [untypedStageAdmittedW_size _ _ _ _ _ _ _ _ _ _ _
          (CarveRequest.sizeFitsW_eq _ _) CarveRequest.sizeWordW_eq_ofNat] at hFit
        unfold untypedStageAdmitted at hFit
        simp only [Bool.and_eq_true] at hFit
        simp only [hT, hU, CarveRequest.sizeWordW_eq_ofNat (carveFits_size_lt hFit.2)]
        exact carveFits_aligned_ne_refused hFit.2
    | _ => simp [hT] at h

/-- WS-UC UC9: **the carve's admission as its index word**: the aligned index
where the carve is admitted, `carveRefusedIndex` where it is refused.  Out of
line, so the carve's writes take the word it returns as data: an index
the compiler can neither fold nor move above the test that produced it.  It
takes the slots' words, so a caller that names them builds no address. -/
@[noinline] def untypedRetypeAdmittedIndexWords (st : SystemState) (srcCnode : SeLe4n.ObjId)
    (srcSlot : SeLe4n.Slot) (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot)
    (childId : SeLe4n.ObjId) (k n : Nat) : UInt64 :=
  if untypedRetypeAdmittedCode st ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩ childId k n then
    untypedRetypeIndexW st ⟨srcCnode, srcSlot⟩ k n
  else carveRefusedIndex

/-- `untypedRetypeAdmittedIndexWords` of two slot addresses. -/
@[inline] def untypedRetypeAdmittedIndexW (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) : UInt64 :=
  untypedRetypeAdmittedIndexWords st src.cnode src.slot dst.cnode dst.slot childId k n

/-- The index word unfolded to the admission's test. -/
theorem untypedRetypeAdmittedIndexW_eq_ite (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) :
    untypedRetypeAdmittedIndexW st src dst childId k n =
      if untypedRetypeAdmittedCode st src dst childId k n then untypedRetypeIndexW st src k n
      else carveRefusedIndex := rfl

/-- The index word is no refusal exactly where the carve is admitted. -/
theorem untypedRetypeAdmittedIndexW_ne_iff (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) :
    untypedRetypeAdmittedIndexW st src dst childId k n ≠ carveRefusedIndex ↔
      untypedRetypeAdmittedCode st src dst childId k n = true := by
  rw [untypedRetypeAdmittedIndexW_eq_ite]
  by_cases h : untypedRetypeAdmittedCode st src dst childId k n = true
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => untypedRetypeIndexW_ne_refused h⟩
  · rw [ite_eq_right h]; exact ⟨fun hne => absurd rfl hne, fun h' => absurd h' h⟩

/-- An admitted carve's index word is its aligned index. -/
theorem untypedRetypeAdmittedIndexW_of_admitted {st : SystemState} {src dst : CSpaceAddr}
    {childId : SeLe4n.ObjId} {k n : Nat}
    (h : untypedRetypeAdmittedCode st src dst childId k n = true) :
    untypedRetypeAdmittedIndexW st src dst childId k n = untypedRetypeIndexW st src k n := by
  rw [untypedRetypeAdmittedIndexW_eq_ite, ite_eq_left h]

theorem untypedRetypeAdmittedCode_eq (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) :
    untypedRetypeAdmittedCode st src dst childId req.kindWord req.sizeWord =
      untypedRetypeAdmittedAt st src dst childId req := by
  conv => rhs; rw [← CarveRequest.ofWords_words dom0 core0 req]
  unfold untypedRetypeAdmittedCode untypedRetypeAdmittedAt
  simp only [untypedStageAdmittedW_size _ _ _ _ _ _ _ _ _ _ _
    (CarveRequest.sizeFitsW_eq _ _) CarveRequest.sizeWordW_eq_ofNat]
  simp only [← CarveRequest.heapAdmittedW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    ← CarveRequest.objectTypeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    ← CarveRequest.sizeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0)]
  cases SystemState.lookupSlotCap st src with
  | none => rfl
  | some utCap =>
    cases utCap.target with
    | object untypedId => cases st.getUntyped? untypedId <;> rfl
    | _ => rfl

theorem untypedRetypePerformCode_eq_words (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState)
    (hAdm : untypedRetypeAdmittedCode st ⟨srcCnode, srcSlot⟩ ⟨dstCnode, dstSlot⟩ childId k n
      = true) :
    untypedRetypePerformCode srcCnode srcSlot dstCnode dstSlot childId k n dom core
        (untypedRetypeIndexW st ⟨srcCnode, srcSlot⟩ k n) st
        (untypedRetypeAdmittedCode_room hAdm) =
      untypedRetypePerformWords srcCnode srcSlot dstCnode dstSlot childId
        (CarveRequest.ofWords k n dom core) st := by
  unfold untypedRetypePerformCode untypedRetypePerformWords untypedRetypeIndexW
  simp only [CarveRequest.storedW_eq, ← storedState_eq_room]
  unfold untypedRetypeAdmittedCode at hAdm
  cases hL : SystemState.lookupSlotCap st ⟨srcCnode, srcSlot⟩ with
  | none => rfl
  | some utCap =>
    rw [hL] at hAdm
    cases hT : utCap.target with
    | object untypedId =>
      cases hU : st.getUntyped? untypedId with
      | none => simp only [hT, hU]
      | some ut =>
        simp only [hT, hU, Bool.and_eq_true] at hAdm
        have hFit := hAdm.2.2
        rw [untypedStageAdmittedW_size _ _ _ _ _ _ _ _ _ _ _
          (CarveRequest.sizeFitsW_eq _ _) CarveRequest.sizeWordW_eq_ofNat] at hFit
        unfold untypedStageAdmitted at hFit
        simp only [Bool.and_eq_true] at hFit
        have hIdx := alignedCarveIndexWord_toNat hFit.2
        rw [retypeFreeIndexWord_toNat] at hIdx
        have hSz := CarveRequest.sizeWordW_toNat (carveFits_size_lt hFit.2)
        have hW : CarveRequest.sizeWordW k n = UInt64.ofNat (CarveRequest.sizeW k n) := by
          rw [← hSz, UInt64.ofNat_toNat]
        have hIdxW : (alignedCarveIndexAt (CarveRequest.objectTypeW k) (CarveRequest.sizeWordW k n)
            ut (retypeFreeIndexWord st ⟨srcCnode, srcSlot⟩ utCap)).toNat =
            alignedCarveIndex (CarveRequest.objectTypeW k) (CarveRequest.sizeW k n) ut
              (retypeFreeIndex st ⟨srcCnode, srcSlot⟩ utCap) := by
          rw [hW]; exact hIdx
        have hF : (fun c : CNode => c.setFreeIndexCellsWord srcSlot
            (alignedCarveIndexAt (CarveRequest.objectTypeW k) (CarveRequest.sizeWordW k n) ut
              (retypeFreeIndexWord st ⟨srcCnode, srcSlot⟩ utCap) + CarveRequest.sizeWordW k n)) =
            (·.setFreeIndexCells srcSlot (alignedCarveIndex (CarveRequest.objectTypeW k)
              (CarveRequest.sizeW k n) ut (retypeFreeIndex st ⟨srcCnode, srcSlot⟩ utCap) +
              CarveRequest.sizeW k n)) := by
          funext c
          rw [CNode.setFreeIndexCells_eq_word, UInt64.ofNat_add, ← hIdxW, UInt64.ofNat_toNat, hW]
        simp only [hT, hU, hIdxW, hSz, hF, CarveRequest.storeCapW_eq, CarveRequest.carveIndex,
          ← CarveRequest.objectTypeW_eq k n dom core,
          ← CarveRequest.sizeW_eq k n dom core, CarveRequest.objectW_eq k n dom core,
          untypedNextFrameW_eq,
          ← CarveRequest.scrubAtW_eq k n dom core, ← CarveRequest.insertCapW_eq k n dom core]
    | _ => simp only [hT]

/-- **The compiled carve's writes are the carve's**, given the request's
words, wherever the carve is admitted (the only place its writes run). -/
theorem untypedRetypePerformCode_eq (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) (st : SystemState)
    (hAdm : untypedRetypeAdmittedAt st src dst childId req = true) :
    untypedRetypePerformCode src.cnode src.slot dst.cnode dst.slot childId req.kindWord
        req.sizeWord (req.domainWord dom0) (req.coreWord core0)
        (untypedRetypeIndexW st src req.kindWord req.sizeWord) st
        (untypedRetypeAdmittedCode_room
          (by rw [untypedRetypeAdmittedCode_eq st src dst childId dom0 core0 req]; exact hAdm)) =
      untypedRetypePerformAt src dst childId req st := by
  rw [untypedRetypePerformCode_eq_words _ _ _ _ _ _ _ _ _ _
      (by rw [← untypedRetypeAdmittedCode_eq st src dst childId dom0 core0 req] at hAdm
          exact hAdm),
    CarveRequest.ofWords_words, untypedRetypePerformAt_eq_words]

/-- **`untypedRetypeRefusalWith` read off the request's words.** -/
@[inline] def untypedRetypeRefusalCode (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (k n : Nat) : KernelError :=
  untypedRetypeRefusalWith st src dst childId (CarveRequest.heapAdmittedW st childId k n)
    (CarveRequest.objectTypeW k) (CarveRequest.sizeW k n)

theorem untypedRetypeRefusalCode_eq (st : SystemState) (src dst : CSpaceAddr)
    (childId : SeLe4n.ObjId) (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) :
    untypedRetypeRefusalCode st src dst childId req.kindWord req.sizeWord =
      untypedRetypeRefusalWith st src dst childId (req.heapAdmitted st childId)
        req.objectType req.size := by
  conv => rhs; rw [← CarveRequest.ofWords_words dom0 core0 req]
  unfold untypedRetypeRefusalCode
  rw [CarveRequest.heapAdmittedW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    CarveRequest.objectTypeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0),
    CarveRequest.sizeW_eq req.kindWord req.sizeWord (req.domainWord dom0)
      (req.coreWord core0)]

/-- The carve's heap check, read off the request's words. -/
theorem CarveRequest.heapAdmittedW_words (st : SystemState) (childId : SeLe4n.ObjId)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId) (req : CarveRequest) :
    CarveRequest.heapAdmittedW st childId req.kindWord req.sizeWord =
      req.heapAdmitted st childId := by
  rw [CarveRequest.heapAdmittedW_eq req.kindWord req.sizeWord (req.domainWord dom0)
    (req.coreWord core0), CarveRequest.ofWords_words]

/-- **One carve as compiled**: the compiled admission, writes and refusal
(`untypedRetypeAdmittedCode`, `untypedRetypePerformCode`,
`untypedRetypeRefusalCode`) at the request's own words.  A thread request's
domain and core are its own; any other kind carries none, so the defaults
below are never read. -/
noncomputable def untypedRetypeObjectCode (src : CSpaceAddr) (childId : SeLe4n.ObjId)
    (dst : CSpaceAddr) (req : CarveRequest) : Kernel Unit :=
  fun st =>
    let idxW := untypedRetypeAdmittedIndexW st src dst childId req.kindWord req.sizeWord
    if h : idxW ≠ carveRefusedIndex then
      .ok ((), untypedRetypePerformCode src.cnode src.slot dst.cnode dst.slot childId
        req.kindWord req.sizeWord (req.domainWord default) (req.coreWord default) idxW st
        (untypedRetypeAdmittedCode_room
          ((untypedRetypeAdmittedIndexW_ne_iff st src dst childId _ _).mp h)))
    else
      .error (untypedRetypeRefusalCode st src dst childId req.kindWord req.sizeWord)

/-- **The carve runs as compiled**: `untypedRetypeObject` (whose Nat
arithmetic is proof-only) is its compiled form, so every caller runs the
kernel's own word checks and writes. -/
@[csimp] theorem untypedRetypeObject_eq_code :
    @untypedRetypeObject = @untypedRetypeObjectCode := by
  funext src childId dst req st
  unfold untypedRetypeObject untypedRetypeObjectCode
  have hE := untypedRetypeAdmittedCode_eq st src dst childId default default req
  rw [untypedRetypeRefusalCode_eq st src dst childId default default req]
  have hI := untypedRetypeAdmittedIndexW_ne_iff st src dst childId req.kindWord req.sizeWord
  dsimp only
  by_cases hA : untypedRetypeAdmittedAt st src dst childId req = true
  · have hC : untypedRetypeAdmittedCode st src dst childId req.kindWord req.sizeWord = true :=
      hE ▸ hA
    have hP := untypedRetypePerformCode_eq src dst childId default default req st hA
    rw [ite_eq_left hA, dite_eq_left (hI.mpr hC)]
    rw [← hP]
    have hPc : ∀ (a b : UInt64) (_ : a = b) p q,
        untypedRetypePerformCode src.cnode src.slot dst.cnode dst.slot childId req.kindWord
            req.sizeWord (req.domainWord default) (req.coreWord default) a st p =
          untypedRetypePerformCode src.cnode src.slot dst.cnode dst.slot childId req.kindWord
            req.sizeWord (req.domainWord default) (req.coreWord default) b st q := by
      intro a b e p q; subst e; rfl
    rw [hPc _ _ (untypedRetypeAdmittedIndexW_of_admitted hC) _ _]
  · rw [ite_eq_right hA, dite_eq_right (fun h => hA (hE ▸ hI.mp h))]
