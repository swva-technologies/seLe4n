-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.ScrubAndUntyped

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
          machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
          physicalWritesDrained := false }
  | .pageTable =>
      { st with
          machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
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
  cases req <;> rfl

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

/-- `CarveRequest.objectImpl` of the words: the object built with its cells, out of
line, so the carve's new cells are built here alone. -/
@[noinline] def CarveRequest.objectW (childId : SeLe4n.ObjId) (ut : UntypedObject)
    (idx k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId) :
    KernelObject :=
  match k with
  | 0 => .frame (untypedNextFrame ut idx)
  | 1 => .untyped (untypedNextChild ut idx n)
  | 2 => (KernelObject.vspaceRoot (untypedNextVSpaceRoot ut idx)).unshareFresh
  | 3 => .pageTable (untypedNextPageTable ut idx)
  | 4 => (KernelObject.tcb (carvedTcb childId dom core)).unshareFresh
  | 5 => (KernelObject.endpoint (({} : Endpoint))).unshareFresh
  | 6 => (KernelObject.notification ({ state := .idle } : Notification)).unshareFresh
  | 7 => .cnode (carvedCNode (min n maxCSpaceDepth))
  | 8 => .reply (SeLe4n.Kernel.Reply.empty (SeLe4n.ReplyId.ofObjId childId))
  | 10 => .asidPool { slot := n, entries := AsidPoolTable.freshPool asidPoolSize (SeLe4n.WordVec.fits_of_le (by decide)) }
  | _ => .schedContext (SeLe4n.Kernel.SchedContext.empty (SeLe4n.SchedContextId.ofObjId childId))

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
          machine := SeLe4n.zeroMemoryRange st.machine base SeLe4n.pageBytes
          physicalWrites := st.physicalWrites.pushAfter st.physicalWritesDrained
            (SeLe4n.Kernel.Architecture.PhysicalWrite.zeroPage base)
          physicalWritesDrained := false }
  | _ => st

/-- `CarveRequest.heapAdmitted` of the words. -/
@[inline] def CarveRequest.heapAdmittedW (st : SystemState) (childId : SeLe4n.ObjId) (k n : Nat) :
    Bool :=
  decide (retypeHeapReserveBytes +
      (match k with
       | 2 => carvedVSpaceRootHeapBytes
       -- `carvedPageTableHeapBytes` (`carvedPageTableHeapBytes_eq`), as a literal
       | 3 => 13312
       | 4 => carvedTcbHeapBytes
       | 7 => carvedObjectHeapBytes + cnodeSlotHeapBytes * 2 ^ (min n maxCSpaceDepth)
       | 10 => carvedAsidPoolHeapBytes
       | _ => carvedObjectHeapBytes)
      ≤ st.machine.kernelHeapFreeBytes) && st.objects.fits childId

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
    (idx : Nat) :
    CarveRequest.objectW childId ut idx k n dom core =
      (CarveRequest.ofWords k n dom core).object childId ut idx := by
  rw [CarveRequest.object_eq_impl]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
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
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | _ + 11 => rfl

end CarveWords

/-- **`untypedRetypePerformWords` read off the request's words**, so no request
is built: the compiled carve's writes.  WS-UC UC6: the child's id has a slot
(`hRoom`, from the carve's admission, `untypedRetypeAdmittedCode_room`), so the
object is stored without growing the store (`storedStateRoom`). -/
def untypedRetypePerformCode (srcCnode : SeLe4n.ObjId) (srcSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (childId : SeLe4n.ObjId)
    (k n : Nat) (dom : SeLe4n.DomainId) (core : SeLe4n.Kernel.Concurrency.CoreId)
    (st : SystemState) (hRoom : childId.val < st.objects.capacity) : SystemState :=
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
        let idxW := alignedCarveIndexAt (CarveRequest.objectTypeW k) sizeW ut
          (retypeFreeIndexWord st ⟨srcCnode, srcSlot⟩ utCap)
        let idx := idxW.toNat
        let newObj := CarveRequest.objectW childId ut idx k n dom core
        let base := (untypedNextFrame ut idx).base
        let isDevice := ut.isDevice
        let st2 := storedStateRoom childId newObj st hRoom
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
    untypedRetypePerformCode srcCnode srcSlot dstCnode dstSlot childId k n dom core st
        (untypedRetypeAdmittedCode_room hAdm) =
      untypedRetypePerformWords srcCnode srcSlot dstCnode dstSlot childId
        (CarveRequest.ofWords k n dom core) st := by
  unfold untypedRetypePerformCode untypedRetypePerformWords
  simp only [← storedState_eq_room]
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
          ← CarveRequest.sizeW_eq k n dom core, ← CarveRequest.objectW_eq k n dom core,
          ← CarveRequest.scrubAtW_eq k n dom core, ← CarveRequest.insertCapW_eq k n dom core]
    | _ => simp only [hT]

/-- **The compiled carve's writes are the carve's**, given the request's
words, wherever the carve is admitted (the only place its writes run). -/
theorem untypedRetypePerformCode_eq (src dst : CSpaceAddr) (childId : SeLe4n.ObjId)
    (dom0 : SeLe4n.DomainId) (core0 : SeLe4n.Kernel.Concurrency.CoreId)
    (req : CarveRequest) (st : SystemState)
    (hAdm : untypedRetypeAdmittedAt st src dst childId req = true) :
    untypedRetypePerformCode src.cnode src.slot dst.cnode dst.slot childId req.kindWord
        req.sizeWord (req.domainWord dom0) (req.coreWord core0) st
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
    if h : untypedRetypeAdmittedCode st src dst childId req.kindWord req.sizeWord = true then
      .ok ((), untypedRetypePerformCode src.cnode src.slot dst.cnode dst.slot childId
        req.kindWord req.sizeWord (req.domainWord default) (req.coreWord default) st
        (untypedRetypeAdmittedCode_room h))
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
  by_cases hA : untypedRetypeAdmittedAt st src dst childId req = true
  · rw [ite_eq_left hA, dite_eq_left (hE ▸ hA),
      untypedRetypePerformCode_eq src dst childId default default req st hA]
  · rw [ite_eq_right hA, dite_eq_right (by rw [hE]; exact hA)]
