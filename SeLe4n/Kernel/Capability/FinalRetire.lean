-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Lifecycle.Operations.CarvedObjectErase
import SeLe4n.Kernel.Capability.AsidPoolDelete
import SeLe4n.Model.CapabilityFinality
import SeLe4n.Kernel.Architecture.PageTeardownClears
import SeLe4n.Kernel.Architecture.InterruptMask

/-!
# Retiring an object with its final capability

WS-ZA ZA5.4 part 21 (plan D2).  seL4's `cteDelete` runs `finaliseCap` on a
capability when `isFinalCapability` holds, and the object goes with its last
capability.  For the four memory kinds a carve makes — a frame, a page table,
an address-space root and an untyped — the finalisation is the unmap and
detach the teardown already does (`finaliseDestroyedCapabilities`); this module
is what follows it: the object leaves the store (`retireCarvedObject`, the
store's one erase of a carved object).

**The passive kernel kinds** (part 22, `v0.36.133`).  An endpoint, a
notification, a reply or a CNode goes the same way when seL4's `finaliseCap`
would have nothing to cancel (`passiveObjectQuiescent`, read off the object's
own links); it leaves the store
(`eraseRetiredObject`).  No object names a quiescent one by id under the reachable invariants
(`passiveObjectQuiescent.namedByNone`), so the guard walks no object table.  One
that fails either check outlives its last capability, recorded; its
finalisation (`finaliseFinalObject`) is what brings it here.

**What is decided before the slot is emptied** (`slotRetireTarget`): the
capability names the object (`Capability.namedObject`), the capability is final
(`SystemState.capIsFinal`, read from the slot's four link words), and the
object is retirable (`retirableKind`): a frame, a page table, a root, an
untyped, or a passive kernel kind.  Under the capability bundle a final capability
is the only slot naming its object (`capIsFinal_iff_capFinalSpec`), so once the
slot is emptied no slot names it.

**What the proofs record of a carve.**  seL4 records nothing in an untyped
but its capability's free index: a carved object is found through the mapping
database alone.  Here too the compiled kernel records nothing; the proofs keep
which untyped each object was carved from beside the derivation tree
(`CapDerivationTree.carves`), and the capability bundle reads it: every recorded
object is in the store (`TreeShapeOver.childLive`), is recorded once
(`childUnique`), and is named by some slot or marked lost (`recordedNamed`).  A
delete marks the object its capability was the last to name before it empties
the slot (`SystemState.loseCarve`), and retiring the object takes it out of the
records, its recorder adopting its children as seL4's mapping database splices
a deleted node's children into its parent (`SystemState.retireCarve`).

**An object the finalisation leaves in use** outlives its last capability: it
stays recorded and lost, and its id range is marked (`strandFinalObject`,
`ObjIdPool.stranded`), so no untyped of the range is reset while it lives
(`retypeResetAdmitted`) and no carve is handed its memory.  An ASID pool uses
none of the memory it was carved from, so it leaves the records instead and
its untyped can be reset.

**An address-space root** leaves the ASID table with it (`retireCarvedObject`
erases its entry and records the ASID's invalidation), and its ASID gets one
acknowledged `.aside1` round (`asidReleaseRound`): a PE
that still holds the root's table in `TTBR0_EL1` leaves it before the next
carve can hand that page out.

The erase needs no headroom in the object table: it writes the target's own
slot in place, so the retire never refuses.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- ============================================================================
-- §3  What a final delete retires, and the retire
-- ============================================================================

/-- **Whether the object at `x` is one a final delete retires**: a frame, a
page table, an address-space root, an untyped, or one of the four passive kernel kinds (an endpoint, a notification,
a reply or a CNode), which the retire takes out only while it is quiescent
(`passiveObjectQuiescent`), or a thread or a scheduling context,
which the retire takes out only once the finalisation has left it detached
(`schedulingObjectRetirable`). -/
@[inline] def retirableKind (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  match st.getObjectType? x with
  | some .frame | some .pageTable | some .vspaceRoot => true
  | some .endpoint | some .notification | some .reply | some .cnode => true
  | some .tcb | some .schedContext => true
  | some .untyped => true
  | some .asidPool => true
  | _ => false

/-- **Whether a capability claiming kind `k` retires the object at `x`**: `x`
is retirable and of that kind, as seL4's `finaliseCap` acts on the object a
capability's type names and on no other. -/
@[inline] def retirableAs (st : SystemState) (x : SeLe4n.ObjId) (k : KernelObjectType) : Bool :=
  match st.getObjectType? x with
  | some t => t == k && retirableKind st x
  | none => false

/-- `retirableAs` read as a conjunction: the object at `x` is retirable and of
kind `k`. -/
theorem retirableAs_eq_true {st : SystemState} {x : SeLe4n.ObjId} {k : KernelObjectType} :
    retirableAs st x k = true ↔ retirableKind st x = true ∧ st.getObjectType? x = some k := by
  unfold retirableAs
  cases h : st.getObjectType? x with
  | none => simp
  | some t => simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩

/-- **Whether an interrupt handler capability for line `l` retires its node**:
the node is in the board's reserved range, so its retire is the line's
(`retireIrqNode`, seL4's `deletedIRQHandler`), which writes no object, and the
node is retirable. -/
noncomputable def retirableIrqNode (st : SystemState) (l : UInt64) : Bool :=
  isIrqNodeObjId InterruptLineSet.capacity (irqNodeIdW l) && retirableKind st (irqNodeIdW l)

/-- A line word's node is in the reserved range exactly when the board can have
the line. -/
theorem isIrqNodeObjId_irqNodeIdW (l : UInt64) :
    isIrqNodeObjId InterruptLineSet.capacity (irqNodeIdW l) = decide (l < 320) := by
  have h := l.toNat_lt
  have hl : (l < 320) ↔ l.toNat < 320 := UInt64.lt_iff_toNat_lt
  have hw : (irqNodeIdW l).toNat = if l.toNat < 4294938618 then 0x7006 + l.toNat else 0 := by
    rw [irqNodeIdW_eq, irqNodeId_eq_impl]; unfold irqNodeIdImpl
    by_cases hn : l.toNat < 4294938618
    · rw [ite_eq_left hn, ite_eq_left hn]
      show (0x7006 + UInt32.ofNat l.toNat).toNat = _
      have h0 : (0x7006 : UInt32).toNat = 0x7006 := rfl
      rw [UInt32.toNat_add, UInt32.toNat_ofNat', h0]; omega
    · rw [ite_eq_right hn, ite_eq_right hn]; rfl
  rw [Bool.eq_iff_iff]
  simp only [isIrqNodeObjId, Bool.and_eq_true, decide_eq_true_eq, hw, hl, irqNodeIdBase,
    show InterruptLineSet.capacity = 320 from rfl]
  split <;> omega

/-- `retirableIrqNode` as compiled: the range test on the line's word. -/
@[inline] def retirableIrqNodeW (st : SystemState) (l : UInt64) : Bool :=
  decide (l < 320) && retirableKind st (irqNodeIdW l)

@[csimp] theorem retirableIrqNode_eq_w : @retirableIrqNode = @retirableIrqNodeW := by
  funext st l; unfold retirableIrqNode retirableIrqNodeW; rw [isIrqNodeObjId_irqNodeIdW]

/-- **The object the capability in slot `slot` of `cnode` takes with it**, as a
word (the id of `x`, or `0` for none), read before the slot is emptied: the
capability names `x` (`Capability.namedObject`: by `.object`, a reply
capability's reply, an ASID pool capability's pool object), `x` is retirable, and
the capability is final (`SystemState.capIsFinal`).

As seL4's `finaliseCap` dispatches on the capability's type, each type retires
only the kind of object it names: a reply capability a reply, a CNode-slot
capability a CNode, an ASID pool capability an ASID pool, and an interrupt
handler capability only its line's node, whose retire clears the handler and
writes no object (`retireIrqNode`).  An `.object` capability is typed by the
object it names, so a page table, a frame or a root is retired only through its
own capability, after the finalisation has detached or unmapped what it held
(`slotRetireTarget_kind`). -/
@[inline] def slotRetireTarget (st : SystemState) (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot) : UInt32 :=
  match st.slotCapAt ⟨cnode, slot⟩ with
  | some c =>
    match c.target with
    | .object x => if retirableKind st x && st.capIsFinal cnode slot then x.word else 0
    | .replyCap r =>
      if retirableAs st r.toObjId .reply && st.capIsFinal cnode slot then r.toObjId.word else 0
    | .auditTrail _ => 0
    | .schedControl _ => 0
    | .irqControl _ => 0
    | .asidControl _ => 0
    | .asidPool p => if retirableAs st p .asidPool && st.capIsFinal cnode slot then p.word else 0
    | .irqHandler l =>
      if retirableIrqNode st l && st.capIsFinal cnode slot then (irqNodeIdW l).word
      else 0
  | none => 0

/-- **Whether destroying `cap`, held in slot `slot` of `cnode`, retires
nothing**: the check a delete's fast path asks of the capability it read
(`slotFinalObject_eq_zero_iff`): the capability is not the last to an object. -/
@[inline] def capabilityRetiresNothing (st : SystemState) (cnode : SeLe4n.ObjId)
    (slot : SeLe4n.Slot) (cap : Capability) : Bool :=
  cap.namedWord == 0 || !st.capIsFinal cnode slot

theorem slotFinalObject_eq_zero_iff {st : SystemState} {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} {cap : Capability} (h : st.slotCapAt ⟨cnode, slot⟩ = some cap) :
    st.slotFinalObject cnode slot = 0 ↔ capabilityRetiresNothing st cnode slot cap = true := by
  unfold SystemState.slotFinalObject capabilityRetiresNothing
  rw [h]
  by_cases hz : cap.namedWord = 0 <;> cases st.capIsFinal cnode slot <;> simp [hz]

/-- **What a nonzero retire word names**: the slot's capability names the
target (`Capability.namedObject`: by `.object`, as a reply capability's reply,
or as an ASID pool capability's pool object), and the capability is final as the
store reads it (`SystemState.capIsFinal`). -/
theorem slotRetireTarget_names {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hT : slotRetireTarget st cnode slot ≠ 0) :
    ∃ c, st.slotCapAt ⟨cnode, slot⟩ = some c ∧
      c.namedObject = some (⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId) ∧
      st.capIsFinal cnode slot = true := by
  unfold slotRetireTarget at hT ⊢
  cases hL : st.slotCapAt ⟨cnode, slot⟩ with
  | none => rw [hL] at hT; exact absurd rfl hT
  | some c =>
    rw [hL] at hT
    dsimp only at hT ⊢
    cases hTg : c.target with
    | object x =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg], hc.2⟩
      · exact absurd rfl hT
    | replyCap r =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg], hc.2⟩
      · exact absurd rfl hT
    | auditTrail _ => rw [hTg] at hT; exact absurd rfl hT
    | schedControl _ => rw [hTg] at hT; exact absurd rfl hT
    | irqControl _ => rw [hTg] at hT; exact absurd rfl hT
    | asidControl _ => rw [hTg] at hT; exact absurd rfl hT
    | asidPool _ =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg], hc.2⟩
      · exact absurd rfl hT
    | irqHandler l =>
      rw [hTg] at hT
      dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]
        simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, by unfold Capability.namedObject; rw [hTg], hc.2⟩
      · exact absurd rfl hT

/-- **The retire target is the final object** wherever it is not `0`. -/
theorem slotRetireTarget_eq_final {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hT : slotRetireTarget st cnode slot ≠ 0) :
    slotRetireTarget st cnode slot = st.slotFinalObject cnode slot := by
  obtain ⟨c, hc, hn, hf⟩ := slotRetireTarget_names hT
  have hw := Capability.namedWord_of_namedObject hn
  unfold SystemState.slotFinalObject
  rw [hc]
  simp only [hw, hf, ite_true]
  rw [ite_eq_right (by simpa using hT)]

/-- A capability that is not the last to an object retires nothing. -/
theorem slotRetireTarget_eq_zero_of_final {st : SystemState} {cnode : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} (h : st.slotFinalObject cnode slot = 0) :
    slotRetireTarget st cnode slot = 0 :=
  Decidable.byContradiction fun hT => hT ((slotRetireTarget_eq_final hT).trans h)

/-- **The kind a final delete retires is the kind its capability names**, as
seL4's `finaliseCap` dispatches on the capability's type: the target was named
by an `.object` capability, or is a reply, a CNode or an ASID pool named by a
capability of that type, or is an interrupt node in the board's reserved range
(whose retire is its line's, `retireIrqNode`); and the capability is final. -/
theorem slotRetireTarget_kind {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hT : slotRetireTarget st cnode slot ≠ 0) :
    ∃ c, st.slotCapAt ⟨cnode, slot⟩ = some c ∧ st.capIsFinal cnode slot = true ∧
      (c.target = .object ((⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)) ∨
        st.getObjectType? ((⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)) = some .reply ∨
        st.getObjectType? ((⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)) = some .cnode ∨
        st.getObjectType? ((⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)) =
          some .asidPool ∨
        isIrqNodeObjId InterruptLineSet.capacity
          ((⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)) = true) := by
  unfold slotRetireTarget at hT ⊢
  cases hL : st.slotCapAt ⟨cnode, slot⟩ with
  | none => rw [hL] at hT; exact absurd rfl hT
  | some c =>
    rw [hL] at hT
    dsimp only at hT ⊢
    cases hTg : c.target with
    | object x =>
      rw [hTg] at hT; dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]; simp only [Bool.and_eq_true] at hc
        exact ⟨c, rfl, hc.2, .inl (by rw [hTg])⟩
      · exact absurd rfl hT
    | replyCap r =>
      rw [hTg] at hT; dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]; simp only [retirableAs_eq_true, Bool.and_eq_true] at hc
        exact ⟨c, rfl, hc.2, .inr (.inl (by exact hc.1.2))⟩
      · exact absurd rfl hT
    | asidPool p =>
      rw [hTg] at hT; dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]; simp only [retirableAs_eq_true, Bool.and_eq_true] at hc
        exact ⟨c, rfl, hc.2, .inr (.inr (.inr (.inl (by exact hc.1.2))))⟩
      · exact absurd rfl hT
    | irqHandler l =>
      rw [hTg] at hT; dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]; simp only [retirableIrqNode, Bool.and_eq_true] at hc
        exact ⟨c, rfl, hc.2, .inr (.inr (.inr (.inr (by exact hc.1.1))))⟩
      · exact absurd rfl hT
    | auditTrail _ => rw [hTg] at hT; exact absurd rfl hT
    | schedControl _ => rw [hTg] at hT; exact absurd rfl hT
    | irqControl _ => rw [hTg] at hT; exact absurd rfl hT
    | asidControl _ => rw [hTg] at hT; exact absurd rfl hT

/-- **A page table is retired only through its own capability**: a nonzero
retire word naming a page table outside the interrupt nodes' range was read off
a final `.object` capability to it (`slotRetireTarget_kind`). -/
theorem slotRetireTarget_pageTable {st : SystemState} {cnode : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    {pt : PageTableObject} (hT : slotRetireTarget st cnode slot ≠ 0)
    (hP : st.objects[(⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)]? =
      some (.pageTable pt))
    (hN : isIrqNodeObjId InterruptLineSet.capacity
      ((⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)) = false) :
    ∃ c, st.slotCapAt ⟨cnode, slot⟩ = some c ∧ st.capIsFinal cnode slot = true ∧
      c.target = .object ((⟨slotRetireTarget st cnode slot⟩ : SeLe4n.ObjId)) := by
  obtain ⟨c, hc, hF, hK⟩ := slotRetireTarget_kind hT
  refine ⟨c, hc, hF, ?_⟩
  simp only [SystemState.getObjectType?, hP, Option.map_some, Option.some.injEq] at hK
  rcases hK with h | h | h | h | h
  · exact h
  all_goals first | (rw [hN] at h; cases h) | cases h

/-- **The kind of object each thread space slot holds**, as seL4's
`tcb_cap_valid` types each TCB slot: the CSpace root slot a CNode, the VSpace
root slot an address-space root, the IPC buffer slot a frame and the
fault-handler slot an endpoint.  Each set's source check admits only that kind
(`cspaceRootSourceAdmitted`, `vspaceRootSourceAdmitted`,
`faultHandlerSourceAdmitted`, the buffer's frame check). -/
@[inline] def threadSlotKind (slot : SeLe4n.Slot) : KernelObjectType :=
  match slot.toNat with
  | 0 => .cnode
  | 1 => .vspaceRoot
  | 2 => .frame
  | _ => .endpoint

/-- No thread slot holds a page table. -/
theorem threadSlotKind_ne_pageTable (slot : SeLe4n.Slot) : threadSlotKind slot ≠ .pageTable := by
  unfold threadSlotKind; split <;> simp

/-- **The retire word of a thread space slot's old capability**: as
`slotRetireTarget`, for a final `.object` capability to an object of the kind
the slot holds (`threadSlotKind`), and nothing otherwise.  The space and buffer
sets retire through it, without the finalisation a delete runs, so it retires
only the kinds those sets finalise: never a page table, whose retire needs its
detach first (seL4's `finaliseCap` dispatching on the capability's type). -/
@[inline] def threadSlotRetireTarget (st : SystemState) (tcb : SeLe4n.ObjId) (slot : SeLe4n.Slot) : UInt32 :=
  match st.slotCapAt ⟨tcb, slot⟩ with
  | some c =>
    match c.target with
    | .object x =>
      if retirableAs st x (threadSlotKind slot) && st.capIsFinal tcb slot then x.word else 0
    | _ => 0
  | none => 0

/-- A thread slot's retire word is nothing or the slot's retire word. -/
theorem threadSlotRetireTarget_eq (st : SystemState) (tcb : SeLe4n.ObjId) (slot : SeLe4n.Slot) :
    threadSlotRetireTarget st tcb slot = 0 ∨
      threadSlotRetireTarget st tcb slot = slotRetireTarget st tcb slot := by
  unfold threadSlotRetireTarget slotRetireTarget
  cases st.slotCapAt ⟨tcb, slot⟩ with
  | none => exact .inl rfl
  | some c =>
    dsimp only
    cases c.target with
    | object x =>
      dsimp only
      by_cases h : (retirableAs st x (threadSlotKind slot) && st.capIsFinal tcb slot) = true
      · right
        rw [ite_eq_left h]
        simp only [Bool.and_eq_true, retirableAs_eq_true] at h
        rw [ite_eq_left (by simp [h.1.1, h.2])]
      · left; rw [ite_eq_right h]
    | _ => exact .inl rfl

/-- A thread slot retires only an object of the slot's kind. -/
theorem threadSlotRetireTarget_kind {st : SystemState} {tcb : SeLe4n.ObjId} {slot : SeLe4n.Slot}
    (hT : threadSlotRetireTarget st tcb slot ≠ 0) :
    st.getObjectType? ((⟨threadSlotRetireTarget st tcb slot⟩ : SeLe4n.ObjId)) =
      some (threadSlotKind slot) := by
  unfold threadSlotRetireTarget at hT ⊢
  cases hL : st.slotCapAt ⟨tcb, slot⟩ with
  | none => rw [hL] at hT; exact absurd rfl hT
  | some c =>
    rw [hL] at hT
    dsimp only at hT ⊢
    cases hTg : c.target with
    | object x =>
      rw [hTg] at hT; dsimp only at hT ⊢
      split at hT
      · next hc =>
        rw [ite_eq_left hc]; simp only [Bool.and_eq_true, retirableAs_eq_true] at hc
        exact hc.1.2
      · exact absurd rfl hT
    | _ => rw [hTg] at hT; exact absurd rfl hT

/-- **A thread slot's set retires no page table.** -/
theorem threadSlotRetireTarget_not_pageTable {st : SystemState} {tcb : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} (hT : threadSlotRetireTarget st tcb slot ≠ 0) (pt : PageTableObject) :
    st.objects[(⟨threadSlotRetireTarget st tcb slot⟩ : SeLe4n.ObjId)]? ≠
      some (.pageTable pt) := by
  intro h
  have hK := threadSlotRetireTarget_kind hT
  simp only [SystemState.getObjectType?, h, Option.map_some, Option.some.injEq] at hK
  exact threadSlotKind_ne_pageTable slot (by rw [← hK]; rfl)

/-- No thread slot holds an ASID pool. -/
theorem threadSlotKind_ne_asidPool (slot : SeLe4n.Slot) : threadSlotKind slot ≠ .asidPool := by
  unfold threadSlotKind; split <;> simp

/-- WS-SX SX53.4: **a thread slot's set retires no ASID pool**: the object it
names is of the slot's kind, and no thread slot holds a pool, so the retire
never runs a pool's delete. -/
theorem threadSlotRetireTarget_asidPoolAt? {st : SystemState} {tcb : SeLe4n.ObjId}
    {slot : SeLe4n.Slot} (hT : threadSlotRetireTarget st tcb slot ≠ 0) :
    st.asidPoolAt? (⟨threadSlotRetireTarget st tcb slot⟩ : SeLe4n.ObjId) = none := by
  refine SystemState.asidPoolAt?_eq_none_of st (fun p h => ?_)
  have hK := threadSlotRetireTarget_kind hT
  simp only [SystemState.getObjectType?, h, Option.map_some, Option.some.injEq] at hK
  exact threadSlotKind_ne_asidPool slot (by rw [← hK]; rfl)

-- ============================================================================
-- §3a  The passive kernel kinds
-- ============================================================================

/-- **Whether an IPC state, held as its two codes, names the object `x`**: a
thread blocked on `x` as an endpoint (sending, receiving or calling) or as a
notification.  A caller awaiting its reply (state `4` and above) names no
object here: seL4's MCS caller is blocked on its reply object, which its reply
link names, and the endpoint word its state keeps records the call and is read
by no operation and no invariant, so the endpoint is freed when its last
capability goes (seL4's `finaliseCap`).  On the codes, so no state is built
(`ThreadIpcState.ofCodes`: states `1` to `4` are on the object word itself). -/
@[inline] def ipcCodesName (objCode : UInt32) (stateCode : UInt64) (x : SeLe4n.ObjId) : Bool :=
  (stateCode == 1 || stateCode == 2 || stateCode == 3 || stateCode == 4) && objCode == x.word

/-- **Whether an object names `x` by its id outside a slot**: a thread blocked
on it (`ipcCodesName`), bound to it as its notification, or linked to it as
its reply (a caller's reply, a receiver's stashed reply); another reply's
stack link to it; a scheduling context whose reply stack it heads.  These are
every reference by id an endpoint, a notification, a reply or a CNode can have
in an object; a capability naming it lies in a slot, which finality reads.
The retire reads none of these: each is answered by the object's own links
under the reachable invariants (`passiveObjectQuiescent.namedByNone`). -/
@[inline] noncomputable def objectNamesById (o : KernelObject) (x : SeLe4n.ObjId) : Bool :=
  match o with
  | .tcb t =>
    ipcCodesName t.ipcObjectCode t.ipcStateCode x || SeLe4n.ObjId.linkIs t.boundNotificationCode x ||
      SeLe4n.ReplyId.linkIs t.replyObjectCode ⟨x.word⟩ || SeLe4n.ReplyId.linkIs t.pendingReceiveReplyCode ⟨x.word⟩
  | .reply r =>
    (match r.prev with | some p => p.toObjId == x | none => false) ||
      (match r.next with | some (.frame a) => a.toObjId == x | _ => false)
  | .schedContext sc => match sc.scReply with | some r => r.toObjId == x | none => false
  | _ => false

/-- **Whether the object at `x` is a passive kernel kind**: an endpoint, a
notification, a reply or a CNode. -/
@[inline] def passiveKindAt (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  match st.getObjectType? x with
  | some .endpoint | some .notification | some .reply | some .cnode => true
  | _ => false

/-- **Whether the passive object at `x` is quiescent**, so seL4's `finaliseCap`
on its last capability has nothing to cancel: an endpoint whose ring is
empty (`cancelAllIPC` wakes nobody); a notification with no waiter, no bound
thread and no bound scheduling context (`unbindMaybeNotification`,
`cancelAllSignals` and seL4-MCS's `schedContext_unbindNtfn` do nothing); a reply
with no caller, stashed by no receiver and with no stack link (`reply_remove`
does nothing; seL4 clears a reply's `replyTCB` before it frees it, and a
stashed reply's stasher is read through the reply's own record,
`SystemState.replyStashedAt`, one field and one thread); a CNode whose every
slot is empty (the zombie loop deletes nothing), read as its occupancy links
heading nowhere (`CNode.occHead`), one word.  These own-link reads are the
whole test: under the reachable invariants no object names a quiescent
passive object (`passiveObjectQuiescent.namedByNone`). -/
@[inline] def passiveObjectQuiescent (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  match st.getObject? x with
  | some (.endpoint ep) => ep.waitHeadCode == 0
  | some (.notification n) =>
    n.waitHeadCode == 0 && n.boundTCBCode == 0 && n.schedContextCode == 0
  | some (.reply r) =>
    r.callerCode == 0 && !st.replyStashedAt ⟨x.word⟩ r && r.prev.isNone && r.next.isNone
  | some (.cnode cn) => cn.occHead == 0
  | _ => false

-- ============================================================================
-- §3b  The thread and the scheduling context
-- ============================================================================

/-- **Whether the object at `x` is a thread or a scheduling context**, the two
kinds a final delete finalises before it retires them (part 24). -/
@[inline] def schedulingKindAt (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  match st.getObjectType? x with
  | some .tcb | some .schedContext => true
  | _ => false

/-- **Whether an object names the thread whose id is `v`** by id, on the codes,
so nothing is built.  Every link stores the id itself
(`SeLe4n.ThreadId.linkCode`, `0` naming none, read by `SeLe4n.ThreadId.linkIs`).  It names
the thread when it is a thread
linked to it in an endpoint queue, a notification queue, or a run queue,
donated a context it
owns, or blocked on a reply it answers; an endpoint or a notification whose
queue starts or ends at it, a notification bound to it; a reply whose caller it
is; a scheduling context bound to it.  Each link is read as its readers read
it: a run-queue neighbour code only through a core code naming a core
(`TCB.runLinkOn`), a binding's owner code only through a context code
(`SchedContextBinding.ofCodes`).  The retire reads none of these: under the
reachable invariants and the binding pair no object names a retirable thread
(`threadRetirable.namedByNone`). -/
@[inline] def objectNamesThread (o : KernelObject) (v : UInt32) : Bool :=
  match o with
  | .tcb t =>
    SeLe4n.ThreadId.linkIs t.waitNextCode ⟨v⟩ || SeLe4n.ThreadId.linkIs t.waitPrevCode ⟨v⟩ ||
      (decide (t.runCoreCode < Concurrency.numCores) &&
        (SeLe4n.ThreadId.linkIs t.runNextCode ⟨v⟩ || SeLe4n.ThreadId.linkIs t.runPrevCode ⟨v⟩)) ||
      (t.scBindingScCode != 0 && SeLe4n.ThreadId.linkIs t.scBindingOwnerCode ⟨v⟩)
  | .endpoint ep =>
    SeLe4n.ThreadId.linkIs ep.waitHeadCode ⟨v⟩
  | .notification n => SeLe4n.ThreadId.linkIs n.waitHeadCode ⟨v⟩ ||
      SeLe4n.ThreadId.linkIs n.boundTCBCode ⟨v⟩
  | .reply r => SeLe4n.ThreadId.linkIs r.callerCode ⟨v⟩
  | .schedContext sc => SeLe4n.ThreadId.linkIs sc.boundThreadCode ⟨v⟩
  | _ => false

/-- **Whether a thread's own record is quiescent but for its space slots**, so
seL4's `suspend` has nothing left to do and nothing it holds names another
object: `.Inactive` and `.ready`, with no pending message, no stashed or
awaited reply; linked into no endpoint, notification or run
queue; bound to no notification and to no
scheduling context; and (WS-ZA ZA6.6) yielded to no context, its yield link
cancelled as seL4's `suspend` cancels it.  What a thread's finalisation leaves, before the zombie
loop deletes its space slots.  Of the run-queue fields only the core code is
read: a thread whose core code is zero is on no core's queue, and its four
neighbour codes are then masked by every reader (`TCB.runLinkOn`, the
compiled dequeue), so no invariant holds them at zero and
the guard does not read them; the retire erases the record with them. -/
@[inline] def threadLinksQuiescent (t : TCB) : Bool :=
  t.threadState == .Inactive && t.ipcStateCode == 0 &&
    t.pendingMessage.isNone && t.waitNextCode == 0 && t.waitPrevCode == 0 && t.runCoreCode == SeLe4n.Kernel.Concurrency.numCores &&
    t.scBindingScCode == 0 && t.scBindingOwnerCode == 0 &&
    t.boundNotificationCode == 0 && t.replyObjectCode == 0 && t.pendingReceiveReplyCode == 0 &&
    t.yieldToCode == 0

/-- **Whether a thread's own record is quiescent**: quiescent but for its space
slots (`threadLinksQuiescent`), and its five space slots empty. -/
@[inline] def threadQuiescent (t : TCB) : Bool :=
  threadLinksQuiescent t && t.cspaceRootCap.isNone && t.vspaceRootCap.isNone &&
    t.ipcBufferCap.isNone && t.faultHandlerCap.isNone && t.timeoutHandlerCap.isNone

/-- **Whether a final delete retires the thread at `x`**: the thread stored
under its own id, no core's idle thread, quiescent on its own links
(`threadQuiescent`) and held by no core (`threadHeldOnSomeCore`: current, FP
owner or resident nowhere).  A thread holds no table back-link, so no table
entry can name it.  The finalisation
(`finaliseSchedulingObject`) is what brings a thread here; one that fails
outlives its last capability. -/
@[inline] def threadRetirable (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  match st.getObject? x with
  | some (.tcb t) =>
    t.tid.word == x.word && !isIdleThreadId t.tid && threadQuiescent t &&
      !threadHeldOnSomeCore st t.tid
  | _ => false

/-- **Whether an object names the scheduling context `c`** by id: a thread
bound to it or lent it; a reply whose stack it
heads.  The retire guard does not ask it:
on the states the delete chain carries, no object names an admitted context
(`schedContextRetirable.tcbNamesNone`, `schedContextRetirable.namedByNone`). -/
@[inline] def objectNamesSchedContext (o : KernelObject) (c : SeLe4n.SchedContextId) : Bool :=
  match o with
  | .tcb t =>
    SeLe4n.SchedContextId.linkIs t.scBindingScCode c
  | .reply r => match r.next with | some (.head s) => s.val == c.val | _ => false
  | _ => false

/-- **Whether a final delete retires the scheduling context at `x`**, on the
context's own links — the links seL4's `finaliseCap` clears a scheduling
context through (`scTCB`, `scReply`): bound to no thread, lent from none and
heading no reply stack — and (WS-ZA ZA6.3) linked into no core's release queue,
so the erase never cuts a queue's chain; and (WS-ZA ZA6.6) recording no yielder,
its yield completed as seL4's context `finaliseCap` completes it, so the erase
never leaves a thread yielded to a context that is gone; and bound to no
notification, its notification link cleared as seL4-MCS's
`schedContext_unbindNtfn` clears it, so the erase never leaves a notification
naming a context that is gone.  Nothing outside the context is walked.  What makes these the whole
truth is the scheduling links the delete chain carries
(`schedContextLinkInvariant`): a thread bound to a context, as its own or on
loan, is named by it back, and every context a
replenishment queue holds is bound — so no object names an admitted context
(`schedContextRetirable.namedByNone`) and no core queues it.  The finalisation
(`finaliseSchedulingObject`) is what brings a context here. -/
@[inline] def schedContextRetirable (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  match st.getObject? x with
  | some (.schedContext sc) =>
    sc.boundThreadCode == 0 && sc.scReply.isNone &&
      sc.releaseCoreCode == noReleaseCoreWord && sc.yieldFromCode == 0 && sc.notificationCode == 0
  | _ => false

/-- **Whether a final delete retires the thread or the scheduling context at
`x`.** -/
@[inline] def schedulingObjectRetirable (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  threadRetirable st x || schedContextRetirable st x

/-- **Whether a final delete retires its target `x` at all**: a memory object is
retired as part 21 retires it, a passive object only while
`passiveObjectQuiescent` holds, and a thread or a scheduling context only while
`schedulingObjectRetirable` holds — never one its finalisation left in use,
whose untyped must keep recording it. -/
@[inline] def finalRetireAdmitted (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  (!passiveKindAt st x || passiveObjectQuiescent st x) &&
    (!schedulingKindAt st x || schedulingObjectRetirable st x)

/-- **Whether the object at `x` is one the retire erases from the store**: a
passive kernel kind, a thread or a scheduling context.  A carved memory object
leaves through `retireCarvedObject` instead. -/
@[inline] def erasableKindAt (st : SystemState) (x : SeLe4n.ObjId) : Bool :=
  passiveKindAt st x || schedulingKindAt st x

/-- **Erase a retired kernel object** — an endpoint, a notification, a reply, a
CNode, a thread or a scheduling context (`erasableKindAt`) — from the object
store, with its index row, its index-set entry and its type, through the erase
primitive `retireCarvedObject` compiles to (`withObjectErased`, out of line over
the state it is handed, so the table is erased in place; the bookkeeping writes
are ghost); the identity at any other key.  The record it
makes is `eraseRetiredObject_eq`.  `retireFinalObject` runs it only on an
object `finalRetireAdmitted` admits. -/
def eraseRetiredObject (st : SystemState) (x : SeLe4n.ObjId) : SystemState :=
  if erasableKindAt st x then
    withObjectErased st x
  else st

/-- **`eraseRetiredObject` as a record**: the object, its index row, its
index-set entry and its type erased, every other field kept. -/
theorem eraseRetiredObject_eq (st : SystemState) (x : SeLe4n.ObjId) :
    eraseRetiredObject st x =
      if erasableKindAt st x then
        { st with
            objects := st.objects.erase x
            objectIndexGhost := st.objectIndexGhost.map (·.filter (· != x))
            objectIndexSetGhost := st.objectIndexSetGhost.map (·.erase x)
            lifecycle := { objectTypesGhost := st.lifecycle.objectTypesGhost.map (·.erase x) }
            idPools := returnObjId st.idPools x }
      else st := rfl

/-- **The retire after the passive erase**: a carved `x` leaves the store, and a
root's ASID gets its acknowledged round.  `x`'s
declassification provenance leaves with it: a thread or a notification at `x`
is an erasable kind, so the passive erase takes its taint words out
(`retireFinalObject_taint_cleared`). -/
def retireMemoryObject (executingCore : Concurrency.CoreId) (x : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.getVSpaceRoot? x with
  | some root => asidReleaseRound executingCore (releasedAsid st x root) (retireCarvedObject st x)
  | none =>
    match st.asidPoolAt? x with
    | some p => deleteAsidPoolAt executingCore x (asidPoolSlotOf p) st
    | none => retireCarvedObject st x

/-- **An object left in the store without a capability** (`named`, the word
`slotFinalObject` read; nothing for `0`): its id range is marked, so no untyped
of the range is reset while it lives (`retypeResetAdmitted`). -/
@[inline] def strandFinalPools (named : UInt32) (pools : IdPools) : IdPools :=
  if named = 0 then pools else strandObjId pools ⟨named⟩

/-- **What a final delete does with an object it leaves in the store**: its id
range is marked (`strandFinalPools`), as the object lies in its untyped's
memory.  Out of line, so the pools are written over the state it is handed.
WS-SX SX53.4: an ASID pool is retired like every other memory object
(`deleteAsidPoolAt`), so none is left here. -/
@[noinline] def strandFinalObject (named : UInt32) (st : SystemState) : SystemState :=
  { st with idPools := strandFinalPools named st.idPools }

/-- Leaving no object writes nothing. -/
theorem strandFinalObject_zero (st : SystemState) : strandFinalObject 0 st = st := rfl

/-- **WS-ZA ZA6.32: the retire of interrupt node `x`**, seL4's
`deletedIRQHandler`: its line put at `IRQInactive` and masked
(`Architecture.setIrqLineSignal`).  The node stays in the store, its slot
emptied by the delete that destroyed the line's last handler capability, for the
line's next `seL4_IRQControl_Get`. -/
@[inline] def retireIrqNode (st : SystemState) (x : SeLe4n.ObjId) : SystemState :=
  Architecture.setIrqLineSignal st (x.toNat - irqNodeIdBase) false

/-- **Whether the final-delete retire takes `target` out**: there is a target,
and the finalisation left it retirable (`finalRetireAdmitted`). -/
@[inline] def finalRetireTaken (st : SystemState) (target : UInt32) : Bool :=
  target != 0 && finalRetireAdmitted st (⟨target⟩ : SeLe4n.ObjId)

/-- **Retire what a final delete destroyed** (`target`, `named`: the words
`slotRetireTarget` and `slotFinalObject` read before the slot was emptied):
the object leaves the carve records (`SystemState.retireCarve`, for the proofs
alone), a passive kernel kind leaves the store (`eraseRetiredObject`, the
identity on any other kind), a carved object leaves the store
(`retireCarvedObject`, the identity on an absent key), and a root's ASID gets its
acknowledged round.  When the target word is `0` or the target is one `finalRetireAdmitted` refuses, the
object the capability named outlives it (`strandFinalObject`).  An interrupt
node never reaches it: the kernel keeps its nodes (`retireFinalisedObject`
retires a node's line instead, `retireIrqNode`). -/
def retireFinalObject (executingCore : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) : SystemState :=
  if finalRetireTaken st target then
    retireMemoryObject executingCore (⟨target⟩ : SeLe4n.ObjId)
      (eraseRetiredObject (st.retireCarve ⟨target⟩) (⟨target⟩ : SeLe4n.ObjId))
  else strandFinalObject named st

-- ============================================================================
-- §5  What the retire writes
-- ============================================================================

/-- **The retire's two shapes**: the object the capability named, if any, is
left in the store and marked (`strandFinalObject`), or the target leaves the
carve records and the store. -/
theorem retireFinalObject_cases (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) :
    (finalRetireTaken st target = false ∧
      retireFinalObject ec target named st = strandFinalObject named st) ∨
    (target ≠ 0 ∧
     finalRetireAdmitted st (⟨target⟩ : SeLe4n.ObjId) = true ∧
     finalRetireTaken st target = true ∧
     retireFinalObject ec target named st =
       retireMemoryObject ec (⟨target⟩ : SeLe4n.ObjId)
         (eraseRetiredObject (st.retireCarve ⟨target⟩) (⟨target⟩ : SeLe4n.ObjId))) := by
  unfold retireFinalObject
  cases hT : finalRetireTaken st target with
  | false => exact .inl ⟨rfl, rfl⟩
  | true =>
    have h := hT
    unfold finalRetireTaken at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact .inr ⟨h.1, h.2, rfl, rfl⟩

/-- **The final-delete retire returns only its target's id**, or marks the
pool of the object it leaves in the store: any property of the pools both keep,
the retire keeps. -/
theorem retireFinalObject_idPools_of_return (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (Q : IdPools → Prop) (h0 : Q st.idPools)
    (hStep : target ≠ 0 → ∀ P, Q P → Q (returnObjId P (⟨target⟩ : SeLe4n.ObjId)))
    (hStrand : named ≠ 0 → ∀ P, Q P → Q (strandObjId P (⟨named⟩ : SeLe4n.ObjId))) :
    Q (retireFinalObject ec target named st).idPools := by
  have hE : ∀ (s : SystemState) (y : SeLe4n.ObjId),
      (eraseRetiredObject s y).idPools = s.idPools ∨
        (eraseRetiredObject s y).idPools = returnObjId s.idPools y := by
    intro s y; rw [eraseRetiredObject_eq]; split
    · exact .inr rfl
    · exact .inl rfl
  have hC : ∀ (s : SystemState) (y : SeLe4n.ObjId),
      (retireCarvedObject s y).idPools = s.idPools ∨
        (retireCarvedObject s y).idPools = returnObjId s.idPools y := by
    intro s y; unfold retireCarvedObject; split
    · exact .inr rfl
    · exact .inl rfl
  have hQ : target ≠ 0 → ∀ (s : SystemState) (y : SeLe4n.ObjId),
      y = (⟨target⟩ : SeLe4n.ObjId) →
      Q s.idPools → Q (retireMemoryObject ec y s).idPools := by
    intro ht s y hy hs
    have hC1 : Q (retireCarvedObject s y).idPools := by
      rcases hC s y with h | h <;> rw [h]
      · exact hs
      · subst hy; exact hStep ht _ hs
    unfold retireMemoryObject
    split
    · obtain ⟨_, _, _, hR⟩ := asidReleaseRound_eq_with ec _ (retireCarvedObject s y)
      rw [hR]; exact hC1
    · split
      · rw [deleteAsidPoolAt_idPools]; subst hy; exact hStep ht _ hs
      · exact hC1
  rcases retireFinalObject_cases ec target named st with ⟨-, e⟩ | ⟨ht, -, -, e⟩
  · rw [e]
    show Q (strandFinalPools named st.idPools)
    unfold strandFinalPools
    split
    · exact h0
    · next hn => exact hStrand hn _ h0
  · rw [e]
    refine hQ ht _ _ rfl ?_
    rcases hE (st.retireCarve ⟨target⟩) (⟨target⟩ : SeLe4n.ObjId) with h | h <;> rw [h]
    · exact h0
    · exact hStep ht _ h0

/-- WS-SX SX53.4: **the retire frees at most one slot of the pool table**: an
ASID pool's delete frees the slot that names it (`deleteAsidPoolAt`), and no
other step writes the table. -/
theorem retireFinalObject_asidPools (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) : (retireFinalObject ec target named st).asidPools = st.asidPools ∨
      ∃ k, st.asidPools.poolAt? k = some ⟨target⟩ ∧
        (retireFinalObject ec target named st).asidPools = st.asidPools.clearSlot k := by
  have hE : ∀ (s : SystemState) (y : SeLe4n.ObjId),
      (eraseRetiredObject s y).asidPools = s.asidPools := by
    intro s y; rw [eraseRetiredObject_eq]; split <;> rfl
  rcases retireFinalObject_cases ec target named st with ⟨-, e⟩ | ⟨h0, -, -, e⟩
  · rw [e]; exact .inl rfl
  · rw [e]
    unfold retireMemoryObject
    split
    · rw [asidReleaseRound_asidPools, retireCarvedObject_asidPools, hE]; exact .inl rfl
    · split
      · rw [deleteAsidPoolAt_asidPools, hE]
        split
        · next hH =>
          refine .inr ⟨_, ?_, rfl⟩
          have hW : st.asidPools.poolWord _ = _ := beq_iff_eq.mp hH
          unfold AsidPoolTable.poolAt?
          rw [hW]
          exact asidEntryRoot?_word (oid := ⟨target⟩) h0
        · exact .inl rfl
      · rw [retireCarvedObject_asidPools, hE]; exact .inl rfl

/-- WS-SX SX53.4: **each slot of the pool table reads after the retire as it
did, or is freed**. -/
theorem retireFinalObject_poolAt?_cases (ec : Concurrency.CoreId) (target : UInt32) (named : UInt32)
    (st : SystemState) (k : Nat) :
    (retireFinalObject ec target named st).asidPools.poolAt? k = st.asidPools.poolAt? k ∨
      (retireFinalObject ec target named st).asidPools.poolAt? k = none := by
  rcases retireFinalObject_asidPools ec target named st with e | ⟨j, -, e⟩
  · rw [e]; exact .inl rfl
  · rw [e, AsidPoolTable.poolAt?_clearSlot]
    split
    · exact .inr rfl
    · exact .inl rfl

/-- WS-SX SX53.4: **a slot the retire leaves naming a pool named it before**
(the pool table only loses slots). -/
theorem retireFinalObject_poolAt? (ec : Concurrency.CoreId) (target : UInt32) (named : UInt32)
    (st : SystemState) {k : Nat} {o : SeLe4n.ObjId}
    (h : (retireFinalObject ec target named st).asidPools.poolAt? k = some o) :
    st.asidPools.poolAt? k = some o := by
  rcases retireFinalObject_poolAt?_cases ec target named st k with e | e
  · rwa [e] at h
  · rw [e] at h; cases h

theorem retireCarvedObject_scheduler_machine_cdt (st : SystemState) (id : SeLe4n.ObjId) :
    (retireCarvedObject st id).scheduler = st.scheduler ∧
    (retireCarvedObject st id).machine = st.machine ∧
    (retireCarvedObject st id).cdt = st.cdt := by
  unfold retireCarvedObject; split <;> exact ⟨rfl, rfl, rfl⟩

theorem asidReleaseRound_cdt (ec : Concurrency.CoreId) (a : SeLe4n.ASID) (s : SystemState) :
    (asidReleaseRound ec a s).cdt = s.cdt := by
  obtain ⟨_, _, _, hR⟩ := asidReleaseRound_eq_with ec a s; rw [hR]

/-- WS-SX SX43 (review): **the round keeps every core's cached translations
admissible** (`tlbInvalidationConsistent_perCore`) when every cached entry of
another ASID is consistent beforehand.  The released ASID's own entries leave
the executing core's view in the local invalidation and are covered on every
other core by the round's descriptor (`postShootdownRoundCoalescing_covered`);
the round writes no page table, so an entry of another ASID stays consistent. -/
theorem asidReleaseRound_preserves_tlbInvalidationConsistent_perCore
    (executingCore : SeLe4n.Kernel.Concurrency.CoreId) (a : SeLe4n.ASID) {s : SystemState}
    (hOther : ∀ c, ∀ e ∈ (Architecture.tlbOnCore s c).entries, e.asid ≠ a →
      Architecture.tlbEntryConsistent s e)
    (hNoInvalid : ∀ c, ∀ e ∈ (Architecture.tlbOnCore s c).entries,
      e.asid ≠ SeLe4n.ASID.invalid) :
    Architecture.tlbInvalidationConsistent_perCore (asidReleaseRound executingCore a s) := by
  by_cases hI : a = SeLe4n.ASID.invalid
  · -- No ASID to release: no round, and no cached entry names `ASID.invalid`.
    subst hI
    rw [asidReleaseRound_invalid]
    intro c e he
    exact Or.inl (hOther c e he (hNoInvalid c e he))
  intro c e he
  have hMatch : ∀ {e : TlbEntry}, e.asid = a →
      Architecture.tlbEntryMatches (Architecture.encodeAsidInvalidation a) e = true := by
    intro e hA; simp [Architecture.encodeAsidInvalidation, Architecture.tlbEntryMatches, hA]
  have hFr : ∀ {e : TlbEntry}, Architecture.tlbEntryConsistent s e →
      Architecture.tlbEntryConsistent (asidReleaseRound executingCore a s) e :=
    Architecture.tlbEntryConsistent_of_frame (asidReleaseRound_objects _ _ _)
      (asidReleaseRound_asidPools _ _ _)
  have he1 : e ∈ (Architecture.tlbOnCore (Architecture.tlbInvalidateOnCore
      { s with tlb := adapterFlushTlbByAsid s.tlb a } executingCore
      (Architecture.encodeAsidInvalidation a)) c).entries := by
    unfold asidReleaseRound at he; rw [ite_eq_right hI] at he; exact he
  by_cases hc : c = executingCore
  · subst hc
    simp only [Architecture.tlbInvalidateOnCore, Architecture.setTlbOnCore_tlbOnCore_self] at he1
    obtain ⟨hmem, hnm⟩ := (Architecture.mem_applyTlbInvalidation_iff _ _ e).1 he1
    have hne : e.asid ≠ a := fun hA => by rw [hMatch hA] at hnm; cases hnm
    exact Or.inl (hFr (hOther c e hmem hne))
  · rw [Architecture.tlbInvalidateOnCore_tlbOnCore_ne _ _ (Ne.symm hc)] at he1
    have hmem : e ∈ (Architecture.tlbOnCore s c).entries := he1
    by_cases hA : e.asid = a
    · right
      rw [asidReleaseRound_tlbShootdown executingCore s hI]
      rcases Architecture.postShootdownRoundCoalescing_covered s.tlbShootdown executingCore
          (Architecture.shootdownTargets_nodup executingCore)
          (Architecture.encodeAsidInvalidation a) c
          ((Architecture.mem_shootdownTargets_iff executingCore c).mpr hc) with hd | ⟨d', hd', hop⟩
      · exact ⟨_, hd, hMatch hA⟩
      · exact ⟨d', hd', by rw [hop]; exact Architecture.tlbEntryMatches_vmalle1 e⟩
    · exact Or.inl (hFr (hOther c e hmem hA))

/-- **A descriptor pending on core `c` covers entry `e`.** -/
abbrev tlbEntryCovered (s : SystemState) (c : Concurrency.CoreId) (e : TlbEntry) : Prop :=
  ∃ d ∈ s.tlbShootdown.pendingOnCore c, Architecture.tlbEntryMatches d.op e = true

/-- **The coalescing enqueues over a target list never lose a descriptor
pending on any core**: it stays, or a full flush that supersedes it is pending
beside it (`enqueueShootdownOrCoalesce_pending_covered`, at every target). -/
theorem foldl_enqueueShootdownOrCoalesce_pending_covered (l : List Concurrency.CoreId) :
    ∀ (sd : Architecture.TlbShootdownState) (d : Architecture.TlbShootdownDescriptor)
      (c : Concurrency.CoreId) (dOld : Architecture.TlbShootdownDescriptor),
      (dOld ∈ sd.pendingOnCore c ∨ ∃ d' ∈ sd.pendingOnCore c,
          d'.op = Architecture.TlbInvalidation.vmalle1) →
      dOld ∈ (l.foldl (fun s c => Architecture.enqueueShootdownOrCoalesce s c d) sd).pendingOnCore c ∨
        ∃ d' ∈ (l.foldl (fun s c => Architecture.enqueueShootdownOrCoalesce s c d) sd).pendingOnCore c,
          d'.op = Architecture.TlbInvalidation.vmalle1 := by
  induction l with
  | nil => intro sd d c dOld h; exact h
  | cons t ts ih =>
    intro sd d c dOld h
    rw [List.foldl_cons]
    apply ih
    by_cases hc : c = t
    · subst hc
      rcases h with h | ⟨d', hd', hop⟩
      · exact Architecture.enqueueShootdownOrCoalesce_pending_covered sd c d dOld h
      · rcases Architecture.enqueueShootdownOrCoalesce_pending_covered sd c d d' hd' with h1 | h1
        · exact .inr ⟨d', h1, hop⟩
        · exact .inr h1
    · have hF := Architecture.foldl_enqueueShootdownOrCoalesce_frame_pending [t] sd d
        (c := c) (by simpa using hc)
      simp only [List.foldl_cons, List.foldl_nil] at hF
      rw [hF]
      exact h

/-- **A round posting never loses a descriptor pending on any core.** -/
theorem postShootdownRoundCoalescing_pending_covered (sd : Architecture.TlbShootdownState)
    (initiator : Concurrency.CoreId) (targets : List Concurrency.CoreId)
    (op : Architecture.TlbInvalidation) (c : Concurrency.CoreId)
    {dOld : Architecture.TlbShootdownDescriptor} (h : dOld ∈ sd.pendingOnCore c) :
    dOld ∈ (Architecture.postShootdownRoundCoalescing sd initiator targets op).pendingOnCore c ∨
      ∃ d' ∈ (Architecture.postShootdownRoundCoalescing sd initiator targets op).pendingOnCore c,
        d'.op = Architecture.TlbInvalidation.vmalle1 := by
  unfold Architecture.postShootdownRoundCoalescing
  exact foldl_enqueueShootdownOrCoalesce_pending_covered targets _ _ c dOld
    (.inl (by rw [Architecture.beginShootdownRoundFor_frame_pending]; exact h))

/-- **A round never uncovers an entry**: a descriptor covering it stays
pending, or a full flush that covers every entry is pending beside it. -/
theorem asidReleaseRound_covered (executingCore : Concurrency.CoreId) (a : SeLe4n.ASID)
    (s : SystemState) {c : Concurrency.CoreId} {e : TlbEntry} (h : tlbEntryCovered s c e) :
    tlbEntryCovered (asidReleaseRound executingCore a s) c e := by
  by_cases hI : a = SeLe4n.ASID.invalid
  · subst hI; rw [asidReleaseRound_invalid]; exact h
  obtain ⟨d, hd, hm⟩ := h
  rw [tlbEntryCovered, asidReleaseRound_tlbShootdown executingCore s hI]
  rcases postShootdownRoundCoalescing_pending_covered s.tlbShootdown executingCore
      (Architecture.shootdownTargets executingCore) (Architecture.encodeAsidInvalidation a)
      c hd with h | ⟨d', hd', hop⟩
  · exact ⟨d, h, hm⟩
  · exact ⟨d', hd', by rw [hop]; exact Architecture.tlbEntryMatches_vmalle1 e⟩

/-- WS-SX SX53.4: **the round, entry by entry, from any shootdown state**: an
entry cached after the round was cached before; it stays admissible if it was
admissible before, and is covered if it carries the ASID released.  The rounds
of a pool's delete compose with no quiescence between them. -/
theorem asidReleaseRound_entry (executingCore : Concurrency.CoreId) (a : SeLe4n.ASID)
    (s : SystemState) (hI : a ≠ SeLe4n.ASID.invalid) {c : Concurrency.CoreId} {e : TlbEntry}
    (he : e ∈ (Architecture.tlbOnCore (asidReleaseRound executingCore a s) c).entries) :
    e ∈ (Architecture.tlbOnCore s c).entries ∧
      (Architecture.tlbEntryOk s c e →
        Architecture.tlbEntryOk (asidReleaseRound executingCore a s) c e) ∧
      (e.asid = a → tlbEntryCovered (asidReleaseRound executingCore a s) c e) := by
  have hMatch : ∀ {e : TlbEntry}, e.asid = a →
      Architecture.tlbEntryMatches (Architecture.encodeAsidInvalidation a) e = true := by
    intro e hA; simp [Architecture.encodeAsidInvalidation, Architecture.tlbEntryMatches, hA]
  have hOk : Architecture.tlbEntryOk s c e →
      Architecture.tlbEntryOk (asidReleaseRound executingCore a s) c e := by
    rintro (hc | hp)
    · exact .inl (Architecture.tlbEntryConsistent_of_frame (asidReleaseRound_objects _ _ _)
        (asidReleaseRound_asidPools _ _ _) hc)
    · exact .inr (asidReleaseRound_covered executingCore a s hp)
  have he1 : e ∈ (Architecture.tlbOnCore (Architecture.tlbInvalidateOnCore
      { s with tlb := adapterFlushTlbByAsid s.tlb a } executingCore
      (Architecture.encodeAsidInvalidation a)) c).entries := by
    unfold asidReleaseRound at he; rw [ite_eq_right hI] at he; exact he
  by_cases hc : c = executingCore
  · subst hc
    simp only [Architecture.tlbInvalidateOnCore, Architecture.setTlbOnCore_tlbOnCore_self] at he1
    obtain ⟨hmem, hnm⟩ := (Architecture.mem_applyTlbInvalidation_iff _ _ e).1 he1
    refine ⟨hmem, hOk, fun hA => ?_⟩
    rw [hMatch hA] at hnm; cases hnm
  · rw [Architecture.tlbInvalidateOnCore_tlbOnCore_ne _ _ (Ne.symm hc)] at he1
    refine ⟨he1, hOk, fun hA => ?_⟩
    rw [tlbEntryCovered, asidReleaseRound_tlbShootdown executingCore s hI]
    rcases Architecture.postShootdownRoundCoalescing_covered s.tlbShootdown executingCore
        (Architecture.shootdownTargets_nodup executingCore)
        (Architecture.encodeAsidInvalidation a) c
        ((Architecture.mem_shootdownTargets_iff executingCore c).mpr hc) with hd | ⟨d', hd', hop⟩
    · exact ⟨_, hd, hMatch hA⟩
    · exact ⟨d', hd', by rw [hop]; exact Architecture.tlbEntryMatches_vmalle1 e⟩

/-- **The entries of the pool are read as before each step of its delete.** -/
theorem asidPoolReleaseStep_entryWord (ec : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (slot i j : Nat) (s : SystemState) :
    asidPoolEntryWordAt (asidPoolReleaseStep ec id slot i s) id j = asidPoolEntryWordAt s id j := by
  obtain ⟨_, _, _, _, _, h⟩ := asidPoolReleaseStep_eq_with ec id slot i s
  rw [h]; rfl

/-- **What the pool's delete owes the TLB after entries below `i`**: every
cached entry is admissible, and one carrying the ASID of a bound entry below
`i` is covered. -/
def asidPoolReleaseOwedTlb (id : SeLe4n.ObjId) (slot i : Nat) (s : SystemState) : Prop :=
  ∀ c, ∀ e ∈ (Architecture.tlbOnCore s c).entries, Architecture.tlbEntryOk s c e ∧
    ∀ j < i, asidPoolEntryWordAt s id j ≠ 0 → e.asid = Architecture.asidPoolEntry slot j →
      tlbEntryCovered s c e

/-- **One entry of the pool's delete covers its ASID's cached entries.** -/
theorem asidPoolReleaseStep_owedTlb (ec : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (slot i : Nat) (s : SystemState) (h : asidPoolReleaseOwedTlb id slot i s) :
    asidPoolReleaseOwedTlb id slot (i + 1) (asidPoolReleaseStep ec id slot i s) := by
  intro c e he
  simp only [asidPoolReleaseStep_entryWord]
  have hLast : ∀ (s' : SystemState), (Architecture.tlbEntryOk s' c e ∧
      ∀ j < i, asidPoolEntryWordAt s id j ≠ 0 → e.asid = Architecture.asidPoolEntry slot j →
        tlbEntryCovered s' c e) →
      (asidPoolEntryWordAt s id i ≠ 0 → e.asid = Architecture.asidPoolEntry slot i →
        tlbEntryCovered s' c e) →
      Architecture.tlbEntryOk s' c e ∧ ∀ j < i + 1, asidPoolEntryWordAt s id j ≠ 0 →
        e.asid = Architecture.asidPoolEntry slot j → tlbEntryCovered s' c e := by
    intro s' ⟨hO, hB⟩ hI
    refine ⟨hO, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact hB j hj
    · subst hj; exact hI
  unfold asidPoolReleaseStep at he ⊢
  by_cases h0 : asidPoolEntryWordAt s id i = 0
  · rw [ite_eq_left h0] at he ⊢
    exact hLast s (h c e he) (fun hn => absurd h0 hn)
  rw [ite_eq_right h0] at he ⊢
  dsimp only at he ⊢
  by_cases hA : Architecture.asidPoolEntry slot i = SeLe4n.ASID.invalid
  · rw [ite_eq_left hA] at he ⊢
    obtain ⟨hO, hB⟩ := h c e he
    refine hLast s ⟨hO, hB⟩ (fun _ hE => ?_)
    rcases hO with ⟨rid, r, hr, -⟩ | hp
    · exact absurd (hE.trans hA) (Architecture.resolveAsidRoot_some_ne_invalid hr)
    · exact hp
  rw [ite_eq_right hA] at he ⊢
  obtain ⟨hmem, hOk, hCov⟩ := asidReleaseRound_entry ec _ _ hA he
  obtain ⟨hO, hB⟩ := h c e hmem
  exact hLast _ ⟨hOk hO, fun j hj hn hE => asidReleaseRound_covered ec _ _ (hB j hj hn hE)⟩
    (fun _ hE => hCov hE)

/-- **The pool's delete loop covers every bound entry's ASID.** -/
theorem asidPoolReleaseLoop_owedTlb (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat) :
    ∀ (n i : Nat) (s : SystemState), asidPoolReleaseOwedTlb id slot i s →
      asidPoolReleaseOwedTlb id slot (i + n) (asidPoolReleaseLoop ec id slot n i s)
  | 0, _, _, h => h
  | n + 1, i, s, h => by
    rw [asidPoolReleaseLoop, show i + (n + 1) = (i + 1) + n by omega]
    exact asidPoolReleaseLoop_owedTlb ec id slot n (i + 1) _
      (asidPoolReleaseStep_owedTlb ec id slot i s h)

/-- **The loop reads the pool's entries as before it.** -/
theorem asidPoolReleaseLoop_entryWord (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat)
    (n i : Nat) (s : SystemState) (j : Nat) :
    asidPoolEntryWordAt (asidPoolReleaseLoop ec id slot n i s) id j = asidPoolEntryWordAt s id j := by
  obtain ⟨_, _, _, _, _, h⟩ := asidPoolReleaseLoop_eq_with ec id slot n i s
  rw [h]; rfl

/-- WS-SX SX53.4: **a pool's delete keeps every core's cached translations
admissible** (`tlbInvalidationConsistent_perCore`), from any shootdown state.
An entry the delete makes stale carries an ASID one of the pool's entries bound
while the table's slot named the pool (`deleteAsidPoolAt_resolveAsidRoot`), and
the delete posts a round for each of them (`asidPoolReleaseLoop_owedTlb`). -/
theorem deleteAsidPoolAt_preserves_tlbInvalidationConsistent_perCore
    (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) {st : SystemState} {p : AsidPool}
    (hP : st.asidPoolAt? id = some p) (hInv : st.objects.invExt)
    (hC : Architecture.tlbInvalidationConsistent_perCore st) :
    Architecture.tlbInvalidationConsistent_perCore (deleteAsidPoolAt ec id p.slot st) := by
  have hRes := deleteAsidPoolAt_resolveAsidRoot (ec := ec) hP hInv
  intro c e he
  by_cases hH : st.asidPools.poolWord p.slot = asidEntryWord id
  · -- The release loop ran: every entry is admissible after it, and covered
    -- when its ASID was bound in the pool.
    have hL := asidPoolReleaseLoop_owedTlb ec id p.slot asidPoolSize 0 st
      (fun c e he => ⟨hC c e he, fun j hj => absurd hj (Nat.not_lt_zero _)⟩)
    have hE : (deleteAsidPoolAt ec id p.slot st).perCoreTlb =
        (asidPoolRelease ec id p.slot st).perCoreTlb ∧
        (deleteAsidPoolAt ec id p.slot st).tlbShootdown =
          (asidPoolRelease ec id p.slot st).tlbShootdown := by
      obtain ⟨_, _, _, _, _, hW⟩ := asidPoolRelease_eq_with ec id p.slot st
      unfold deleteAsidPoolAt; rw [ite_eq_left (beq_iff_eq.mpr hH), hW]; exact ⟨rfl, rfl⟩
    have he' : e ∈ (Architecture.tlbOnCore (asidPoolRelease ec id p.slot st) c).entries := by
      unfold Architecture.tlbOnCore at he ⊢; rw [← hE.1]; exact he
    obtain ⟨hO, hB⟩ := hL c e he'
    have hCov : tlbEntryCovered (asidPoolRelease ec id p.slot st) c e →
        Architecture.tlbEntryOk (deleteAsidPoolAt ec id p.slot st) c e := by
      rintro ⟨d, hd, hm⟩; exact .inr ⟨d, by rw [hE.2]; exact hd, hm⟩
    rcases hO with ⟨rid, r, hr, hl⟩ | hp
    · obtain ⟨_, _, _, _, _, hW⟩ := asidPoolRelease_eq_with ec id p.slot st
      have hr0 : Architecture.resolveAsidRoot st e.asid = some (rid, r) := by
        change Architecture.resolveAsidRoot (asidPoolRelease ec id p.slot st) e.asid = _ at hr
        rw [hW] at hr; exact hr
      by_cases hS : e.asid.poolSlot = p.slot
      · apply hCov
        refine hB e.asid.entryIndex e.asid.entryIndex_lt ?_ ?_
        · rw [asidPoolReleaseLoop_entryWord]
          exact asidPoolEntryWordAt_ne_zero_of_resolve hP hS hH hr0
        · rw [← hS, asidPoolEntry_self]
      · left
        refine ⟨rid, r, ?_, hl⟩
        rw [hRes, ite_eq_right (fun h => hS h.1)]; exact hr0
    · exact hCov hp
  · -- Nothing but the erase: every ASID resolves as before.
    have hE : deleteAsidPoolAt ec id p.slot st = withObjectErased st id := by
      unfold deleteAsidPoolAt; rw [ite_eq_right (fun hb => hH (beq_iff_eq.mp hb))]
    have he' : e ∈ (Architecture.tlbOnCore st c).entries := by
      rw [hE] at he; exact he
    rcases hC c e he' with ⟨rid, r, hr, hl⟩ | ⟨d, hd, hm⟩
    · left
      refine ⟨rid, r, ?_, hl⟩
      rw [hRes, ite_eq_right (fun h => hH h.2)]; exact hr
    · right; rw [hE]; exact ⟨d, hd, hm⟩

/-- The retire of a carved object writes no TLB view and no shootdown state. -/
theorem retireCarvedObject_tlbViews (st : SystemState) (id : SeLe4n.ObjId) :
    (retireCarvedObject st id).perCoreTlb = st.perCoreTlb ∧
      (retireCarvedObject st id).tlbShootdown = st.tlbShootdown := by
  unfold retireCarvedObject; split <;> exact ⟨rfl, rfl⟩

/-- The retire of a carved object leaves every ASID resolving as it did,
except the ASID of a root it erases. -/
theorem retireCarvedObject_resolveAsidRoot_ne (st : SystemState) (id : SeLe4n.ObjId)
    (hInv : st.objects.invExt) {b : SeLe4n.ASID}
    (hb : ∀ root, st.getVSpaceRoot? id = some root → b ≠ releasedAsid st id root) :
    Architecture.resolveAsidRoot (retireCarvedObject st id) b =
      Architecture.resolveAsidRoot st b := by
  have hA : (retireCarvedObject st id).asidLookup b = st.asidLookup b := by
    rw [retireCarvedObject_asidLookup st id hInv]
    cases hR : st.getVSpaceRoot? id with
    | none => rfl
    | some root => exact SystemState.withAsidEntry_asidLookup_ne _ (hb root hR)
  have hR : ∀ oid, oid ≠ id →
      (retireCarvedObject st id).getVSpaceRoot? oid = st.getVSpaceRoot? oid :=
    fun oid hne => retireCarvedObject_getVSpaceRoot?_ne st id oid hne hInv
  have hSelf : (retireCarvedObject st id).getVSpaceRoot? id = none ∨
      (retireCarvedObject st id).getVSpaceRoot? id = st.getVSpaceRoot? id := by
    by_cases hC : carvedAt st id
    · left
      unfold SystemState.getVSpaceRoot?
      rw [(retireCarvedObject_frame st id hInv).2.2.2 (.inr hC)]
    · right
      unfold retireCarvedObject
      rw [ite_eq_right (fun h => hC ((retireCarvedObject_guard_iff st id).mp h))]
  unfold Architecture.resolveAsidRoot
  rw [hA]
  cases hL : st.asidLookup b with
  | none => rfl
  | some oid =>
    dsimp only
    by_cases h : oid = id
    · subst h
      rcases hSelf with h0 | h0
      · rw [h0]
        cases hO : st.getVSpaceRoot? oid with
        | none => rfl
        | some root =>
          dsimp only
          rw [ite_eq_right (show ¬ root.asid = b from fun hEq => by
            apply hb root hO
            rw [releasedAsid_of_lookup (hEq ▸ hL)]
            exact hEq.symm)]
      · rw [h0]
    · rw [hR oid h]

/-- WS-SX SX43 (review): **the final-delete retire keeps every core's cached
translations admissible** (`tlbInvalidationConsistent_perCore`) from a
quiescent shootdown state.  The erase writes no TLB view and
leaves every other ASID resolving as it did; a root's ASID is released by
`asidReleaseRound`, which retires the ASID's entries on the executing core's
own view and covers them on every other core
(`asidReleaseRound_preserves_tlbInvalidationConsistent_perCore`). -/
theorem retireMemoryObject_preserves_tlbInvalidationConsistent_perCore
    (ec : Concurrency.CoreId) (x : SeLe4n.ObjId) {st : SystemState}
    (hq : Architecture.shootdownQuiescent st.tlbShootdown)
    (hC : Architecture.tlbInvalidationConsistent_perCore st)
    (hInv : st.objects.invExt) :
    Architecture.tlbInvalidationConsistent_perCore (retireMemoryObject ec x st) := by
  have hCon : ∀ c, ∀ e ∈ (Architecture.tlbOnCore st c).entries,
      Architecture.tlbEntryConsistent st e :=
    fun c e he => Architecture.tlbEntryConsistent_of_ok_of_quiescent hq (hC c e he)
  have hMem : ∀ c e, e ∈ (Architecture.tlbOnCore (retireCarvedObject st x) c).entries →
      e ∈ (Architecture.tlbOnCore st c).entries := by
    intro c e he
    unfold Architecture.tlbOnCore at he ⊢
    rw [(retireCarvedObject_tlbViews st x).1] at he
    exact he
  have hKeep : ∀ e, Architecture.tlbEntryConsistent st e →
      (∀ root, st.getVSpaceRoot? x = some root → e.asid ≠ releasedAsid st x root) →
      Architecture.tlbEntryConsistent (retireCarvedObject st x) e := by
    intro e ⟨rid, r, hr, hl⟩ hne
    refine ⟨rid, r, ?_, hl⟩
    rw [retireCarvedObject_resolveAsidRoot_ne st x hInv hne]
    exact hr
  unfold retireMemoryObject
  cases hX : st.getVSpaceRoot? x with
  | some root =>
    dsimp only
    refine asidReleaseRound_preserves_tlbInvalidationConsistent_perCore ec
      (releasedAsid st x root) ?_ ?_
    · intro c e he hne
      exact hKeep e (hCon c e (hMem c e he)) (fun r hr => by
        rw [hX] at hr; cases hr; exact hne)
    · -- A consistent entry resolves its ASID, which is then not `ASID.invalid`.
      intro c e he
      obtain ⟨rid, r, hr, -⟩ := hCon c e (hMem c e he)
      exact Architecture.resolveAsidRoot_some_ne_invalid hr
  | none =>
    dsimp only
    cases hPx : st.asidPoolAt? x with
    | some p =>
      exact deleteAsidPoolAt_preserves_tlbInvalidationConsistent_perCore ec x hPx hInv hC
    | none =>
      intro c e he
      exact Or.inl (hKeep e (hCon c e (hMem c e he)) (fun r hr => by rw [hX] at hr; cases hr))

/-- **The passive kernel kinds**, read off a key: an endpoint, a notification,
a reply or a CNode (`passiveKindAt`). -/
def passiveKernelObject : Option KernelObject → Prop
  | some (.endpoint _) => True
  | some (.notification _) => True
  | some (.reply _) => True
  | some (.cnode _) => True
  | _ => False

theorem passiveKindAt_iff (st : SystemState) (x : SeLe4n.ObjId) :
    passiveKindAt st x = true ↔ passiveKernelObject st.objects[x]? := by
  unfold passiveKindAt SystemState.getObjectType?
  cases st.objects[x]? with
  | none => simp [passiveKernelObject]
  | some o => cases o <;> simp [passiveKernelObject, KernelObject.objectType]

/-- **The kinds the retire erases**, read off a key: a passive kind, a thread
or a scheduling context (`erasableKindAt`). -/
def erasableKernelObject : Option KernelObject → Prop
  | some (.endpoint _) => True
  | some (.notification _) => True
  | some (.reply _) => True
  | some (.cnode _) => True
  | some (.tcb _) => True
  | some (.schedContext _) => True
  | _ => False

theorem erasableKindAt_iff (st : SystemState) (x : SeLe4n.ObjId) :
    erasableKindAt st x = true ↔ erasableKernelObject st.objects[x]? := by
  unfold erasableKindAt passiveKindAt schedulingKindAt SystemState.getObjectType?
  cases st.objects[x]? with
  | none => simp [erasableKernelObject]
  | some o => cases o <;> simp [erasableKernelObject, KernelObject.objectType]

/-- An erasable object is not carved. -/
theorem not_carvedAt_of_erasable {st : SystemState} {x : SeLe4n.ObjId}
    (h : erasableKernelObject st.objects[x]?) : ¬ carvedAt st x := by
  rintro (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩)
  · rw [hf] at h; exact h
  · rw [hu] at h; exact h
  · rw [hr] at h; exact h
  · rw [hp] at h; exact h

/-- A passive object is not carved. -/
theorem not_carvedAt_of_passive {st : SystemState} {x : SeLe4n.ObjId}
    (h : passiveKernelObject st.objects[x]?) : ¬ carvedAt st x := by
  rintro (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩)
  · rw [hf] at h; exact h
  · rw [hu] at h; exact h
  · rw [hr] at h; exact h
  · rw [hp] at h; exact h

theorem eraseRetiredObject_of_not (st : SystemState) (x : SeLe4n.ObjId)
    (h : ¬ erasableKernelObject st.objects[x]?) : eraseRetiredObject st x = st := by
  rw [eraseRetiredObject_eq]
  rw [ite_eq_right (fun h' => h ((erasableKindAt_iff st x).mp h'))]

/-- **The passive erase's frame**: the table keeps its invariant and headroom;
the scheduler, the machine, the tree and the ASID table are unchanged; every
key but `x` holds what it held, and `x` too unless it held a passive object,
which is now absent. -/
theorem eraseRetiredObject_frame (st : SystemState) (x : SeLe4n.ObjId)
    (hInv : st.objects.invExt) :
    (eraseRetiredObject st x).objects.invExt ∧
    (eraseRetiredObject st x).scheduler = st.scheduler ∧
    (eraseRetiredObject st x).machine = st.machine ∧
    (eraseRetiredObject st x).cdt = st.cdt ∧
    (eraseRetiredObject st x).asidPools = st.asidPools ∧
    (∀ oid : SeLe4n.ObjId, oid ≠ x → (eraseRetiredObject st x).objects[oid]? = st.objects[oid]?) ∧
    ((eraseRetiredObject st x).objects[x]? = st.objects[x]? ∨
      (erasableKernelObject st.objects[x]? ∧ (eraseRetiredObject st x).objects[x]? = none)) := by
  by_cases hP : erasableKernelObject st.objects[x]?
  · have hE : eraseRetiredObject st x =
        { st with
          objects := st.objects.erase x
          objectIndexGhost := st.objectIndexGhost.map (·.filter (· != x))
          objectIndexSetGhost := st.objectIndexSetGhost.map (·.erase x)
          lifecycle := { objectTypesGhost := st.lifecycle.objectTypesGhost.map (·.erase x) }
          idPools := returnObjId st.idPools x } := by
      rw [eraseRetiredObject_eq, ite_eq_left ((erasableKindAt_iff st x).mpr hP)]
    rw [hE]
    refine ⟨ObjectStore.invExt_erase st.objects x hInv, rfl, rfl, rfl, rfl,
      fun oid hK => ?_,
      .inr ⟨hP, ObjectStore.getElem?_erase_self st.objects x hInv⟩⟩
    have hNe : ¬(x == oid) = true := by intro h; exact hK (eq_of_beq h).symm
    exact ObjectStore.getElem?_erase_ne st.objects x oid hNe hInv
  · rw [eraseRetiredObject_of_not st x hP]
    exact ⟨hInv, rfl, rfl, rfl, rfl, fun _ _ => rfl, .inl rfl⟩

/-- **A final-delete retire write** of `x`: every key holds what it held, but
`x`, a carved or passive object now absent,
and (WS-SX SX53.2 part 8) the pool whose entry for `x`'s ASID is cleared, `x`
a root that entry binds (`releasedPoolWrite`). -/
def finalRetireWrite (st st' : SystemState) (x : SeLe4n.ObjId) : Prop :=
  ∀ oid : SeLe4n.ObjId, st'.objects[oid]? = st.objects[oid]? ∨
    (oid = x ∧ (carvedAt st oid ∨ erasableKernelObject st.objects[oid]? ∨
        ∃ q, st.objects[oid]? = some (.asidPool q)) ∧
      st'.objects[oid]? = none) ∨
    releasedPoolWrite st st' x oid

/-- WS-SX SX53.2 part 8: **a retire write binds within every pool**: it erases
no pool, makes none, and clears entries alone. -/
theorem finalRetireWrite.poolsBindWithin {st st' : SystemState} {x : SeLe4n.ObjId}
    (F : finalRetireWrite st st' x) : SystemState.poolsBindWithin st st' := by
  intro o p' h
  unfold SystemState.asidPoolAt? at h ⊢
  rcases F o with e | ⟨-, -, hn⟩ | ⟨_, p, q, -, -, -, h1, h2, hB⟩
  · rw [e] at h; exact ⟨p', h, AsidPool.bindsWithin.refl _⟩
  · rw [hn] at h; cases h
  · rw [h2] at h; cases h; rw [h1]; exact ⟨p, rfl, hB⟩

/-- **A retire write keeps every key a predicate admits**, when the predicate
admits neither `x` nor the pool whose entry for `x`'s ASID it clears. -/
theorem finalRetireWrite.objects_of_excluded {st st' : SystemState} {x : SeLe4n.ObjId}
    (F : finalRetireWrite st st' x) (p : SeLe4n.ObjId → Bool) (hx : p x = false)
    (hP : ∀ k, releasedPoolWrite st st' x k → p k = false)
    (o : SeLe4n.ObjId) (ho : p o = true) : st'.objects[o]? = st.objects[o]? := by
  rcases F o with e | ⟨hxo, -, -⟩ | hw
  · exact e
  · subst hxo; rw [hx] at ho; cases ho
  · rw [hP o hw] at ho; cases ho

/-- WS-SX SX53.2 part 5: **a retire write keeps every VSpace root it leaves**:
it erases `x` or rewrites a pool, so a root after it was there
before. -/
theorem finalRetireWrite.vspaceRoot_back {st st' : SystemState} {x : SeLe4n.ObjId}
    (F : finalRetireWrite st st' x) {o : SeLe4n.ObjId} {r : VSpaceRoot}
    (h : st'.objects[o]? = some (KernelObject.vspaceRoot r)) :
    st.objects[o]? = some (KernelObject.vspaceRoot r) := by
  rcases F o with e | ⟨-, -, hn⟩ | ⟨_, _, _, -, -, -, -, h2, -⟩
  · rwa [← e]
  · rw [hn] at h; cases h
  · rw [h2] at h; cases h

/-- **The passive erase as a write**: every key holds what it held, but `x`,
a passive object now absent. -/
theorem eraseRetiredObject_write (st : SystemState) (x : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (oid : SeLe4n.ObjId) :
    (eraseRetiredObject st x).objects[oid]? = st.objects[oid]? ∨
      (oid = x ∧ erasableKernelObject st.objects[oid]? ∧ (eraseRetiredObject st x).objects[oid]? = none) := by
  obtain ⟨-, -, -, -, -, hNe, hAt⟩ := eraseRetiredObject_frame st x hInv
  by_cases hK : oid = x
  · subst hK
    rcases hAt with e | ⟨hp, hn⟩
    · exact .inl e
    · exact .inr ⟨rfl, hp, hn⟩
  · exact .inl (hNe oid hK)

/-- WS-SX SX53.2 part 8: **the passive erase keeps every pool object**: a
passive object is no pool. -/
theorem eraseRetiredObject_asidPoolAt? (st : SystemState) (x : SeLe4n.ObjId)
    (hInv : st.objects.invExt) (o : SeLe4n.ObjId) :
    (eraseRetiredObject st x).asidPoolAt? o = st.asidPoolAt? o := by
  unfold SystemState.asidPoolAt?
  rcases eraseRetiredObject_write st x hInv o with e | ⟨-, hp, hn⟩
  · rw [e]
  · rw [hn]; revert hp
    cases st.objects[o]? with
    | none => intro _; rfl
    | some v => cases v <;> first | (intro _; rfl) | (intro h; simp [erasableKernelObject] at h)

/-- **The passive erase binds as it did.** -/
theorem eraseRetiredObject_asidLookup (st : SystemState) (x : SeLe4n.ObjId)
    (hInv : st.objects.invExt) :
    (eraseRetiredObject st x).asidLookup = st.asidLookup :=
  SystemState.asidLookup_congr (SystemState.asidPoolView_congr
    (eraseRetiredObject_frame st x hInv).2.2.2.2.1
    (eraseRetiredObject_asidPoolAt? st x hInv))

/-- **A passive erase followed by a retire write is a retire write.** -/
theorem finalRetireWrite.of_passive {st st0 st' : SystemState} {x : SeLe4n.ObjId}
    (h0 : ∀ oid : SeLe4n.ObjId, st0.objects[oid]? = st.objects[oid]? ∨
      (oid = x ∧ erasableKernelObject st.objects[oid]? ∧ st0.objects[oid]? = none))
    (hT : st0.asidPools = st.asidPools)
    (h : finalRetireWrite st0 st' x) : finalRetireWrite st st' x := by
  intro oid
  rcases h oid with e | ⟨hx, hcp, hn⟩ | hw
  · rcases h0 oid with e0 | ⟨hx, hp, hn0⟩
    · exact .inl (e.trans e0)
    · exact .inr (.inl ⟨hx, .inr (.inl hp), e.trans hn0⟩)
  · refine .inr (.inl ⟨hx, ?_, hn⟩)
    rcases h0 oid with e0 | ⟨-, -, hn0⟩
    · unfold carvedAt at hcp ⊢; rw [e0] at hcp; exact hcp
    · exfalso
      rcases hcp with (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩) | hp | ⟨q, hq⟩
      · rw [hn0] at hf; cases hf
      · rw [hn0] at hu; cases hu
      · rw [hn0] at hr; cases hr
      · rw [hn0] at hp; cases hp
      · rw [hn0] at hp; exact hp
      · rw [hn0] at hq; cases hq
  · refine .inr (.inr (hw.of_pre hT (fun r hr => ?_) (fun k q hq => ?_)))
    · rcases h0 x with e0 | ⟨-, -, hn0⟩
      · rwa [← e0]
      · rw [hn0] at hr; cases hr
    · unfold SystemState.asidPoolAt? at hq ⊢
      rcases h0 k with e0 | ⟨-, -, hn0⟩
      · rwa [← e0]
      · rw [hn0] at hq; cases hq

/-- **The recorded retire's frame**: the table keeps its invariant; the
scheduler, the machine and the tree are unchanged; and the objects change by a
final-delete retire write of `x`. -/
theorem retireMemoryObject_frame (ec : Concurrency.CoreId) (x : SeLe4n.ObjId)
    (st : SystemState) (hInv : st.objects.invExt) :
    (retireMemoryObject ec x st).objects.invExt ∧
    (retireMemoryObject ec x st).scheduler = st.scheduler ∧
    (retireMemoryObject ec x st).machine = st.machine ∧
    (retireMemoryObject ec x st).cdt = st.cdt ∧
    finalRetireWrite st (retireMemoryObject ec x st) x := by
  unfold retireMemoryObject
  obtain ⟨i2, -, hO, -⟩ := retireCarvedObject_frame st x hInv
  obtain ⟨s2, m2, c2⟩ := retireCarvedObject_scheduler_machine_cdt st x
  have hW : finalRetireWrite st (retireCarvedObject st x) x := by
    intro oid
    by_cases hK : oid = x
    · subst hK
      rcases hO oid with e | ⟨hc, hn⟩ | hw
      · exact .inl e
      · exact .inr (.inl ⟨rfl, .inl hc, hn⟩)
      · exact .inr (.inr hw)
    · rcases retireCarvedObject_objects_ne st x oid hK hInv with e2 | hw
      · exact .inl e2
      · exact .inr (.inr hw)
  have hAll : ∀ s : SystemState, s.objects = (retireCarvedObject st x).objects →
      s.scheduler = (retireCarvedObject st x).scheduler →
      s.machine = (retireCarvedObject st x).machine →
      s.cdt = (retireCarvedObject st x).cdt →
      s.objects.invExt ∧ s.scheduler = st.scheduler ∧ s.machine = st.machine ∧
        s.cdt = st.cdt ∧ finalRetireWrite st s x := by
    intro s hO hSc hM hC
    refine ⟨hO ▸ i2, hSc.trans s2, hM.trans m2, hC.trans c2,
      ?_⟩
    unfold finalRetireWrite releasedPoolWrite at hW ⊢; rw [hO]; exact hW
  split
  · exact hAll _ ((asidReleaseRound_objects _ _ _))
      ((asidReleaseRound_scheduler _ _ _))
      ((asidReleaseRound_machine _ _ _))
      ((asidReleaseRound_cdt _ _ _))
  · split
    · next p hPx =>
      have hO : st.objects[x]? = some (.asidPool p) := by
        unfold SystemState.asidPoolAt? at hPx; split at hPx
        · next hX => cases hPx; exact hX
        · cases hPx
      refine ⟨by rw [deleteAsidPoolAt_objects]; exact ObjectStore.invExt_erase _ _ hInv,
        deleteAsidPoolAt_scheduler .., deleteAsidPoolAt_machine .., deleteAsidPoolAt_cdt .., ?_⟩
      intro oid
      rw [deleteAsidPoolAt_objects]
      by_cases hK : oid = x
      · subst hK
        exact .inr (.inl ⟨rfl, .inr (.inr ⟨p, hO⟩), ObjectStore.getElem?_erase_self _ _ hInv⟩)
      · exact .inl (ObjectStore.getElem?_erase_ne _ _ _ (fun h => hK (eq_of_beq h).symm) hInv)
    · exact hAll _ rfl rfl rfl rfl

/-- **What the retire does to the carve records**: a target it takes out leaves
them; nothing else writes them. -/
noncomputable def finalRetireCarves (st : SystemState) (target : UInt32) :
    CarveRecords → CarveRecords :=
  if finalRetireTaken st target then (·.retire ⟨target⟩) else id

/-- **The retire's frame**: the table keeps its invariant; the scheduler and
the machine are unchanged, and the tree but for its carve records
(`finalRetireCarves`); and the objects change by a final-delete
retire write of the target. -/
theorem retireFinalObject_frame (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) :
    (retireFinalObject ec target named st).objects.invExt ∧
    (retireFinalObject ec target named st).scheduler = st.scheduler ∧
    (retireFinalObject ec target named st).machine = st.machine ∧
    (retireFinalObject ec target named st).cdt =
      st.cdt.withCarves (finalRetireCarves st target) ∧
    finalRetireWrite st (retireFinalObject ec target named st)
      (⟨target⟩ : SeLe4n.ObjId) := by
  rcases retireFinalObject_cases ec target named st with ⟨hT, e⟩ | ⟨-, -, hT, e⟩
  · rw [e, finalRetireCarves, hT]
    simp only [Bool.false_eq_true, ↓reduceIte, CapDerivationTree.withCarves_id]
    exact ⟨hInv, rfl, rfl, rfl, fun _ => .inl rfl⟩
  · rw [e, finalRetireCarves, hT, ite_eq_left rfl]
    obtain ⟨i0, s0, m0, c0, a0, -, -⟩ :=
      eraseRetiredObject_frame (st.retireCarve ⟨target⟩) ⟨target⟩ hInv
    obtain ⟨i, s, m, c, w⟩ := retireMemoryObject_frame ec ⟨target⟩ _ i0
    exact ⟨i, s.trans s0, m.trans m0, c.trans c0,
      finalRetireWrite.of_passive
        (eraseRetiredObject_write (st.retireCarve ⟨target⟩) ⟨target⟩ hInv) a0 w⟩

/-- WS-SX SX53.2 part 5, part 8: **the retire binds no ASID**: it keeps the
pool table and clears at most the erased root's entry in its pool object
(`retireCarvedObject`), so every binding after it was one before it. -/
theorem retireFinalObject_asidLookup_sub (ec : Concurrency.CoreId) (target : UInt32) (named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) (a : SeLe4n.ASID) (o : SeLe4n.ObjId) :
    (retireFinalObject ec target named st).asidLookup a = some o → st.asidLookup a = some o :=
  SystemState.asidLookup_of_poolsBindWithin_sub (fun _ _ h => retireFinalObject_poolAt? ec target named st h)
    (retireFinalObject_frame ec target named st hInv).2.2.2.2.poolsBindWithin

/-- **The object kinds a final-delete retire touches without erasing them as a
thread or a scheduling context**: the memory kinds (`memoryKindOrAbsent`) and the
four passive kinds.  None is a TCB or a scheduling context, so none feeds the
scheduler; the one thread or context a retire can take out is erased whole,
detached first (`retireFinalObject_touched`). -/
def retireTouched : Option KernelObject → Prop
  | some (.tcb _) => False
  | some (.schedContext _) => False
  | _ => True

/-- **A thread or a scheduling context**, read off a key (`schedulingKindAt`). -/
def schedulingKernelObject : Option KernelObject → Prop
  | some (.tcb _) => True
  | some (.schedContext _) => True
  | _ => False

theorem schedulingKindAt_iff (st : SystemState) (x : SeLe4n.ObjId) :
    schedulingKindAt st x = true ↔ schedulingKernelObject st.objects[x]? := by
  unfold schedulingKindAt SystemState.getObjectType?
  cases st.objects[x]? with
  | none => simp [schedulingKernelObject]
  | some o => cases o <;> simp [schedulingKernelObject, KernelObject.objectType]

/-- **A retire write touches only what a retire may touch**: every key holds
what it held, or a kind `retireTouched` admits on both sides, or it is the
target, a thread or a scheduling context now absent. -/
theorem finalRetireWrite.touched {st st' : SystemState} {x : SeLe4n.ObjId}
    (h : finalRetireWrite st st' x) (oid : SeLe4n.ObjId) :
    st'.objects[oid]? = st.objects[oid]? ∨
      (retireTouched st.objects[oid]? ∧ retireTouched st'.objects[oid]?) ∨
      (oid = x ∧ st'.objects[oid]? = none ∧ schedulingKernelObject st.objects[oid]?) := by
  rcases h oid with e | ⟨hx, hcp, hn⟩ | ⟨_, _, _, -, -, -, h1, h2, -⟩
  · exact .inl e
  · rcases hcp with (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩) | hp | ⟨q, hq⟩
    · exact .inr (.inl ⟨by rw [hf]; trivial, by rw [hn]; trivial⟩)
    · exact .inr (.inl ⟨by rw [hu]; trivial, by rw [hn]; trivial⟩)
    · exact .inr (.inl ⟨by rw [hr]; trivial, by rw [hn]; trivial⟩)
    · exact .inr (.inl ⟨by rw [hp]; trivial, by rw [hn]; trivial⟩)
    · revert hp
      cases hO : st.objects[oid]? with
      | none => intro _; exact .inr (.inl ⟨trivial, by rw [hn]; trivial⟩)
      | some o =>
        cases o <;> first
          | (intro _; exact .inr (.inl ⟨trivial, by rw [hn]; trivial⟩))
          | (intro _; exact .inr (.inr ⟨hx, hn, trivial⟩))
          | (intro h; simp [erasableKernelObject] at h)
    · exact .inr (.inl ⟨by rw [hq]; trivial, by rw [hn]; trivial⟩)
  · rw [h1, h2]; exact .inr (.inl ⟨trivial, trivial⟩)

/-- **The retire writes an object only as its admission allows**: none, or as
the admitted retire of its target (`finalRetireAdmitted`). -/
theorem retireFinalObject_admitted (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) :
    (retireFinalObject ec target named st).objects = st.objects ∨
      finalRetireAdmitted st (⟨target⟩ : SeLe4n.ObjId) = true := by
  rcases retireFinalObject_cases ec target named st with ⟨-, e⟩ | ⟨-, h, -, -⟩
  · rw [e]; exact .inl rfl
  · exact .inr h

/-- An admitted retire of a passive object retires a quiescent one. -/
theorem finalRetireAdmitted.retirable {st : SystemState} {x : SeLe4n.ObjId}
    (h : finalRetireAdmitted st x = true) (hP : passiveKernelObject st.objects[x]?) :
    passiveObjectQuiescent st x = true := by
  unfold finalRetireAdmitted at h
  rw [(passiveKindAt_iff st x).mpr hP] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1

/-- An admitted retire of a thread or a scheduling context retires one
`schedulingObjectRetirable` admits. -/
theorem finalRetireAdmitted.schedulingRetirable {st : SystemState} {x : SeLe4n.ObjId}
    (h : finalRetireAdmitted st x = true) (hS : schedulingKindAt st x = true) :
    schedulingObjectRetirable st x = true := by
  unfold finalRetireAdmitted at h
  rw [hS] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

/-- A CNode whose occupancy links head nowhere answers every lookup empty
(`CNode.occ_agree`). -/
theorem CNode.lookup_none_of_occHead_zero {cn : CNode} (h : (cn.occHead == 0) = true)
    (s : SeLe4n.Slot) : cn.lookup s = none := by
  obtain ⟨L, hE⟩ := cn.occ_links
  have h0 : cn.occHead = 0 := by simpa using h
  rw [h0] at hE
  have hN := (show SlotOccupancy.EncodesBy _ _ 0 L from hE).none_of_head_zero s.toNat
  show slotArrayGet cn.cells s = none
  unfold slotArrayGet
  split
  · next hs =>
    change SlotOccupancy.occupied cn.cells _ = _ at hN
    unfold SlotOccupancy.occupied at hN
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs] at hN
    simpa using hN
  · rfl

/-- **A quiescent passive object holds no capability**: only a CNode has slots
among the passive kinds, and a quiescent one has every slot empty. -/
theorem passiveObjectQuiescent.slotCap {st : SystemState} {x : SeLe4n.ObjId}
    (h : passiveObjectQuiescent st x = true) (o : KernelObject) (hO : st.objects[x]? = some o)
    (s : SeLe4n.Slot) : o.slotCap s = none := by
  unfold passiveObjectQuiescent SystemState.getObject? at h
  rw [hO] at h
  cases o with
  | cnode cn => exact CNode.lookup_none_of_occHead_zero h s
  | _ => first | rfl | (simp at h)

/-- **A quiescent endpoint's own link**: its ring is empty. -/
theorem passiveObjectQuiescent_endpoint {st : SystemState} {x : SeLe4n.ObjId} {ep : Endpoint}
    (h : passiveObjectQuiescent st x = true) (hE : st.objects[x]? = some (.endpoint ep)) :
    ep.waitHeadCode = 0 := by
  unfold passiveObjectQuiescent at h
  rw [SystemState.getObject?_eq_getElem, hE] at h
  simpa only [beq_iff_eq] using h

/-- **A quiescent notification's own links**: no waiter, no bound thread and no
bound scheduling context. -/
theorem passiveObjectQuiescent_notification {st : SystemState} {x : SeLe4n.ObjId}
    {n : Notification} (h : passiveObjectQuiescent st x = true)
    (hN : st.objects[x]? = some (.notification n)) :
    n.waitHead = none ∧ n.boundTCBCode = 0 ∧ n.schedContextCode = 0 := by
  unfold passiveObjectQuiescent at h
  rw [SystemState.getObject?_eq_getElem, hN] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [Notification.waitHead, h.1.1]
  exact ⟨rfl, h.1.2, h.2⟩

/-- **A quiescent reply's own links**: no caller, no live stash (the receiver it
records stashes it no more), and no stack link. -/
theorem passiveObjectQuiescent_reply {st : SystemState} {x : SeLe4n.ObjId} {r : Reply}
    (h : passiveObjectQuiescent st x = true) (hR : st.objects[x]? = some (.reply r)) :
    r.callerCode = 0 ∧ st.replyStashedAt ⟨x.word⟩ r = false ∧ r.prev = none ∧ r.next = none := by
  unfold passiveObjectQuiescent at h
  rw [SystemState.getObject?_eq_getElem, hR] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **What the retire guard reads of a thread it admits**: the thread stored
under its own id, no idle thread, quiescent and held by no core. -/
theorem threadRetirable_parts {st : SystemState} {x : SeLe4n.ObjId}
    (h : threadRetirable st x = true) :
    ∃ t, st.objects[x]? = some (.tcb t) ∧ t.tid.val = x.val ∧ isIdleThreadId t.tid = false ∧
      threadQuiescent t = true ∧ threadHeldOnSomeCore st t.tid = false := by
  unfold threadRetirable SystemState.getObject? at h
  cases hO : st.objects[x]? with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    cases o with
    | tcb t =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact ⟨t, rfl, congrArg UInt32.toNat h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    | _ => cases h

/-- **A retired thread runs on no core**: the retire admits a thread only when
no core's committed current slot names it, so a final delete of a thread another
core was running retires it only once its finalisation has vacated that core's
slot.  What the core's hardware still runs there is the remote-core stall's to
settle before the delete returns (`Concurrency.stallChangedCores`, run by the
syscall entry after its commit against these same current slots). -/
theorem threadRetirable_currentNowhere {st : SystemState} {x : SeLe4n.ObjId}
    (h : threadRetirable st x = true) (c : Concurrency.CoreId) :
    st.scheduler.currentOnCore c ≠ some ⟨x.word⟩ := by
  obtain ⟨t, -, hTid, -, -, hHeld⟩ := threadRetirable_parts h
  intro hCur
  have hId : t.tid = ⟨x.word⟩ := by
    cases hT : t.tid; simp_all; exact UInt32.toNat_inj.mp hTid
  have hNot : threadCurrentOnSomeCore st t.tid = false := by
    unfold threadHeldOnSomeCore at hHeld
    simp only [Bool.or_eq_false_iff] at hHeld
    exact hHeld.1.1
  rw [hId] at hNot
  have := (threadCurrentOnSomeCore_iff st ⟨x.word⟩).mpr ⟨c, hCur⟩
  rw [hNot] at this; cases this

/-- **What the retire guard reads of a scheduling context it admits.** -/
theorem schedContextRetirable_parts {st : SystemState} {x : SeLe4n.ObjId}
    (h : schedContextRetirable st x = true) :
    ∃ sc, st.objects[x]? = some (.schedContext sc) ∧ sc.boundThreadCode = 0 ∧
      sc.scReply = none ∧ sc.releaseCoreCode = noReleaseCoreWord ∧
      sc.yieldFromCode = 0 ∧ sc.notificationCode = 0 := by
  unfold schedContextRetirable SystemState.getObject? at h
  cases hO : st.objects[x]? with
  | none => rw [hO] at h; cases h
  | some o =>
    rw [hO] at h
    cases o with
    | schedContext sc =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      exact ⟨sc, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    | _ => cases h

/-- A thread the scan admits is the one `threadRetirable` reads. -/
theorem schedulingObjectRetirable_tcb {st : SystemState} {x : SeLe4n.ObjId} {t : TCB}
    (h : schedulingObjectRetirable st x = true) (hT : st.objects[x]? = some (.tcb t)) :
    threadRetirable st x = true := by
  unfold schedulingObjectRetirable at h
  have : schedContextRetirable st x = false := by
    unfold schedContextRetirable SystemState.getObject?; rw [hT]
  rw [this, Bool.or_false] at h; exact h

/-- A scheduling context the scan admits is the one `schedContextRetirable`
reads. -/
theorem schedulingObjectRetirable_schedContext {st : SystemState} {x : SeLe4n.ObjId}
    {sc : SchedContext} (h : schedulingObjectRetirable st x = true)
    (hS : st.objects[x]? = some (.schedContext sc)) :
    schedContextRetirable st x = true := by
  unfold schedulingObjectRetirable at h
  have : threadRetirable st x = false := by
    unfold threadRetirable SystemState.getObject?; rw [hS]
  rw [this, Bool.false_or] at h; exact h

/-- **A quiescent thread holds no capability**: all five slots are empty. -/
theorem threadQuiescent.slotCap {t : TCB} (h : threadQuiescent t = true) (s : SeLe4n.Slot) :
    (KernelObject.tcb t).slotCap s = none := by
  unfold threadQuiescent threadLinksQuiescent at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  have h0 : t.cspaceRootCap = none := h.1.1.1.1.2
  have h1 : t.vspaceRootCap = none ∧ t.ipcBufferCap = none ∧ t.faultHandlerCap = none ∧
      t.timeoutHandlerCap = none :=
    ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  show t.spaceSlotCap s = none
  unfold TCB.spaceSlotCap
  split
  · next hs =>
    have : s.toNat = 0 ∨ s.toNat = 1 ∨ s.toNat = 2 ∨ s.toNat = 3 ∨ s.toNat = 4 := by omega
    rcases this with e | e | e | e | e
    · simp only [e]; exact h0
    · simp only [e]; exact h1.1
    · simp only [e]; exact h1.2.1
    · simp only [e]; exact h1.2.2.1
    · simp only [e]; exact h1.2.2.2
  · rfl

/-- **An admitted retire erases an object that holds no capability.** -/
theorem finalRetireAdmitted.slotCap {st : SystemState} {x : SeLe4n.ObjId}
    (hAdm : finalRetireAdmitted st x = true) (hp : erasableKernelObject st.objects[x]?)
    (o : KernelObject) (hO : st.objects[x]? = some o) (s : SeLe4n.Slot) : o.slotCap s = none := by
  cases o with
  | tcb t =>
    have hS : schedulingKindAt st x = true := (schedulingKindAt_iff st x).mpr (by rw [hO]; trivial)
    obtain ⟨t', hT', -, -, hQ, -⟩ :=
      threadRetirable_parts (schedulingObjectRetirable_tcb (finalRetireAdmitted.schedulingRetirable hAdm hS) hO)
    rw [hO] at hT'; cases hT'
    exact threadQuiescent.slotCap hQ s
  | schedContext _ => rfl
  | _ =>
    have hP : passiveKernelObject st.objects[x]? := by
      rw [hO] at hp ⊢; exact hp
    exact passiveObjectQuiescent.slotCap
      (finalRetireAdmitted.retirable hAdm hP) _ hO s

/-- **What the retire touches, key by key**: what it held, or a kind
`retireTouched` admits on both sides, or a thread or scheduling context the
retire admitted as detached (`schedulingObjectRetirable`), now absent. -/
theorem retireFinalObject_touched (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) (oid : SeLe4n.ObjId) :
    (retireFinalObject ec target named st).objects[oid]? = st.objects[oid]? ∨
      (retireTouched st.objects[oid]? ∧
        retireTouched (retireFinalObject ec target named st).objects[oid]?) ∨
      ((retireFinalObject ec target named st).objects[oid]? = none ∧
        schedulingKernelObject st.objects[oid]? ∧ schedulingObjectRetirable st oid = true) := by
  rcases retireFinalObject_admitted ec target named st with hE | hAdm
  · rw [hE]; exact .inl rfl
  rcases ((retireFinalObject_frame ec target named st hInv).2.2.2.2).touched oid with
    e | t | ⟨hx, hn, hS⟩
  · exact .inl e
  · exact .inr (.inl t)
  · subst hx
    exact .inr (.inr ⟨hn, hS,
      finalRetireAdmitted.schedulingRetirable hAdm ((schedulingKindAt_iff st _).mpr hS)⟩)

/-- **What a quiescent thread's codes are**, flattened in the order
`threadQuiescent` reads them. -/
theorem threadQuiescent_codes {t : TCB} (h : threadQuiescent t = true) :
    t.threadState = .Inactive ∧ t.ipcStateCode = 0 ∧
    t.pendingMessage = none ∧ t.waitNextCode = 0 ∧ t.waitPrevCode = 0 ∧ t.runCoreCode = SeLe4n.Kernel.Concurrency.numCores ∧
    t.scBindingScCode = 0 ∧ t.scBindingOwnerCode = 0 ∧
    t.boundNotificationCode = 0 ∧ t.replyObjectCode = 0 ∧ t.pendingReceiveReplyCode = 0 ∧
    t.yieldToCode = 0 ∧ t.cspaceRootCap = none ∧
    t.vspaceRootCap = none ∧ t.ipcBufferCap = none ∧ t.faultHandlerCap = none ∧
    t.timeoutHandlerCap = none := by
  unfold threadQuiescent threadLinksQuiescent at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] at h
  exact h

/-- A quiescent thread is ready: both of its state words are zero. -/
theorem threadQuiescent_ipcState {t : TCB} (h : threadQuiescent t = true) :
    t.ipcState = .ready := by
  obtain ⟨-, h1, -⟩ := threadQuiescent_codes h
  unfold TCB.ipcState; rw [h1]; rfl

/-- **What a thread quiescent on its links has for codes**, flattened in the
order `threadLinksQuiescent` reads them: the thread a finalisation leaves, its
space slots aside. -/
theorem threadLinksQuiescent_codes {t : TCB} (h : threadLinksQuiescent t = true) :
    t.threadState = .Inactive ∧ t.ipcStateCode = 0 ∧
    t.pendingMessage = none ∧ t.waitNextCode = 0 ∧ t.waitPrevCode = 0 ∧ t.runCoreCode = SeLe4n.Kernel.Concurrency.numCores ∧
    t.scBindingScCode = 0 ∧ t.scBindingOwnerCode = 0 ∧
    t.boundNotificationCode = 0 ∧ t.replyObjectCode = 0 ∧ t.pendingReceiveReplyCode = 0 ∧
    t.yieldToCode = 0 := by
  unfold threadLinksQuiescent at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, and_assoc] at h
  exact h

/-- A quiescent thread is quiescent on its links. -/
theorem threadLinksQuiescent_of_quiescent {t : TCB} (h : threadQuiescent t = true) :
    threadLinksQuiescent t = true := by
  unfold threadQuiescent at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- A thread quiescent on its links is ready: both of its state words are zero. -/
theorem threadLinksQuiescent_ipcState {t : TCB} (h : threadLinksQuiescent t = true) :
    t.ipcState = .ready := by
  obtain ⟨-, h1, -⟩ := threadLinksQuiescent_codes h
  unfold TCB.ipcState; rw [h1]; rfl

/-- The passive erase of a passive object leaves its key empty. -/
theorem eraseRetiredObject_self {st : SystemState} {x : SeLe4n.ObjId}
    (hP : erasableKernelObject st.objects[x]?) (hInv : st.objects.invExt) :
    (eraseRetiredObject st x).objects[x]? = none := by
  rw [eraseRetiredObject_eq]
  rw [ite_eq_left ((erasableKindAt_iff st x).mpr hP)]
  exact ObjectStore.getElem?_erase_self st.objects x hInv

/-- **After the passive erase no passive object stands at `x`.** -/
theorem eraseRetiredObject_not_passive (st : SystemState) (x : SeLe4n.ObjId)
    (hInv : st.objects.invExt) : ¬ erasableKernelObject (eraseRetiredObject st x).objects[x]? := by
  by_cases hP0 : erasableKernelObject st.objects[x]?
  · rw [eraseRetiredObject_self hP0 hInv]; exact fun h => h
  · rw [eraseRetiredObject_of_not st x hP0]; exact hP0

/-- **A retire write at a key holding no passive object touches only the memory
kinds.** -/
theorem finalRetireWrite.memoryKindOrAbsent {st st' : SystemState} {x : SeLe4n.ObjId}
    (h : finalRetireWrite st st' x) (hNP : ¬ erasableKernelObject st.objects[x]?)
    (oid : SeLe4n.ObjId) :
    st'.objects[oid]? = st.objects[oid]? ∨
      (memoryKindOrAbsent st.objects[oid]? ∧ memoryKindOrAbsent st'.objects[oid]?) := by
  rcases h oid with e | ⟨hx, hcp, hn⟩ | ⟨_, _, _, -, -, -, h1, h2, -⟩
  · exact .inl e
  · refine .inr ⟨?_, by rw [hn]; trivial⟩
    rcases hcp with (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩) | hp | ⟨q, hq⟩
    · rw [hf]; trivial
    · rw [hu]; trivial
    · rw [hr]; trivial
    · rw [hp]; trivial
    · subst hx; exact absurd hp hNP
    · rw [hq]; trivial
  · rw [h1, h2]; exact .inr ⟨trivial, trivial⟩

/-- **What the retire leaves at each key**: what it held, or — where it held no
thread and no capability — nothing, or (WS-SX SX53.2 part 8) the
pool whose entry it clears. -/
theorem retireFinalObject_key (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) (oid : SeLe4n.ObjId) :
    (retireFinalObject ec target named st).objects[oid]? = st.objects[oid]? ∨
      ((∀ o, st.objects[oid]? = some o → ∀ s, o.slotCap s = none) ∧
        (∀ t, st.objects[oid]? = some (.tcb t) → threadRetirable st oid = true) ∧
        ((retireFinalObject ec target named st).objects[oid]? = none ∨
          ∃ p, (retireFinalObject ec target named st).objects[oid]? = some (.asidPool p))) := by
  rcases retireFinalObject_admitted ec target named st with hE | hAdm
  · rw [hE]; exact .inl rfl
  have hW := (retireFinalObject_frame ec target named st hInv).2.2.2.2
  generalize retireFinalObject ec target named st = st' at hW ⊢
  rcases hW oid with e | ⟨hxo, hcp, hn⟩ | ⟨_, _, p', -, -, -, h1, h2, -⟩
  · exact .inl e
  · refine .inr ⟨?_, ?_, .inl hn⟩
    · intro o hO s
      rcases hcp with (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩) | hp | ⟨q, hq⟩
      · rw [hf] at hO; cases hO; rfl
      · rw [hu] at hO; cases hO; rfl
      · rw [hr] at hO; cases hO; rfl
      · rw [hp] at hO; cases hO; rfl
      · subst hxo
        exact finalRetireAdmitted.slotCap hAdm hp o hO s
      · rw [hq] at hO; cases hO; rfl
    · intro t hT
      rcases hcp with (⟨f, hf⟩ | ⟨u, hu⟩ | ⟨r, hr⟩ | ⟨p, hp⟩) | hp | ⟨q, hq⟩
      · rw [hf] at hT; cases hT
      · rw [hu] at hT; cases hT
      · rw [hr] at hT; cases hT
      · rw [hp] at hT; cases hT
      rotate_left
      · rw [hq] at hT; cases hT
      · subst hxo
        exact schedulingObjectRetirable_tcb (finalRetireAdmitted.schedulingRetirable hAdm
          ((schedulingKindAt_iff st _).mpr (by rw [hT]; trivial))) hT
  · exact .inr ⟨fun o hO s => (by rw [h1] at hO; cases hO; rfl),
      fun t hT => (by rw [h1] at hT; cases hT), .inr ⟨p', h2⟩⟩

/-- **The retire keeps or clears every slot's binding words** (WS-SX SX15.1):
the sibling of `retireFinalObject_key`, which forgets them; a key it writes is
left empty or holding a pool, neither of which holds a binding word. -/
theorem retireFinalObject_bindingWordsKeptOrCleared (ec : Concurrency.CoreId)
    (target named : UInt32) (st : SystemState) (hInv : st.objects.invExt) :
    bindingWordsKeptOrCleared st (retireFinalObject ec target named st) := fun x => by
  rcases retireFinalObject_key ec target named st hInv x with e | ⟨-, -, hn | ⟨p, hp⟩⟩
  · exact .inl (by rw [e])
  · exact .inr (by rw [hn]; rfl)
  · exact .inr (by rw [hp]; rfl)

/-- **The retire makes no thread**: a thread after it was there before. -/
theorem retireFinalObject_tcb_back (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {oid : SeLe4n.ObjId} {t : TCB}
    (h : (retireFinalObject ec target named st).objects[oid]? = some (.tcb t)) :
    st.objects[oid]? = some (.tcb t) := by
  rcases retireFinalObject_key ec target named st hInv oid with e | ⟨-, -, hn | ⟨p, hp⟩⟩
  · rw [← e]; exact h
  · rw [hn] at h; cases h
  · rw [hp] at h; cases h

/-- **The retire keeps every thread but one it admits as detached**, key by
key: a thread stays, or the retire guard admitted it (`threadRetirable`) and it
is gone. -/
theorem retireFinalObject_tcb_cases (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {oid : SeLe4n.ObjId} {t : TCB}
    (h : st.objects[oid]? = some (.tcb t)) :
    (retireFinalObject ec target named st).objects[oid]? = some (.tcb t) ∨
      ((retireFinalObject ec target named st).objects[oid]? = none ∧
        threadRetirable st oid = true) := by
  rcases retireFinalObject_key ec target named st hInv oid with e | ⟨-, hR, hn | ⟨p, hp⟩⟩
  · rw [e]; exact .inl h
  · exact .inr ⟨hn, hR t h⟩
  · exfalso
    rcases (retireFinalObject_frame ec target named st hInv).2.2.2.2 oid with
      e | ⟨-, -, hn'⟩ | ⟨_, _, _, -, -, -, h1, -, -⟩
    · rw [e, h] at hp; cases hp
    · rw [hn'] at hp; cases hp
    · rw [h] at h1; cases h1

/-- **The retire keeps a thread that holds a capability**: a thread with a
filled space slot is not quiescent, so the retire guard refuses it. -/
theorem retireFinalObject_getTcb?_of_slotCap (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {tid : SeLe4n.ThreadId} {t : TCB}
    (h : st.getTcb? tid = some t) {s : SeLe4n.Slot} (hs : (t.spaceSlotCap s).isSome = true) :
    (retireFinalObject ec target named st).getTcb? tid = some t := by
  have hPre := (SystemState.getTcb?_eq_some_iff st tid t).mp h
  refine (SystemState.getTcb?_eq_some_iff _ tid t).mpr ?_
  rcases retireFinalObject_tcb_cases ec target named st hInv hPre with e | ⟨-, hR⟩
  · exact e
  · obtain ⟨t', hT', -, -, hQ, -⟩ := threadRetirable_parts hR
    rw [hPre] at hT'; cases hT'
    have := threadQuiescent.slotCap hQ s
    simp only [KernelObject.slotCap] at this
    rw [this] at hs; cases hs

/-- **The retire keeps every thread the retire guard refuses.** -/
theorem retireFinalObject_tcb_kept (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {oid : SeLe4n.ObjId} {t : TCB}
    (h : st.objects[oid]? = some (.tcb t)) (hR : threadRetirable st oid = false) :
    (retireFinalObject ec target named st).objects[oid]? = some (.tcb t) := by
  rcases retireFinalObject_tcb_cases ec target named st hInv h with e | ⟨-, h'⟩
  · exact e
  · rw [hR] at h'; cases h'

/-- **The retire keeps every slot's capability**: a key it changes held none. -/
theorem retireFinalObject_slotCapAt (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) (r : SlotRef) :
    (retireFinalObject ec target named st).slotCapAt r = st.slotCapAt r := by
  rw [SystemState.slotCapAt_eq_bind, SystemState.slotCapAt_eq_bind]
  rcases retireFinalObject_key ec target named st hInv r.cnode with e | ⟨hb, -, ha⟩
  · rw [e]
  · have l : ((retireFinalObject ec target named st).objects[r.cnode]?).bind
        (fun o => o.slotCap r.slot) = none := by
      rcases ha with hn | ⟨q, hq⟩
      · rw [hn]; rfl
      · rw [hq]; rfl
    have r' : (st.objects[r.cnode]?).bind (fun o => o.slotCap r.slot) = none := by
      cases hs : st.objects[r.cnode]? with
      | none => rfl
      | some o => exact hb o hs r.slot
    rw [l, r']

/-- **The retire keeps every CNode slot lookup.** -/
theorem retireFinalObject_lookupSlotCap (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) (r : SlotRef) :
    SystemState.lookupSlotCap (retireFinalObject ec target named st) r =
      SystemState.lookupSlotCap st r := by
  rcases retireFinalObject_key ec target named st hInv r.cnode with e | ⟨hb, -, ha⟩
  · unfold SystemState.lookupSlotCap SystemState.lookupCNode; rw [e]
  · have hR : SystemState.lookupSlotCap st r = none := by
      unfold SystemState.lookupSlotCap SystemState.lookupCNode
      cases hs : st.objects[r.cnode]? with
      | none => rfl
      | some o =>
        cases o with
        | cnode cn => exact hb _ hs r.slot
        | _ => rfl
    rw [hR]
    unfold SystemState.lookupSlotCap SystemState.lookupCNode
    rcases ha with hn | ⟨q, hq⟩
    · rw [hn]
    · rw [hq]

/-- **The retire makes no untyped**: a key that held none holds none after. -/
theorem retireFinalObject_getUntyped?_none (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {u : SeLe4n.ObjId}
    (h : st.getUntyped? u = none) :
    (retireFinalObject ec target named st).getUntyped? u = none := by
  rw [SystemState.getUntyped?_eq_bind] at h ⊢
  rcases (retireFinalObject_frame ec target named st hInv).2.2.2.2 u with e | ⟨-, -, hn⟩ |
      ⟨_, _, _, -, -, -, -, h5, -⟩
  · rw [e]; exact h
  · rw [hn]; rfl
  · rw [h5]; rfl

-- ============================================================================
-- §6  The retire keeps the teardown's state well formed
-- ============================================================================

/-- **Retiring a carved object keeps the teardown's state well formed and only
shrinks roots**: every root after it was a root before it, and a retired root's
ASID leaves the table with it — the one entry naming it, as the table and the
roots agree and distinct roots carry distinct ASIDs. -/
theorem retireCarvedObject_preserves_teardownWellFormed (st : SystemState) (x : SeLe4n.ObjId)
    (hW : teardownWellFormed st) :
    teardownWellFormed (retireCarvedObject st x) ∧ vspaceRootsShrink st (retireCarvedObject st x) := by
  obtain ⟨hI, hB⟩ := hW
  obtain ⟨hI', -, -, hSelf⟩ := retireCarvedObject_frame st x hI
  -- every key but `x` keeps its root (a pool the retire writes is no root)
  have hNeR : ∀ (o : SeLe4n.ObjId), o ≠ x → ∀ r : VSpaceRoot,
      (retireCarvedObject st x).objects[o]? = some (KernelObject.vspaceRoot r) ↔
        st.objects[o]? = some (KernelObject.vspaceRoot r) := by
    intro o h r
    rcases retireCarvedObject_objects_ne st x o h hI with e | ⟨_, _, _, -, -, -, h4, h5, -⟩
    · rw [e]
    · rw [h4, h5]; simp
  have hBack : ∀ (o : SeLe4n.ObjId) (r : VSpaceRoot),
      (retireCarvedObject st x).objects[o]? = some (KernelObject.vspaceRoot r) →
      st.objects[o]? = some (KernelObject.vspaceRoot r) := by
    intro o r h
    by_cases hx : o = x
    · subst hx
      rcases (retireCarvedObject_frame st o hI).2.2.1 o with e | ⟨-, hn⟩ |
          ⟨_, _, _, -, -, -, -, h5, -⟩
      · rwa [← e]
      · rw [hn] at h; cases h
      · rw [h5] at h; cases h
    · exact (hNeR o hx r).1 h
  -- the retire clears at most the retired root's entry, and binds nothing
  have hLk : ∀ a o, (retireCarvedObject st x).asidLookup a = some o → st.asidLookup a = some o :=
    fun a o h => SystemState.asidLookup_of_poolsBindWithin (retireCarvedObject_asidPools st x)
      (retireCarvedObject_poolsBindWithin st x hI) h
  have hF := Architecture.leafWordsFall_of_objectsFall (st := st) (st' := retireCarvedObject st x)
    (Architecture.objectsFall_of_each fun o => by
      rcases (retireCarvedObject_frame st x hI).2.2.1 o with e | ⟨-, hn⟩ |
          ⟨_, _, _, -, -, -, -, h5, -⟩
      · exact .inl e
      · exact .inr ⟨fun _ h => (by rw [hn] at h; cases h), fun _ h => (by rw [hn] at h; cases h)⟩
      · exact .inr ⟨fun _ h => (by rw [h5] at h; cases h), fun _ h => (by rw [h5] at h; cases h)⟩)
  have hShrink : vspaceRootsShrink st (retireCarvedObject st x) :=
    fun oid r' h' => ⟨r', hBack oid r' h', rfl, fun _ _ hm => hm, hF oid, Architecture.entriesFall.refl _,
      hLk _ _⟩
  refine ⟨?_, hShrink⟩
  have hLkE := retireCarvedObject_asidLookup st x hI
  cases hR : st.getVSpaceRoot? x with
  | none =>
    rw [hR] at hLkE
    refine teardownWellFormed_of_roots_eq hI' hLkE (fun o r => ⟨hBack o r, fun h => ?_⟩) ⟨hI, hB⟩
    by_cases hx : o = x
    · subst hx
      rw [(SystemState.getVSpaceRoot?_eq_some_iff st o r).mpr h] at hR; cases hR
    · exact (hNeR o hx r).2 h
  | some r0 =>
    rw [hR] at hLkE
    dsimp only at hLkE
    have hX : st.objects[x]? = some (KernelObject.vspaceRoot r0) :=
      (SystemState.getVSpaceRoot?_eq_some_iff st x r0).mp hR
    refine ⟨hI', ?_⟩
    unfold Architecture.vspaceInvariantBundle Architecture.vspaceAsidRootsUnique
      Architecture.vspaceRootNonOverlap Architecture.asidBindingsConsistent
      Architecture.wxExclusiveInvariant Architecture.boundedAddressTranslation
      Architecture.vspaceCrossAsidIsolation Architecture.canonicalAddressInvariant at hB ⊢
    obtain ⟨-, c2, ⟨c3a, -, c3d⟩, c4, c5, -, c7⟩ := hB
    refine ⟨Architecture.vspaceAsidRootsUnique_holds _,
      fun o r h => c2 o r (hBack _ _ h), ⟨fun a o hT => ?_, SystemState.asidLookup_invalid _,
        fun o r h hv => c3d o r (hBack _ _ h) hv⟩,
      fun o r v p q h => c4 o r v p q (hBack _ _ h),
      fun o r v p q h => c5 o r v p q (hBack _ _ h),
      Architecture.vspaceCrossAsidIsolation_holds _,
      fun o r v p q h => c7 o r v p q (hBack _ _ h)⟩
    -- a binding after the retire was one before it, and not of the retired
    -- root: the retire clears the entry of the ASID that binds it
    have hT0 := hLk a o hT
    have hNeA : a ≠ releasedAsid st x r0 := by
      intro e
      rw [hLkE, e] at hT
      have hV : releasedAsid st x r0 ≠ SeLe4n.ASID.invalid := by
        intro hI0; rw [e, hI0, SystemState.asidLookup_invalid] at hT0; cases hT0
      rw [SystemState.withAsidEntry_asidLookup_self 0 hV
        (SystemState.asidPoolView_of_lookup (asidLookup_of_releasedAsid hV)).1] at hT
      cases hT
    obtain ⟨r, hr, hra⟩ := c3a a o hT0
    have hox : o ≠ x := by
      intro e; subst e; rw [hX] at hr; cases hr
      exact hNeA (by rw [releasedAsid_of_lookup (hra ▸ hT0)]; exact hra.symm)
    exact ⟨r, (hNeR o hox r).2 hr, hra⟩

/-- WS-SX SX53.4: **a pool's delete keeps the teardown's state well formed and
only shrinks roots**: it erases a pool, which is no root, and binds no ASID
anew (`deleteAsidPoolAt_asidLookup_sub`). -/
theorem deleteAsidPoolAt_preserves_teardownWellFormed (ec : Concurrency.CoreId)
    (x : SeLe4n.ObjId) {st : SystemState} {p : AsidPool} (hP : st.asidPoolAt? x = some p)
    (hW : teardownWellFormed st) :
    teardownWellFormed (deleteAsidPoolAt ec x p.slot st) ∧
      vspaceRootsShrink st (deleteAsidPoolAt ec x p.slot st) := by
  have hBack : ∀ (k : SeLe4n.ObjId) (o : KernelObject),
      (deleteAsidPoolAt ec x p.slot st).objects[k]? = some o → st.objects[k]? = some o := by
    intro k o h
    rw [deleteAsidPoolAt_objects] at h
    by_cases hk : x = k
    · subst hk; rw [ObjectStore.getElem?_erase_self _ _ hW.1] at h; cases h
    · rwa [ObjectStore.getElem?_erase_ne _ _ _ (fun hb => hk (eq_of_beq hb)) hW.1] at h
  have hR : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot),
      (deleteAsidPoolAt ec x p.slot st).objects[oid]? = some (KernelObject.vspaceRoot r) ↔
        st.objects[oid]? = some (KernelObject.vspaceRoot r) := by
    intro oid r
    refine ⟨hBack _ _, fun h => ?_⟩
    rw [deleteAsidPoolAt_objects]
    have hk : x ≠ oid := by
      rintro rfl
      unfold SystemState.asidPoolAt? at hP; rw [h] at hP; cases hP
    rwa [ObjectStore.getElem?_erase_ne _ _ _ (fun hb => hk (eq_of_beq hb)) hW.1]
  have hL := deleteAsidPoolAt_asidLookup_sub (ec := ec) hP hW.1
  refine ⟨teardownWellFormed_of_roots_sub
    (by rw [deleteAsidPoolAt_objects]; exact ObjectStore.invExt_erase _ _ hW.1) hL hR hW, ?_⟩
  have hF := Architecture.leafWordsFall_of_objectsFall (Architecture.objectsFall_of_objects hBack)
  intro oid r' h
  exact ⟨r', hBack _ _ h, rfl, fun _ _ hm => hm, hF oid, Architecture.entriesFall.refl _,
    hL _ _⟩

/-- **The recorded retire keeps the teardown's state well formed and only
shrinks roots**: the
retire takes one carved object out
(`retireCarvedObject_preserves_teardownWellFormed`), and the ASID round writes
neither the objects nor the ASID table. -/
theorem retireMemoryObject_preserves_teardownWellFormed (ec : Concurrency.CoreId)
    (x : SeLe4n.ObjId) (st : SystemState) (hW : teardownWellFormed st) :
    teardownWellFormed (retireMemoryObject ec x st) ∧
      vspaceRootsShrink st (retireMemoryObject ec x st) := by
  unfold retireMemoryObject
  obtain ⟨hW2, hS2⟩ := retireCarvedObject_preserves_teardownWellFormed st x hW
  split
  · refine ⟨teardownWellFormed_of_tables_eq
      ((asidReleaseRound_objects _ _ _))
      ((asidReleaseRound_asidPools _ _ _)) hW2, ?_⟩
    refine hS2.trans ?_
    exact vspaceRootsShrink_of_pools_eq (asidReleaseRound_objects _ _ _)
      (asidReleaseRound_asidPools _ _ _)
  · split
    · next p hPx => exact deleteAsidPoolAt_preserves_teardownWellFormed ec x hPx hW
    · exact ⟨teardownWellFormed_of_tables_eq rfl rfl hW2,
        hS2.trans (vspaceRootsShrink.refl _)⟩

/-- **The passive erase keeps the teardown's state well formed and keeps every
root**: a passive object is no root, and the ASID table is not written. -/
theorem eraseRetiredObject_preserves_teardownWellFormed (st : SystemState) (x : SeLe4n.ObjId)
    (hW : teardownWellFormed st) :
    teardownWellFormed (eraseRetiredObject st x) ∧ vspaceRootsShrink st (eraseRetiredObject st x) := by
  obtain ⟨hI, -, -, -, hA, -, -⟩ := eraseRetiredObject_frame st x hW.1
  have hR : ∀ (oid : SeLe4n.ObjId) (r : VSpaceRoot),
      (eraseRetiredObject st x).objects[oid]? = some (KernelObject.vspaceRoot r) ↔
        st.objects[oid]? = some (KernelObject.vspaceRoot r) := by
    intro oid r
    rcases eraseRetiredObject_write st x hW.1 oid with e | ⟨-, hp, hn⟩
    · rw [e]
    · rw [hn]
      constructor
      · intro h; cases h
      · intro h; rw [h] at hp; exact hp.elim
  have hL := eraseRetiredObject_asidLookup st x hW.1
  have hF := Architecture.leafWordsFall_of_objectsFall (Architecture.objectsFall_of_each fun o => by
    rcases eraseRetiredObject_write st x hW.1 o with e | ⟨-, -, hn⟩
    · exact .inl e
    · exact .inr ⟨fun _ h => (by rw [hn] at h; cases h), fun _ h => (by rw [hn] at h; cases h)⟩)
  exact ⟨teardownWellFormed_of_roots_eq hI hL hR hW,
    fun oid r' h' => ⟨r', (hR oid r').1 h', rfl, fun _ _ hm => hm, hF oid,
      Architecture.entriesFall.refl _, fun hb => by rwa [hL] at hb⟩⟩

/-- **The retire keeps the teardown's state well formed and only shrinks
roots**: the passive erase keeps every root
(`eraseRetiredObject_preserves_teardownWellFormed`), and the recorded retire
takes one carved object out (`retireMemoryObject_preserves_teardownWellFormed`). -/
theorem retireFinalObject_preserves_teardownWellFormed (ec : Concurrency.CoreId)
    (target named : UInt32) (st : SystemState) (hW : teardownWellFormed st) :
    teardownWellFormed (retireFinalObject ec target named st) ∧
      vspaceRootsShrink st (retireFinalObject ec target named st) := by
  rcases retireFinalObject_cases ec target named st with ⟨-, e⟩ | ⟨-, -, -, e⟩
  · rw [e]
    exact ⟨teardownWellFormed_of_tables_eq rfl rfl hW, vspaceRootsShrink_of_pools_eq rfl rfl⟩
  · rw [e]
    have hW' : teardownWellFormed (st.retireCarve ⟨target⟩) :=
      teardownWellFormed_of_tables_eq rfl rfl hW
    obtain ⟨hW0, hS0⟩ := eraseRetiredObject_preserves_teardownWellFormed
      (st.retireCarve ⟨target⟩) (⟨target⟩ : SeLe4n.ObjId) hW'
    obtain ⟨-, -⟩ :=
      eraseRetiredObject_frame (st.retireCarve ⟨target⟩) (⟨target⟩ : SeLe4n.ObjId) hW.1
    obtain ⟨hW1, hS1⟩ := retireMemoryObject_preserves_teardownWellFormed ec _ _ hW0
    exact ⟨hW1, (vspaceRootsShrink_of_pools_eq (st' := st.retireCarve ⟨target⟩) rfl rfl).trans
      (hS0.trans hS1)⟩

/-- **Deleting a capability that is not the last to its object retires
nothing.** -/
theorem retireFinalObject_zero (ec : Concurrency.CoreId) (st : SystemState) :
    retireFinalObject ec 0 0 st = st := strandFinalObject_zero st

/-- A retire with no target writes no object. -/
theorem retireFinalObject_zero_objects (ec : Concurrency.CoreId) (named : UInt32)
    (st : SystemState) : (retireFinalObject ec 0 named st).objects = st.objects := rfl

theorem eraseRetiredObject_fields (st : SystemState) (x : SeLe4n.ObjId) :
    (eraseRetiredObject st x).cdt = st.cdt ∧
    (eraseRetiredObject st x).scheduler = st.scheduler ∧
    (eraseRetiredObject st x).machine = st.machine := by
  rw [eraseRetiredObject_eq]; split <;> exact ⟨rfl, rfl, rfl⟩

theorem retireMemoryObject_fields (ec : Concurrency.CoreId) (x : SeLe4n.ObjId)
    (st : SystemState) :
    (retireMemoryObject ec x st).cdt = st.cdt ∧
    (retireMemoryObject ec x st).scheduler = st.scheduler ∧
    (retireMemoryObject ec x st).machine = st.machine := by
  unfold retireMemoryObject
  obtain ⟨s2, m2, c2⟩ := retireCarvedObject_scheduler_machine_cdt st x
  split
  · rw [asidReleaseRound_cdt, asidReleaseRound_scheduler, asidReleaseRound_machine,
      c2, s2, m2]
    exact ⟨rfl, rfl, rfl⟩
  · split
    · exact ⟨deleteAsidPoolAt_cdt .., deleteAsidPoolAt_scheduler .., deleteAsidPoolAt_machine ..⟩
    · rw [c2, s2, m2]
      exact ⟨rfl, rfl, rfl⟩

/-- **The retire writes neither the declassification trail nor the refusal
ledger.** -/
theorem retireFinalObject_auditRecords (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) :
    (retireFinalObject ec target named st).declassificationAudit = st.declassificationAudit ∧
    (retireFinalObject ec target named st).declassificationRefusals =
      st.declassificationRefusals := by
  have hCarved : ∀ (s : SystemState) (x : SeLe4n.ObjId),
      (retireCarvedObject s x).declassificationAudit = s.declassificationAudit ∧
      (retireCarvedObject s x).declassificationRefusals = s.declassificationRefusals := by
    intro s x; unfold retireCarvedObject; repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have hErased : ∀ (s : SystemState) (x : SeLe4n.ObjId),
      (eraseRetiredObject s x).declassificationAudit = s.declassificationAudit ∧
      (eraseRetiredObject s x).declassificationRefusals = s.declassificationRefusals := by
    intro s x; rw [eraseRetiredObject_eq]; split <;> exact ⟨rfl, rfl⟩
  rcases retireFinalObject_cases ec target named st with ⟨-, e⟩ | ⟨-, -, -, e⟩
  · rw [e]; exact ⟨rfl, rfl⟩
  · rw [e]
    have hE := hErased (st.retireCarve ⟨target⟩) ⟨target⟩
    generalize eraseRetiredObject (st.retireCarve ⟨target⟩) ⟨target⟩ = s at hE
    unfold retireMemoryObject
    split
    · obtain ⟨_, _, _, h⟩ := asidReleaseRound_eq_with ec (releasedAsid s ⟨target⟩ _)
        (retireCarvedObject s ⟨target⟩)
      rw [h]; exact ⟨(hCarved _ _).1.trans hE.1, (hCarved _ _).2.trans hE.2⟩
    · split
      · obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec ⟨target⟩ _ s
        rw [h]; exact hE
      · exact ⟨(hCarved _ _).1.trans hE.1, (hCarved _ _).2.trans hE.2⟩

/-- **The retire writes no derivation edge, no scheduler and no machine
state**: of the tree, its carve records alone. -/
theorem retireFinalObject_fields (ec : Concurrency.CoreId) (target named : UInt32) (st : SystemState) :
    (retireFinalObject ec target named st).cdt =
      st.cdt.withCarves (finalRetireCarves st target) ∧
    (retireFinalObject ec target named st).scheduler = st.scheduler ∧
    (retireFinalObject ec target named st).machine = st.machine := by
  rcases retireFinalObject_cases ec target named st with ⟨hT, e⟩ | ⟨-, -, hT, e⟩
  · rw [e, finalRetireCarves, hT]
    simp only [Bool.false_eq_true, ↓reduceIte, CapDerivationTree.withCarves_id]
    exact ⟨rfl, rfl, rfl⟩
  · rw [e, finalRetireCarves, hT, ite_eq_left rfl]
    obtain ⟨c0, s0, m0⟩ := eraseRetiredObject_fields (st.retireCarve ⟨target⟩) ⟨target⟩
    obtain ⟨c1, s1, m1⟩ := retireMemoryObject_fields ec ⟨target⟩
      (eraseRetiredObject (st.retireCarve ⟨target⟩) ⟨target⟩)
    exact ⟨c1.trans c0, s1.trans s0, m1.trans m0⟩

/-- **An admitted retire leaves no thread or notification at its target**: one
there is an erasable kind (`erasableKindAt` reads the store), so the passive
erase takes it out, and nothing after writes a thread or a notification. -/
theorem retireFinalObject_target_taint_empty (ec : Concurrency.CoreId)
    (x : SeLe4n.ObjId) (st : SystemState) (hInv : st.objects.invExt) :
    objTaint (retireMemoryObject ec x (eraseRetiredObject st x)).objects[x]? =
      DeclassificationTaint.empty := by
  obtain ⟨i0, -⟩ := eraseRetiredObject_frame st x hInv
  have hW := (retireMemoryObject_frame ec x _ i0).2.2.2.2 x
  have h0 : objTaint (eraseRetiredObject st x).objects[x]? = DeclassificationTaint.empty := by
    rw [eraseRetiredObject_eq]
    split
    · next hK =>
      have : (st.objects.erase x)[x]? = none := by
        exact ObjectStore.getElem?_erase_self st.objects x hInv
      simp only [this]; rfl
    · next hK =>
      have hNot : ¬ erasableKernelObject st.objects[x]? :=
        fun h => hK ((erasableKindAt_iff st x).mpr h)
      revert hNot
      cases st.objects[x]? with
      | none => intro _; rfl
      | some o => cases o <;> intro hNot <;> first | rfl | exact absurd trivial hNot
  rcases hW with e | ⟨-, -, hn⟩ | ⟨_, _, _, h1, -, -, h4, -, -⟩
  · rw [e]; exact h0
  · rw [hn]; rfl
  · rw [h1] at h4; cases h4

/-- **The retire forgets its target's declassification provenance and keeps
every other object's**, or writes no object: a thread or a notification at the
target is an erasable kind, so the passive erase takes its taint words out
(`retireFinalObject_target_taint_empty`), and the retire rewrites no other
thread's or notification's words.  So the id it frees carries no taint, and an
object a later carve puts there inherits none. -/
theorem retireFinalObject_taint_cleared (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) :
    (retireFinalObject ec target named st).objects = st.objects ∨
      (retireFinalObject ec target named st).declassificationTaint =
        st.declassificationTaint.clearAt (⟨target⟩ : SeLe4n.ObjId) := by
  rcases retireFinalObject_cases ec target named st with ⟨-, hEq⟩ | ⟨-, -, -, hSt⟩
  · exact .inl (by rw [hEq]; rfl)
  refine .inr (funext fun k => ?_)
  by_cases hk : k = (⟨target⟩ : SeLe4n.ObjId)
  · subst hk
    rw [TaintMap.clearAt_self, SystemState.taintStored, hSt,
      retireFinalObject_target_taint_empty ec _ (st.retireCarve ⟨target⟩) hInv]
  · rw [TaintMap.clearAt_ne _ hk, SystemState.taintStored, SystemState.taintStored]
    rcases (retireFinalObject_frame ec target named st hInv).2.2.2.2 k with
      e | ⟨hxo, -, -⟩ | ⟨_, _, _, -, -, -, h4, h5, -⟩
    · rw [e]
    · exact absurd hxo hk
    · rw [h4, h5]; rfl

/-- **The retire writes no derivation edge**: of the tree, its carve records
alone. -/
theorem retireFinalObject_cdt (ec : Concurrency.CoreId) (target named : UInt32) (st : SystemState) :
    (retireFinalObject ec target named st).cdt =
      st.cdt.withCarves (finalRetireCarves st target) :=
  (retireFinalObject_fields ec target named st).1

-- ============================================================================
-- §9  What the retire leaves of the keys a predicate admits
-- ============================================================================

/-- **The retire keeps every key a predicate admits**, when the predicate admits
neither the target nor (WS-SX SX53.2 part 8) the pool the table names for the ASID of a root at
the target that the ASID binds. -/
theorem retireFinalObject_objects_of_excluded (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) (p : SeLe4n.ObjId → Bool)
    (hx : target ≠ 0 → p (⟨target⟩ : SeLe4n.ObjId) = false)
    (hP : target ≠ 0 → ∀ (root : VSpaceRoot) (k : SeLe4n.ObjId),
      st.objects[(⟨target⟩ : SeLe4n.ObjId)]? = some (KernelObject.vspaceRoot root) →
      st.asidLookup root.asid = some (⟨target⟩ : SeLe4n.ObjId) →
      st.asidPools.poolAt? root.asid.poolSlot = some k → p k = false)
    (o : SeLe4n.ObjId) (ho : p o = true) :
    (retireFinalObject ec target named st).objects[o]? = st.objects[o]? := by
  by_cases h0 : target = 0
  · rw [h0, retireFinalObject_zero_objects]
  exact ((retireFinalObject_frame ec target named st hInv).2.2.2.2).objects_of_excluded p
    (hx h0) (fun k ⟨root, _, _, h1, h2, h3, _⟩ => hP h0 root k h1 h2 h3) o ho

theorem filter_bne_filter {l : List SeLe4n.ObjId} {x : SeLe4n.ObjId} {p : SeLe4n.ObjId → Bool}
    (hx : p x = false) : (l.filter (· != x)).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases h : a = x
    · subst h; simp [hx, ih]
    · simp [List.filter_cons, h, ih]

/-- **The retire keeps the interrupt table, and the object index
on the keys a predicate admits**, when the predicate does not admit the
target. -/
theorem retireFinalObject_tables (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (p : SeLe4n.ObjId → Bool)
    (hx : target ≠ 0 → p (⟨target⟩ : SeLe4n.ObjId) = false) :
    (retireFinalObject ec target named st).irqSignalLines = st.irqSignalLines ∧
    (retireFinalObject ec target named st).objectIndex.filter p = st.objectIndex.filter p := by
  rcases retireFinalObject_cases ec target named st with ⟨-, e⟩ | ⟨h0, -, -, e⟩
  · rw [e]; exact ⟨rfl, rfl⟩
  rw [e]
  have h1 : (eraseRetiredObject (st.retireCarve ⟨target⟩) ⟨target⟩).irqSignalLines =
        st.irqSignalLines ∧
      (eraseRetiredObject (st.retireCarve ⟨target⟩) ⟨target⟩).objectIndex.filter p =
        st.objectIndex.filter p := by
    rw [eraseRetiredObject_eq]
    split
    · refine ⟨rfl, ?_⟩
      simp only [SystemState.objectIndex, SeLe4n.Erased.out_map]
      exact filter_bne_filter (hx h0)
    · exact ⟨rfl, rfl⟩
  generalize eraseRetiredObject (st.retireCarve ⟨target⟩) ⟨target⟩ = s1 at h1 ⊢
  unfold retireMemoryObject
  have h3 : (retireCarvedObject s1 (⟨target⟩ : SeLe4n.ObjId)).irqSignalLines = st.irqSignalLines ∧
      (retireCarvedObject s1 (⟨target⟩ : SeLe4n.ObjId)).objectIndex.filter p =
        st.objectIndex.filter p := by
    unfold retireCarvedObject
    split
    · refine ⟨h1.1, ?_⟩
      simp only [SystemState.objectIndex, SeLe4n.Erased.out_map]
      exact (filter_bne_filter (hx h0)).trans h1.2
    · exact h1
  split
  · obtain ⟨_, _, _, hR⟩ := asidReleaseRound_eq_with ec _
      (retireCarvedObject s1 (⟨target⟩ : SeLe4n.ObjId))
    rw [hR]; exact h3
  · split
    · obtain ⟨_, _, _, _, _, hD⟩ := deleteAsidPoolAt_eq_with ec (⟨target⟩ : SeLe4n.ObjId) _ s1
      rw [hD]
      refine ⟨h1.1, ?_⟩
      simp only [withObjectErased, SystemState.objectIndex, SeLe4n.Erased.out_map]
      exact (filter_bne_filter (hx h0)).trans h1.2
    · exact h3

-- ============================================================================
-- §10  What the retire keeps of the objects other objects name
-- ============================================================================

/-- **The retire keeps a busy passive object**: one whose own links are not
quiescent is not admitted. -/
theorem retireFinalObject_passive_kept (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {o : SeLe4n.ObjId}
    (hP : passiveKernelObject st.objects[o]?) (hKeep : passiveObjectQuiescent st o = false) :
    (retireFinalObject ec target named st).objects[o]? = st.objects[o]? := by
  rcases retireFinalObject_admitted ec target named st with hE | hAdm
  · rw [hE]
  rcases (retireFinalObject_frame ec target named st hInv).2.2.2.2 o with
    e | ⟨hxo, -, -⟩ | ⟨_, _, _, -, -, -, h4, -, -⟩
  · exact e
  · subst hxo
    have hR := (finalRetireAdmitted.retirable hAdm hP)
    rw [hR] at hKeep; cases hKeep
  · rw [h4] at hP; simp only [passiveKernelObject] at hP

/-- **The retire keeps every key holding no carved, passive or pool
object** — a thread or a scheduling context. -/
theorem retireFinalObject_kept_of_unretirable (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {o : SeLe4n.ObjId}
    (hC : ¬ carvedAt st o) (hP : ¬ erasableKernelObject st.objects[o]?)
    (hA : ∀ p, st.objects[o]? ≠ some (.asidPool p)) :
    (retireFinalObject ec target named st).objects[o]? = st.objects[o]? := by
  rcases (retireFinalObject_frame ec target named st hInv).2.2.2.2 o with
    e | ⟨-, hcp, -⟩ | ⟨_, p, _, -, -, -, h4, -, -⟩
  · exact e
  · rcases hcp with h | h | ⟨q, hq⟩
    · exact absurd h hC
    · exact absurd h hP
    · exact absurd hq (hA q)
  · exact absurd h4 (hA p)

/-- **The retire keeps every scheduling context but one it admits as
detached**: a context stays, or the retire guard admitted it
(`schedContextRetirable`) and it is gone. -/
theorem retireFinalObject_schedContext_cases (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {o : SeLe4n.ObjId} {sc : SchedContext}
    (h : st.objects[o]? = some (.schedContext sc)) :
    (retireFinalObject ec target named st).objects[o]? = some (.schedContext sc) ∨
      ((retireFinalObject ec target named st).objects[o]? = none ∧
        schedContextRetirable st o = true) := by
  rcases retireFinalObject_touched ec target named st hInv o with e | ⟨hT, -⟩ | ⟨hn, -, hR⟩
  · rw [e]; exact .inl h
  · rw [h] at hT; exact hT.elim
  · exact .inr ⟨hn, schedulingObjectRetirable_schedContext hR h⟩

/-- **The retire keeps every scheduling context the retire guard refuses.** -/
theorem retireFinalObject_schedContext (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {o : SeLe4n.ObjId} {sc : SchedContext}
    (h : st.objects[o]? = some (.schedContext sc)) (hR : schedContextRetirable st o = false) :
    (retireFinalObject ec target named st).objects[o]? = some (.schedContext sc) := by
  rcases retireFinalObject_schedContext_cases ec target named st hInv h with e | ⟨-, h'⟩
  · exact e
  · rw [hR] at h'; cases h'

/-- **What the retire leaves at a key that is not an ASID pool (WS-SX SX53.2
part 8) was there before.** -/
theorem retireFinalObject_back (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {o : SeLe4n.ObjId} {obj : KernelObject}
    (h : (retireFinalObject ec target named st).objects[o]? = some obj)
    (hNP : ∀ p, obj ≠ .asidPool p := by intro _ e; cases e) :
    st.objects[o]? = some obj := by
  rcases retireFinalObject_key ec target named st hInv o with e | ⟨-, -, hn | ⟨p, hp⟩⟩
  · rw [← e]; exact h
  · rw [hn] at h; cases h
  · rw [hp] at h; cases h; exact absurd rfl (hNP p)

/-- WS-ZA ZA6.3: **the retire holds every release queue.**  It writes no
scheduler field, keeps every context the guard refuses, and erases only one the
guard admits — linked into no core's release queue (`schedContextRetirable`) —
so every key reads the same release link on every core. -/
theorem retireFinalObject_releaseStateAgree (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) :
    SystemState.releaseStateAgree (retireFinalObject ec target named st) st := by
  refine ⟨.of_objReleaseLinkOn fun k c => ?_,
    by rw [(retireFinalObject_fields ec target named st).2.1]⟩
  have hNoSc : (∀ sc, st.objects[k]? ≠ some (.schedContext sc)) →
      SystemState.objReleaseLinkOn (retireFinalObject ec target named st).objects[k]? c =
        SystemState.objReleaseLinkOn st.objects[k]? c := by
    intro hN
    have hPre : SystemState.objReleaseLinkOn st.objects[k]? c = none := by
      cases hP : st.objects[k]? with
      | none => rfl
      | some o => cases o <;> first | rfl | exact absurd hP (hN _)
    rw [hPre]
    cases hQ : (retireFinalObject ec target named st).objects[k]? with
    | none => rfl
    | some o =>
      cases o <;> first | rfl | skip
      rename_i sc
      exact absurd (retireFinalObject_back ec target named st hInv hQ) (hN sc)
  cases hP : st.objects[k]? with
  | none => rw [← hP]; exact hNoSc (fun _ h => by rw [hP] at h; cases h)
  | some o =>
    cases o with
    | schedContext sc =>
      rcases retireFinalObject_schedContext_cases ec target named st hInv hP with e | ⟨e, hR⟩
      · rw [e]
      · obtain ⟨sc', hS', -, -, h0, -⟩ := schedContextRetirable_parts hR
        rw [hP] at hS'; cases hS'
        rw [e]
        simp [SystemState.objReleaseLinkOn, SchedContext.releaseLinkOn, h0]
    | _ => rw [← hP]; exact hNoSc (fun _ h => by rw [hP] at h; cases h)

/-- An object a retire may touch holds no yield link end. -/
theorem objYieldCodes_of_retireTouched {o : Option KernelObject} (h : retireTouched o) :
    objYieldCodes o = (0, 0) := by
  cases o with
  | none => rfl
  | some obj => cases obj <;> first | rfl | exact h.elim

/-- WS-ZA ZA6.6: **the retire keeps every yield code.**  It erases a thread or
a context only when the guard admits it, and the guard admits neither with a
yield link end (`threadLinksQuiescent`, `schedContextRetirable`), so every key
reads the codes it read. -/
theorem retireFinalObject_yieldLinksKept (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) :
    YieldLinksKept (retireFinalObject ec target named st) st := fun k => by
  rcases retireFinalObject_touched ec target named st hInv k with e | ⟨t1, t2⟩ | ⟨hn, -, hR⟩
  · rw [e]
  · rw [objYieldCodes_of_retireTouched t1, objYieldCodes_of_retireTouched t2]
  · rw [hn]
    cases hP : st.objects[k]? with
    | none => rfl
    | some o =>
      cases o with
      | tcb t =>
        obtain ⟨t', hT', -, -, hQ, -⟩ :=
          threadRetirable_parts (schedulingObjectRetirable_tcb hR hP)
        rw [hP] at hT'; cases hT'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h0, -⟩ :=
          threadQuiescent_codes hQ
        simp [objYieldCodes, h0]
      | schedContext sc =>
        obtain ⟨sc', hS', -, -, -, h0⟩ :=
          schedContextRetirable_parts (schedulingObjectRetirable_schedContext hR hP)
        rw [hP] at hS'; cases hS'
        simp [objYieldCodes, h0]
      | _ => rfl

/-- WS-SX SX8.3: **the retire keeps every notification-link code.**  It erases
a notification only when it is quiescent (`passiveObjectQuiescent`: bound to no
context) and a context only when the guard admits it (`schedContextRetirable`:
bound to no notification), so every key reads the codes it read. -/
theorem retireFinalObject_notificationLinksKept (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) :
    NotificationLinksKept (retireFinalObject ec target named st) st := fun k => by
  rcases retireFinalObject_key ec target named st hInv k with e | ⟨-, -, hpost⟩
  · rw [e]
  · have hPost : objNotificationLinkCodes (retireFinalObject ec target named st).objects[k]? =
        (0, 0) := by
      rcases hpost with hn | ⟨q, hq⟩
      · rw [hn]; rfl
      · rw [hq]; rfl
    rw [hPost]
    cases hP : st.objects[k]? with
    | none => rfl
    | some o =>
      cases o with
      | notification n =>
        by_cases h0 : n.schedContextCode = 0
        · simp [objNotificationLinkCodes, h0, SeLe4n.SchedContextId.optCode]
        · have hq : passiveObjectQuiescent st k = false := by
            simp [passiveObjectQuiescent, SystemState.getObject?, hP, h0]
          have hK := retireFinalObject_passive_kept ec target named st hInv
            (by rw [hP]; trivial) hq
          rw [hK, hP] at hpost
          rcases hpost with hn | ⟨q, hq⟩ <;> first | cases hn | cases hq
      | schedContext sc =>
        rcases retireFinalObject_schedContext_cases ec target named st hInv hP with e | ⟨-, hR⟩
        · rw [e] at hpost
          rcases hpost with hn | ⟨q, hq⟩ <;> first | cases hn | cases hq
        · obtain ⟨sc', hS', -, -, -, -, h0⟩ := schedContextRetirable_parts hR
          rw [hP] at hS'; cases hS'
          simp [objNotificationLinkCodes, h0]
      | _ => rfl

/-- A reply linked upward is not quiescent. -/
theorem passiveObjectQuiescent_of_next {st : SystemState} {o : SeLe4n.ObjId} {r : Reply}
    (hR : st.objects[o]? = some (.reply r)) (hN : r.next.isSome = true) :
    passiveObjectQuiescent st o = false := by
  cases hn : r.next with
  | none => rw [hn] at hN; cases hN
  | some _ => simp [passiveObjectQuiescent, SystemState.getObject?, hR, hn]

/-- A reply linked downward is not quiescent. -/
theorem passiveObjectQuiescent_of_prev {st : SystemState} {o : SeLe4n.ObjId} {r : Reply}
    (hR : st.objects[o]? = some (.reply r)) (hP : r.prev.isSome = true) :
    passiveObjectQuiescent st o = false := by
  cases hp : r.prev with
  | none => rw [hp] at hP; cases hP
  | some _ => simp [passiveObjectQuiescent, SystemState.getObject?, hR, hp]

/-- A quiescent object is a passive one. -/
theorem passiveObjectQuiescent.passive {st : SystemState} {x : SeLe4n.ObjId}
    (h : passiveObjectQuiescent st x = true) : passiveKernelObject st.objects[x]? := by
  unfold passiveObjectQuiescent at h
  rw [SystemState.getObject?_eq_getElem] at h
  cases hO : st.objects[x]? with
  | none => rw [hO] at h; cases h
  | some o => rw [hO] at h; cases o <;> first | trivial | cases h

/-- A scheduling context heading a reply stack is not retired. -/
theorem schedContextRetirable_false_of_scReply {st : SystemState} {x : SeLe4n.ObjId}
    {sc : SchedContext} (hS : st.objects[x]? = some (.schedContext sc)) {r : SeLe4n.ReplyId}
    (hR : sc.scReply = some r) : schedContextRetirable st x = false := by
  simp [schedContextRetirable, SystemState.getObject?, hS, hR]

-- ============================================================================
-- §  What the retire of a thread or a scheduling context leaves
-- ============================================================================

/-- **A thread after the retire is the thread before it**, at its key. -/
theorem retireFinalObject_tcb_post (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {oid : SeLe4n.ObjId} {t : TCB}
    (h : (retireFinalObject ec target named st).objects[oid]? = some (.tcb t)) :
    (retireFinalObject ec target named st).objects[oid]? = st.objects[oid]? := by
  rw [h, retireFinalObject_tcb_back ec target named st hInv h]

/-- **The retire keeps every thread but a quiescent one it erases**: a thread
stays, or it is gone and it was stored under its own id, quiescent, held by no
core and no idle thread. -/
theorem retireFinalObject_tcb_kept_or_quiescent (ec : Concurrency.CoreId) (target named : UInt32)
    (st : SystemState) (hInv : st.objects.invExt) {oid : SeLe4n.ObjId} {t : TCB}
    (h : st.objects[oid]? = some (.tcb t)) :
    (retireFinalObject ec target named st).objects[oid]? = st.objects[oid]? ∨
      ((retireFinalObject ec target named st).objects[oid]? = none ∧
        t.tid.val = oid.val ∧ isIdleThreadId t.tid = false ∧ threadQuiescent t = true ∧
        threadHeldOnSomeCore st t.tid = false) := by
  rcases retireFinalObject_tcb_cases ec target named st hInv h with e | ⟨hn, hR⟩
  · rw [e, h]; exact .inl rfl
  · obtain ⟨t', hT', hId, hIdle, hQ, hH⟩ := threadRetirable_parts hR
    rw [h] at hT'; cases hT'
    exact .inr ⟨hn, hId, hIdle, hQ, hH⟩

/-- A quiescent thread links into no core's run queue. -/
theorem threadQuiescent_runLinkOn {t : TCB} (h : threadQuiescent t = true) (c : Concurrency.CoreId) :
    t.runCoreCode ≠ c.val := by
  obtain ⟨-, -, -, -, -, h0, -⟩ := threadQuiescent_codes h
  omega

/-- **The retire keeps every run-queue link**: a thread it keeps keeps its
links, and the thread it erases was on no core's queue. -/
theorem retireFinalObject_runLinkOn (ec : Concurrency.CoreId) (target named : UInt32)
    {st : SystemState} (hObjInv : st.objects.invExt) (c : Concurrency.CoreId)
    (t : SeLe4n.ThreadId) :
    (retireFinalObject ec target named st).runLinkOn c t = st.runLinkOn c t := by
  unfold SystemState.runLinkOn SystemState.getTcb?
  cases hk : st.objects[t.toObjId]? with
  | none =>
    cases hp : (retireFinalObject ec target named st).objects[t.toObjId]? with
    | none => rfl
    | some o =>
      cases o with
      | tcb x => rw [retireFinalObject_tcb_back ec target named st hObjInv hp] at hk; cases hk
      | _ => rfl
  | some o =>
    cases o with
    | tcb x =>
      rcases retireFinalObject_tcb_kept_or_quiescent ec target named st hObjInv hk with
        e | ⟨hn, -, -, hQ, -⟩
      · rw [e, hk]
      · rw [hn]
        simp only [TCB.runLinkOn, ite_eq_right (threadQuiescent_runLinkOn hQ c)]
    | _ =>
      cases hp : (retireFinalObject ec target named st).objects[t.toObjId]? with
      | none => rfl
      | some o' =>
        cases o' with
        | tcb x => rw [retireFinalObject_tcb_back ec target named st hObjInv hp] at hk; cases hk
        | _ => rfl

/-- **The retire keeps the state fields monotone**: every thread but the one it
erases is kept, and that one was suspended, so it was neither runnable nor
active. -/
theorem retireFinalObject_stateMono (ec : Concurrency.CoreId) (target named : UInt32)
    {st : SystemState} (hObjInv : st.objects.invExt) :
    SystemState.StateMono st (retireFinalObject ec target named st) := by
  refine SystemState.StateMono.of_pointwise_erase (fun t x hx => ?_) (fun t x' hx' hc => ?_)
    (fun t x' hx' hn => ?_)
  · have hk := (SystemState.getTcb?_eq_some_iff st t x).mp hx
    rcases retireFinalObject_tcb_kept_or_quiescent ec target named st hObjInv hk with
      e | ⟨hn, -, -, hQ, -⟩
    · exact .inl ⟨x, (SystemState.getTcb?_eq_some_iff _ t x).mpr (e.trans hk), ⟨id, id, rfl⟩⟩
    · refine .inr ⟨?_, fun hA => hA (threadQuiescent_codes hQ).1⟩
      unfold SystemState.getTcb?; rw [hn]
  · have hp := (SystemState.getTcb?_eq_some_iff _ t x').mp hx'
    exact hc x' ((SystemState.getTcb?_eq_some_iff st t x').mpr
      (retireFinalObject_tcb_back ec target named st hObjInv hp))
  · have hp := (SystemState.getTcb?_eq_some_iff _ t x').mp hx'
    rw [(SystemState.getTcb?_eq_some_iff st t x').mpr
      (retireFinalObject_tcb_back ec target named st hObjInv hp)] at hn
    cases hn
