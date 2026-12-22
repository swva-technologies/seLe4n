-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Machine
import SeLe4n.Model.Fault
import SeLe4n.Kernel.RobinHood
-- Only the SchedContext object type is needed here, not the subsystem hub
-- (`Kernel.SchedContext` also re-exports the budget operations and their
-- invariants, which would sit on the model layer's critical path).
import SeLe4n.Kernel.SchedContext.Types
import SeLe4n.Model.GhostMap
import SeLe4n.Model.Erased
import SeLe4n.Model.Object.SlotOccupancy
import SeLe4n.Model.WordArray
import SeLe4n.Kernel.InformationFlow.Taint

namespace SeLe4n.Model


inductive AccessRight where
  | read
  | write
  | grant
  -- `grantReply` (bit 3), seL4's `seL4_CapRights_t` `GrantReply`: a call (or a
  -- fault sent through a handler capability) is linked to the receiver's reply
  -- object only when the capability carries `grant` or `grantReply`
  -- (`Capability.canLinkReply`, `SendPayload.canLinkReply`, seL4's
  -- `canGrant || canGrantReply` in `sendIPC`/`receiveIPC`).  A call through a
  -- capability with neither still delivers its message, and its caller goes
  -- `Inactive` with no reply (`callRendezvousLinks`).  `grantReply` grants no
  -- capability transfer: that is `grant`'s alone.
  | grantReply
  | retype        -- WS-H15c/A-42: lifecycle retype operations
  deriving Repr, DecidableEq

namespace AccessRight

/-- WS-F5/D2a: Ordinal encoding for bitmask representation. Each right maps to
    a unique bit position. -/
@[inline] def toBit : AccessRight → Nat
  | .read       => 0
  | .write      => 1
  | .grant      => 2
  | .grantReply => 3
  | .retype     => 4

/-- WS-F5/D2a: All access rights in canonical order (bit 0..4). -/
def all : List AccessRight := [.read, .write, .grant, .grantReply, .retype]

/-- The right's bit as a byte, `1 <<< r.toBit`. -/
@[inline] def bitWord : AccessRight → UInt8
  | .read       => 1
  | .write      => 2
  | .grant      => 4
  | .grantReply => 8
  | .retype     => 16

end AccessRight

/-- WS-F5/D2a: Order-independent access right set using bitmask representation.

Matches seL4's rights representation as a word-sized bitmask. Each of the 5
access rights maps to a unique bit position (0..4). Membership is a single
bit test; subset is bitwise AND comparison. Two sets with the same rights in
any order are structurally equal.

A set holds only the five rights bits by construction (`word_mask`): no
constructor can leave a higher bit set, so no operation needs a validity
premise and a set is read back from its byte (`ofByte_word`). -/
structure AccessRightSet where
  private mk ::
  /-- The rights as one byte: bit `r.toBit` is set exactly when right `r` is
  held (`AccessRight.bitWord`). -/
  word : UInt8
  /-- Only the five rights bits are ever set, so a capability's rights are
  exactly the byte a slot's head word holds. -/
  word_mask : word &&& 31 = word
deriving DecidableEq

namespace AccessRightSet

instance : Repr AccessRightSet where
  reprPrec s _ := "{ word := " ++ repr s.word ++ " }"

/-- The empty rights set (no permissions). -/
@[inline] def empty : AccessRightSet := ⟨0, by decide⟩

-- AJ2-A (M-10): Manual Inhabited instance — `deriving Inhabited` requires public
-- constructor. Uses `empty` (word = 0) as the canonical default.
instance : Inhabited AccessRightSet := ⟨empty⟩

/-- The rights byte read as a number: the view the proofs reason about. -/
@[inline] def bits (s : AccessRightSet) : Nat := s.word.toNat

/-- Two rights sets with the same byte are equal. -/
theorem ext_word {a b : AccessRightSet} (h : a.word = b.word) : a = b := by
  rcases a with ⟨a, _⟩
  rcases b with ⟨b, _⟩
  cases h
  rfl

/-- Two rights sets with the same bits are equal. -/
theorem ext_bits {a b : AccessRightSet} (h : a.bits = b.bits) : a = b :=
  ext_word (UInt8.toNat_inj.mp h)

private theorem mask_toNat (w : UInt8) : (w &&& 31).toNat = w.toNat % 2 ^ 5 := by
  rw [UInt8.toNat_and, show (31 : UInt8).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem mask_of_lt {w : UInt8} (h : w.toNat < 2 ^ 5) : w &&& 31 = w := by
  apply UInt8.toNat_inj.mp
  rw [mask_toNat, Nat.mod_eq_of_lt h]

/-- **Every rights set fits the five rights bits.** -/
theorem bits_lt (s : AccessRightSet) : s.bits < 2 ^ 5 := by
  have := congrArg UInt8.toNat s.word_mask
  rw [mask_toNat] at this
  rw [bits, ← this]
  exact Nat.mod_lt _ (by decide)

/-- The five rights bits of a byte. -/
@[inline] def ofByte (w : UInt8) : AccessRightSet :=
  ⟨w &&& 31, by rw [UInt8.and_assoc]; rfl⟩

@[simp] theorem ofByte_word (s : AccessRightSet) : ofByte s.word = s := ext_word s.word_mask

/-- S1-G: Construct a rights set from a raw `Nat`, keeping its five rights
bits. -/
@[inline] def ofNat (n : Nat) : AccessRightSet := ofByte (UInt8.ofNat n)

theorem bits_ofNat (n : Nat) : (ofNat n).bits = n % 2 ^ 5 := by
  simp only [ofNat, ofByte, bits, mask_toNat, UInt8.toNat_ofNat']
  omega

/-- The five rights bits of a register word: the decode's constructor, which
reads the word itself and builds no number. -/
@[inline] def ofWord (w : UInt64) : AccessRightSet := ofByte w.toUInt8

/-- `ofWord` keeps the same five bits `ofNat` keeps. -/
theorem ofWord_eq (w : UInt64) : ofWord w = ofNat w.toNat := by
  apply ext_bits
  rw [bits_ofNat]
  simp only [ofWord, ofByte, bits, mask_toNat, UInt64.toNat_toUInt8]
  omega

/-- A rights set is read back from its bits. -/
@[simp] theorem ofNat_bits (s : AccessRightSet) : ofNat s.bits = s := by
  apply ext_bits
  rw [bits_ofNat]
  exact Nat.mod_eq_of_lt s.bits_lt

/-- Every right, the five bits: the mask under which a copy keeps every right
its source holds (`maskBy_full`). -/
@[inline] def full : AccessRightSet := ⟨31, by decide⟩

/-- WS-F5/D2a: Intersection of two rights sets (bitwise AND). -/
@[inline] def inter (a b : AccessRightSet) : AccessRightSet :=
  ⟨a.word &&& b.word, by rw [UInt8.and_assoc, b.word_mask]⟩

/-- **`a` masked by `m`**, seL4's `maskCapRights`: each right `a` holds is kept
where `m` holds it too. -/
@[inline] def maskBy (a m : AccessRightSet) : AccessRightSet := inter a m

/-- The mask of every right keeps every right (`full`). -/
theorem maskBy_full (a : AccessRightSet) : a.maskBy full = a := ext_word a.word_mask

/-- Construct a rights set from a single right. -/
@[inline] def singleton (r : AccessRight) : AccessRightSet :=
  ⟨r.bitWord, by cases r <;> decide⟩

/-- WS-F5/D2a: Union of two rights sets (bitwise OR). -/
@[inline] def union (a b : AccessRightSet) : AccessRightSet :=
  ⟨a.word ||| b.word, mask_of_lt (by
    rw [UInt8.toNat_or]; exact Nat.or_lt_two_pow a.bits_lt b.bits_lt)⟩

/-- WS-F5/D2a: Construct a rights set from a list of rights. Order-independent:
    `ofList [.read, .write] = ofList [.write, .read]`. -/
@[inline] def ofList (rs : List AccessRight) : AccessRightSet :=
  rs.foldl (fun acc r => union acc (singleton r)) empty

/-- WS-F5/D2a: Membership test — O(1) bit check. -/
@[inline] def mem (s : AccessRightSet) (r : AccessRight) : Bool :=
  s.word &&& r.bitWord != 0

instance : Membership AccessRight AccessRightSet where
  mem s r := AccessRightSet.mem s r = true

instance (r : AccessRight) (s : AccessRightSet) : Decidable (r ∈ s) :=
  inferInstanceAs (Decidable (AccessRightSet.mem s r = true))

/-- WS-F5/D2a: Subset test — O(1) bitwise check. `a ⊆ b` iff every bit in `a`
    is also set in `b`. -/
@[inline] def subset (a b : AccessRightSet) : Bool :=
  a.word &&& b.word == a.word

/-- AC5-E: `subset` correctly tests bit-level inclusion for the 5 defined
    access rights: `a.subset b = true` implies every right in `a` is also in `b`. -/
theorem subset_sound (a b : AccessRightSet) (r : AccessRight)
    (hSub : a.subset b = true) (hMem : a.mem r = true) :
    b.mem r = true := by
  simp only [subset, mem, bne_iff_ne, ne_eq] at *
  have hEq : a.word &&& b.word = a.word := eq_of_beq hSub
  intro hB
  apply hMem
  rw [← hEq, UInt8.and_assoc, hB, UInt8.and_zero]

/-- AC5-E: Membership checks are bounded by the 5 defined access rights.
    `mem` tests bit `r.toBit` where `r : AccessRight`, and `toBit` returns
    a value in `{0, 1, 2, 3, 4}`. This proves that out-of-range bit positions
    are never tested. -/
theorem mem_bit_bounded (r : AccessRight) : r.toBit < 5 := by
  cases r <;> decide

/-- WS-F5/D2a: Convert rights set to a list (canonical order). -/
def toList (s : AccessRightSet) : List AccessRight :=
  AccessRight.all.filter s.mem

instance : ToString AccessRightSet where
  toString s := toString (s.toList.map reprStr)

/-- WS-F5/D2a: `ofList` is order-independent — permutations produce equal sets. -/
theorem ofList_comm (a b : AccessRight) (rest : List AccessRight) :
    ofList (a :: b :: rest) = ofList (b :: a :: rest) := by
  simp only [ofList, List.foldl_cons]
  congr 1
  apply ext_word
  simp only [union, singleton]
  rw [UInt8.or_assoc, UInt8.or_comm a.bitWord, ← UInt8.or_assoc]

end AccessRightSet

/-- The addressable target of a capability in the abstract object universe.

WS-E4/M-12: Added `replyCap` variant for one-shot reply capabilities.

WS-SM SM6.D (seL4-MCS Reply objects): `replyCap` references a first-class
`Reply` *object* by `ReplyId` (the single-use reply authority), not a raw
sender `ThreadId`.  The reply path resolves the `ReplyId` to its `reply.caller`
linkage and consumes it (`reply.caller := none`) on use.

WS-SM SM9.A.9: added `auditTrail`, the authority to read (and, with `.write`,
to drain) the declassification audit trail.

It is a **target**, not a right, and that is the whole point.
`API.syscallLookupCap` checks `cap.admitsRight gate.requiredRight` and **nothing
about `cap.target`**, so an audit reader gated only on `.read` would be
reachable by any thread holding any readable capability — which in practice is
every thread, since its own TCB suffices.  That is exactly the confused deputy
closed at v0.32.97, where a thread holding only a writable capability to its own
TCB unmapped a page in a different address space; the fix there was
`vspaceCapAuthorizesAsid`, and the fix here is the same shape and cheaper,
because the trail is a singleton with no operand to bind against
(`API.extractAuditAuthority`).

The trail is not an object in the store, so `.object` would be the wrong
carrier: there is no `ObjId` to name.  Rights stay a second gate — `.read` for
the reader, `.write` for the drain — so a monitoring deployment can hand out a
read-only audit capability that cannot drain. -/
inductive CapTarget where
  | object (id : SeLe4n.ObjId)
  | replyCap (replyId : SeLe4n.ReplyId)
  /-- WS-SM SM9.A.9: the declassification audit trail.  It names nothing — the
      trail is a singleton `SystemState` component, not an object in the store —
      so this capability carries authority and nothing else.  WS-ZA ZA6.35: its
      one word is a reserved code (`CapTarget.authorityCode`) and means nothing;
      it is there so every target is a constructor and one word, as a slot
      holds it. -/
  | auditTrail (code : UInt64)
  /-- WS-ZA ZA6.4: core `core`'s scheduling control, seL4-MCS's `SchedControl`
      capability: the one authority to configure a scheduling context's budget
      and period (`seL4_SchedControl_ConfigureFlags`).  One per core, created at
      boot and held by the root task; a scheduling-context capability binds,
      unbinds and names the context to configure, and configures nothing. -/
  | schedControl (core : UInt64)
  /-- WS-ZA ZA6.32: seL4's `IRQControl` capability: the one authority to issue
      an interrupt handler capability (`seL4_IRQControl_Get`).  It names nothing,
      as seL4's does: one is created at boot and held by the root task.  WS-ZA
      ZA6.35: its one word is the reserved code (`CapTarget.authorityCode`), as
      the audit trail's is. -/
  | irqControl (code : UInt64)
  /-- WS-ZA ZA6.32: the handler capability of interrupt line `irq`, seL4's
      `IRQHandler` capability: the authority to acknowledge the line
      (`seL4_IRQHandler_Ack`), which re-enables it at the interrupt controller
      after the kernel masked it to deliver its interrupt, and to set or clear
      the notification it signals (`seL4_IRQHandler_SetNotification` /
      `seL4_IRQHandler_Clear`).  Fieldless beyond the line, as seL4's is: it
      names no object.  The notification the line signals is the capability in
      the line's IRQ node slot (`SystemState.irqNodeAddr`), seL4's `irq_node`. -/
  | irqHandler (irq : UInt64)
  /-- WS-SX SX6.7: the service registry, the target of `serviceRegister`,
      `serviceRevoke` and `serviceQuery`.  The registry has no seL4
      counterpart; giving it a capability type of its own means no message
      label ever selects a registry operation on an endpoint, whose Send and
      Call are IPC in seL4 whatever the label.  It names nothing — the
      registry is a `SystemState` component, and the endpoint an operation
      names is its extra capability 0 — so its one word is the reserved code
      (`CapTarget.authorityCode`), as the audit trail's is.  Rights are the
      second gate: `.write` to register and revoke, `.read` to query. -/
  | serviceRegistry (code : UInt64)
  /-- WS-SX SX53.2 (D84): seL4's `ASIDControl` capability: the one authority to
      make an ASID pool (`seL4_ARM_ASIDControl_MakePool`).  It names nothing, as
      seL4's does: one is created at boot and held by the root task, and its one
      word is the reserved code (`CapTarget.authorityCode`). -/
  | asidControl (code : UInt64)
  /-- WS-SX SX53.2 (D84): seL4's `ASIDPool` capability, naming the ASID pool
      object `pool` (seL4's `capASIDPool`): the authority to bind one of the
      pool's ASIDs to an address space (`seL4_ARM_ASIDPool_Assign`).  WS-SX
      SX53.2 part 9: the capability names the object, as seL4's names the
      pool's frame, so finality, the derivation tree's runs and the projection
      read it as any other object capability (`Capability.namedObject`).  The
      pool's base, seL4's `capASIDBase`, is the table slot the object records
      (`AsidPool.slot`), read from the object: the pool of ASIDs
      `slot * asidPoolSize` to `(slot + 1) * asidPoolSize - 1`. -/
  | asidPool (pool : SeLe4n.ObjId)
  deriving Repr

/-- WS-RC R4.A: `Inhabited CapTarget`, for the `Capability` Inhabited
    derivation. The chosen default is `.object SeLe4n.ObjId.sentinel`, matching
    the H-06/WS-E3 sentinel convention. -/
instance : Inhabited CapTarget := ⟨.object SeLe4n.ObjId.sentinel⟩

/-- WS-UC UC4: **a target's constructor, as a word** (`0` object, `1` reply,
`2` audit trail, `3` scheduling control, `4` IRQ control, `5` IRQ handler, `6`
service registry, `7` ASID control, `8` ASID pool). -/
@[inline] def CapTarget.tagWord : CapTarget → UInt64
  | .object _ => 0
  | .replyCap _ => 1
  | .auditTrail _ => 2
  | .schedControl _ => 3
  | .irqControl _ => 4
  | .irqHandler _ => 5
  | .serviceRegistry _ => 6
  | .asidControl _ => 7
  | .asidPool _ => 8

theorem CapTarget.tagWord_lt (t : CapTarget) : t.tagWord < 9 := by
  unfold tagWord; split <;> decide

/-- WS-UC UC4: **a target's one word**: every constructor carries one machine
word (an object id, a reply id, a code, a core or a line), so every target is
the same cell and compiled this is the cell's one field. -/
@[inline] def CapTarget.word : CapTarget → UInt64
  | .object id => id.word
  | .replyCap rid => rid.word
  | .auditTrail code => code
  | .schedControl core => core
  | .irqControl code => code
  | .irqHandler line => line
  | .serviceRegistry code => code
  | .asidControl code => code
  | .asidPool pool => pool.word

/-- WS-UC UC4: **the target of constructor word `k` carrying word `w`**, the
inverse of `tagWord` and `word`; a `k` past the last constructor names an IRQ
handler. -/
@[inline] def CapTarget.ofTagWords (k w : UInt64) : CapTarget :=
  if k = 0 then .object ⟨w⟩
  else if k = 1 then .replyCap ⟨w⟩
  else if k = 2 then .auditTrail w
  else if k = 3 then .schedControl w
  else if k = 4 then .irqControl w
  else if k = 6 then .serviceRegistry w
  else if k = 7 then .asidControl w
  else if k = 8 then .asidPool ⟨w⟩
  else .irqHandler w

@[simp] theorem CapTarget.ofTagWords_tagWord_word (t : CapTarget) :
    CapTarget.ofTagWords t.tagWord t.word = t := by
  cases t <;> rfl

@[simp] theorem CapTarget.word_ofTagWords (k w : UInt64) :
    (CapTarget.ofTagWords k w).word = w := by
  unfold CapTarget.ofTagWords; repeat' split
  all_goals rfl

/-- A constructor word below nine is read back. -/
theorem CapTarget.tagWord_ofTagWords {k : UInt64} (h : k < 9) (w : UInt64) :
    (CapTarget.ofTagWords k w).tagWord = k := by
  unfold CapTarget.ofTagWords
  split; · next e => exact e.symm
  split; · next e => exact e.symm
  split; · next e => exact e.symm
  split; · next e => exact e.symm
  split; · next e => exact e.symm
  split; · next e => exact e.symm
  split; · next e => exact e.symm
  split; · next e => exact e.symm
  · next h0 h1 h2 h3 h4 h6 h7 h8 =>
    have hk := UInt64.lt_iff_toNat_lt.mp h
    simp only [← UInt64.toNat_inj, UInt64.reduceToNat] at *
    show (5 : UInt64).toNat = _
    simp only [UInt64.reduceToNat]
    omega

/-- WS-SX SX53.2: **two targets are equal exactly when their tag and word
are** (`ofTagWords_tagWord_word`), so equality is decided on the two words.
Written by hand: the derived instance at ten constructors compiles through a
same-constructor matcher that captures each argument in a closure, an
allocation on every comparison the kernel makes. -/
instance : DecidableEq CapTarget := fun a b =>
  if h : a.tagWord = b.tagWord ∧ a.word = b.word then
    isTrue (by rw [← CapTarget.ofTagWords_tagWord_word a, ← CapTarget.ofTagWords_tagWord_word b,
      h.1, h.2])
  else
    isFalse fun e => h ⟨congrArg CapTarget.tagWord e, congrArg CapTarget.word e⟩

/-- WS-ZA ZA6.35: the word an audit-trail or interrupt-control target holds.  It
carries no meaning (no check reads it); the boot writes it and a copy or mint
carries it over. -/
def CapTarget.authorityCode : UInt64 := 0

/-- Architecture-neutral address of a capability slot inside a CNode object.

Lives here rather than in `Model/State.lean` because it is part of the *object*
model — an address into a CNode — and because `IpcMessage` below has to name one:
a transferred capability carries the slot it came from, so the derivation tree
records the real source rather than a synthesised stand-in.  `State.lean` imports
this module, and both are in `namespace SeLe4n.Model`, so `SeLe4n.Model.SlotRef`
is unchanged for every consumer. -/
structure SlotRef where
  cnode : SeLe4n.ObjId
  slot : SeLe4n.Slot
  deriving Repr

/-- Two slot addresses are equal when their CNode and slot words are.  Inlined
and field by field, so comparing two addresses builds neither (a derived
instance compares through an out-of-line function that takes the records). -/
@[inline] instance : DecidableEq SlotRef := fun a b =>
  if h1 : a.cnode = b.cnode then
    if h2 : a.slot = b.slot then isTrue (by cases a; cases b; cases h1; cases h2; rfl)
    else isFalse fun h => h2 (h ▸ rfl)
  else isFalse fun h => h1 (h ▸ rfl)

/-- A slot address rebuilt from its two words is the address.  Code that passes
an address across a call as its CNode and slot words rebuilds it where a theorem
reads it. -/
@[simp] theorem SlotRef.mk_cnode_slot (r : SlotRef) : SlotRef.mk r.cnode r.slot = r := rfl

/-- WS-G1: Hash instance for composite HashMap/HashSet keying.
    Combines cnode and slot hashes via `mixHash` for uniform distribution.
    BEq is already provided by DecidableEq via instBEqOfDecidableEq. -/
@[inline] instance : Hashable SlotRef where
  hash a := mixHash (hash a.cnode) (hash a.slot)

/-- **WS-BP BP7.1 (`v0.36.7`): where a frame capability has mapped its frame** —
the address space (by ASID) and the virtual address.

seL4's frame capability carries exactly this pair (`capFMappedASID`,
`capFMappedAddress`), and it is what makes a mapping *belong to* a capability:
deleting the capability finalises it (`finaliseCap` → `unmapPage`), so no
mapping outlives the authority that made it.  A `VSpaceRoot` records a physical
address, not the capability that installed it, so without this record a
capability deletion cannot find its own mapping — which is how a revoked frame
capability used to leave its page mapped until the untyped was reset. -/
structure FrameMapping where
  asid : SeLe4n.ASID
  vaddr : SeLe4n.VAddr
  /-- **PR #904 review (`v0.36.41`): which mapping of the frame this is.**  The
      frame's counter once this capability's map advanced it (`mapEpoch + 1`,
      so `0` names no mapping); the page's leaf entry carries the same number
      in its second word (`Architecture.leafEntryLive`).  A record is the capability's own mapping
      only while the two agree, so a record gone stale — the address space
      unmapped the address, or was destroyed and its ASID reused — cannot claim
      a later mapping of the same frame at the same address.  The number is
      unique for the frame's lifetime, and a frame outlives every record that
      names it (a reset refuses while any capability to it survives). -/
  epoch : UInt64 := 0
  deriving Repr, DecidableEq

/-- **WS-BP BP7.1 (`v0.36.7`): one page as an address space maps it** — the
ASID, the virtual address and the physical page the translation names.  The
unit a mapping teardown works in: a frame capability's `FrameMapping` together
with the frame's `base`, or a VSpace root's entry together with the root's ASID.
Carrying the physical page is what lets a teardown remove a translation only if
it still names *this* page, so a record gone stale — the address space unmapped
or reused the address — removes nothing that is not its own. -/
structure MappedPage where
  asid : SeLe4n.ASID
  vaddr : SeLe4n.VAddr
  paddr : SeLe4n.PAddr
  /-- **PR #904 review (`v0.36.41`)**: whether the page is checked against a
      mapping epoch: `true` for a page a capability's record names, `false`
      for a page read off an address space itself (the pages beneath a page
      table being finalised, `pageTableMappingsBeneath`), which removes
      whatever maps the page.  A flag beside a plain word rather than an
      `Option`, which would box the word. -/
  byEpoch : Bool := false
  /-- The mapping epoch the capability's record names (`FrameMapping.epoch`),
      read only when `byEpoch`. -/
  epoch : UInt64 := 0
  deriving Repr, DecidableEq

/-- WS-F5/D2b: Capability with order-independent rights set.
    `rights` is an `AccessRightSet` (bitmask), replacing the prior `List AccessRight`.

    **WS-BP BP7.1 (`v0.36.7`)**: `mapping` is the frame mapping this capability
    made (`FrameMapping`).  Only `.vspaceMap` writes it, on the invoked frame
    capability's own slot; a **derived** capability — a copy, a mint, an IPC
    transfer — starts with none (`withoutMapping`, seL4's `deriveCap`), a move
    carries it, and destroying the capability unmaps what it records.

    Every field is a machine word, a byte or a flag, as a slot holds them
    (`Capability.head` and the words after it), so a capability read from a slot
    is read word by word and no target cell is built.  The target is the pair
    `targetTag`, `targetWord`, read through the `target` view and written
    through `Capability.of` and `withTarget`. -/
structure Capability where
  /-- The target's constructor (`CapTarget.tagWord`). -/
  targetTag : UInt64
  /-- The target's word (`CapTarget.word`). -/
  targetWord : UInt64
  rights : AccessRightSet
  /-- WS-ZA ZA5.3 part 6: the badge's word, meaningful only when `badged`.
      Held as a plain word with a flag, as a blocked sender's TCB holds its
      badge (`ipcBadge` / `ipcBadged`): an `Option` field boxed every badge a
      mint wrote, so a badged mint allocated.  Read through the `badge` view. -/
  badgeWord : SeLe4n.Badge := SeLe4n.Badge.zero
  /-- Whether the capability carries a badge (`badgeWord` holds it). -/
  badged : Bool := false
  /-- WS-ZA ZA5.4: the recorded mapping's ASID, meaningful only when `mapped`.
      The record is held as words with a flag, as seL4's frame capability holds
      its mapped ASID and address: an `Option FrameMapping` field built the
      record and its `some` on every map.  Read through the `mapping` view. -/
  mapAsid : SeLe4n.ASID := default
  /-- The recorded mapping's virtual address. -/
  mapVaddr : SeLe4n.VAddr := default
  /-- The recorded mapping's epoch (`FrameMapping.epoch`). -/
  mapEpoch : UInt64 := 0
  /-- Whether the capability records a mapping (`mapAsid`, `mapVaddr` and
      `mapEpoch` hold it). -/
  mapped : Bool := false
  /-- WS-ZA ZA5.4 part 13: **the free index** of the untyped this capability
      names — the byte offset in its region where the next carve through this
      capability starts — meaningful only for an untyped target, as seL4's
      `capFreeIndex`.  The carve reads it and advances it in this capability's
      own slot (`untypedRetypeObject`); a copy, mint or transfer of an untyped
      capability hands the source's index to the new capability and sets the
      source's to full (`untypedSourceSetFull`, seL4's `setUntypedCapAsFull`),
      so only the newest one carves.  A machine word, as seL4's
      `capFreeIndex`, held unboxed; read through the `freeIndex` view. -/
  freeIndexWord : UInt64 := 0
  /-- WS-SX SX2: **the guard of a CNode capability**, seL4's `capCNodeGuard`,
      meaningful only for a capability naming a CNode.  The resolver compares
      the top `cnodeGuardSize` bits of the address left to resolve with it
      before it indexes the CNode (`resolveAddressBits`, seL4's
      `cspace.c`).  The guard is the capability's, not the object's, so two
      capabilities to one CNode may resolve through it with different guards.
      A machine word, as seL4's `cap_cnode_cap` holds it, so the record holds it
      unboxed and a guard at or above `2^63` is no heap number; `0` on every
      capability that is not a CNode's. -/
  cnodeGuard : UInt64 := 0
  /-- WS-SX SX2: the guard's width in bits, seL4's six-bit
      `capCNodeGuardSize`, a byte held unboxed beside the guard. -/
  cnodeGuardSize : UInt8 := 0
  /-- The constructor word is one of the nine. -/
  targetTag_lt : targetTag < 9
  deriving DecidableEq

namespace Capability

/-- **What the capability names**: the view of its two target words.  Inlined,
so a caller that matches it branches on the constructor word and builds no
target. -/
@[inline] def target (cap : Capability) : CapTarget :=
  CapTarget.ofTagWords cap.targetTag cap.targetWord

/-- **The capability to `target` with `rights`** and nothing else: no badge, no
mapping record, a zero free index and no guard. -/
@[inline] def of (target : CapTarget) (rights : AccessRightSet) : Capability :=
  { targetTag := target.tagWord, targetWord := target.word, rights,
    targetTag_lt := target.tagWord_lt }

/-- The capability naming `target` instead, every other field kept. -/
@[inline] def withTarget (cap : Capability) (target : CapTarget) : Capability :=
  { cap with targetTag := target.tagWord, targetWord := target.word,
             targetTag_lt := target.tagWord_lt }

instance : Inhabited Capability := ⟨of default default⟩

theorem target_tagWord (cap : Capability) : cap.target.tagWord = cap.targetTag :=
  CapTarget.tagWord_ofTagWords cap.targetTag_lt _

@[simp] theorem target_word (cap : Capability) : cap.target.word = cap.targetWord :=
  CapTarget.word_ofTagWords _ _

/-- A capability holding a target's two words names that target. -/
@[simp] theorem target_mk (t : CapTarget) (r : AccessRightSet) (bw : SeLe4n.Badge) (b : Bool)
    (a : SeLe4n.ASID) (v : SeLe4n.VAddr) (e : UInt64) (m : Bool) (f g : UInt64) (gs : UInt8)
    (h : t.tagWord < 9) :
    (Capability.mk t.tagWord t.word r bw b a v e m f g gs h).target = t :=
  CapTarget.ofTagWords_tagWord_word t

/-- A capability holding another's two target words names the other's target. -/
@[simp] theorem target_mk_words (c : Capability) (r : AccessRightSet) (bw : SeLe4n.Badge) (b : Bool)
    (a : SeLe4n.ASID) (v : SeLe4n.VAddr) (e : UInt64) (m : Bool) (f g : UInt64) (gs : UInt8)
    (h : c.targetTag < 9) :
    (Capability.mk c.targetTag c.targetWord r bw b a v e m f g gs h).target = c.target := rfl

@[simp] theorem of_target (t : CapTarget) (r : AccessRightSet) : (of t r).target = t :=
  CapTarget.ofTagWords_tagWord_word t

@[simp] theorem of_targetTag (t : CapTarget) (r : AccessRightSet) :
    (of t r).targetTag = t.tagWord := rfl

@[simp] theorem of_targetWord (t : CapTarget) (r : AccessRightSet) :
    (of t r).targetWord = t.word := rfl

@[simp] theorem of_rights (t : CapTarget) (r : AccessRightSet) : (of t r).rights = r := rfl

@[simp] theorem withTarget_target (cap : Capability) (t : CapTarget) :
    (cap.withTarget t).target = t :=
  CapTarget.ofTagWords_tagWord_word t

/-- **Two capabilities are equal exactly when their fields are**, the two target
words read as one target. -/
theorem ext_target {a b : Capability} (hT : a.target = b.target) (hR : a.rights = b.rights)
    (hBw : a.badgeWord = b.badgeWord) (hB : a.badged = b.badged) (hA : a.mapAsid = b.mapAsid)
    (hV : a.mapVaddr = b.mapVaddr) (hE : a.mapEpoch = b.mapEpoch) (hM : a.mapped = b.mapped)
    (hF : a.freeIndexWord = b.freeIndexWord) (hG : a.cnodeGuard = b.cnodeGuard)
    (hGs : a.cnodeGuardSize = b.cnodeGuardSize) : a = b := by
  have h1 := (target_tagWord a).symm.trans ((congrArg CapTarget.tagWord hT).trans (target_tagWord b))
  have h2 := (target_word a).symm.trans ((congrArg CapTarget.word hT).trans (target_word b))
  cases a; cases b; simp_all

/-- Writing back the target a capability names leaves it as it is. -/
@[simp] theorem withTarget_self (cap : Capability) : cap.withTarget cap.target = cap := by
  apply ext_target <;> first | exact withTarget_target _ _ | rfl

end Capability

instance : Repr Capability := ⟨fun c p => reprPrec
  (c.target, c.rights, c.badgeWord, c.badged, c.mapAsid, c.mapVaddr, c.mapEpoch, c.mapped,
    c.freeIndexWord, c.cnodeGuard, c.cnodeGuardSize) p⟩

namespace Capability

/-- **The capability's free index**, the `Nat` view of its word. -/
@[inline] def freeIndex (cap : Capability) : Nat := cap.freeIndexWord.toNat

@[simp] theorem freeIndexWord_toNat (cap : Capability) :
    cap.freeIndexWord.toNat = cap.freeIndex := rfl

end Capability

/-- seL4's `cnodeCapData_get_guardSize` (64-bit): bits 5:0 of the data word. -/
@[inline] def capDataGuardSize (w : UInt64) : UInt8 := (w &&& 63).toUInt8

/-- seL4's `cnodeCapData_get_guard` masked to the guard size: bits 63:6 of the
data word, `& MASK(guardSize)`. -/
@[inline] def capDataGuard (w : UInt64) : UInt64 :=
  (w >>> 6) % ((1 : UInt64) <<< (w &&& 63))

theorem toNat_capDataGuardSize (w : UInt64) : (capDataGuardSize w).toNat = (w &&& 63).toNat := by
  have : (w &&& 63).toNat ≤ 63 := by
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  unfold capDataGuardSize
  rw [UInt64.toNat_toUInt8]
  exact Nat.mod_eq_of_lt (by omega)

theorem capDataGuardSize_lt (w : UInt64) : (capDataGuardSize w).toNat < 64 := by
  rw [toNat_capDataGuardSize]
  have : (w &&& 63).toNat ≤ 63 := by
    rw [UInt64.toNat_and]; exact Nat.and_le_right
  omega

theorem capDataGuard_lt (w : UInt64) :
    (capDataGuard w).toNat < 2 ^ (capDataGuardSize w).toNat := by
  have hs := capDataGuardSize_lt w
  rw [toNat_capDataGuardSize] at hs ⊢
  unfold capDataGuard
  have hm : ((1 : UInt64) <<< (w &&& 63)).toNat = 2 ^ (w &&& 63).toNat := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.toNat_one, Nat.one_shiftLeft]
    rw [Nat.mod_eq_of_lt (by omega : (w &&& 63).toNat < 64)]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)
  rw [UInt64.toNat_mod, hm]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

namespace Capability

/-- WS-ZA ZA5.4: **the capability's mapping record**, the `Option` view of the
`mapped` flag and its words. -/
@[inline] def mapping (cap : Capability) : Option FrameMapping :=
  if cap.mapped then some ⟨cap.mapAsid, cap.mapVaddr, cap.mapEpoch⟩ else none

/-- The capability with its mapping record replaced: the words and flag of `m`,
zero words for `none`. -/
@[inline] def withMapping (cap : Capability) (m : Option FrameMapping) : Capability :=
  match m with
  | some m => { cap with mapAsid := m.asid, mapVaddr := m.vaddr, mapEpoch := m.epoch, mapped := true }
  | none => { cap with mapAsid := default, mapVaddr := default, mapEpoch := 0, mapped := false }

/-- The capability with mapping record `(asid, vaddr, epoch)`, written over its
own record. -/
@[inline] def setMapped (c : Capability) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (epoch : UInt64) : Capability :=
  { c with mapAsid := asid, mapVaddr := vaddr, mapEpoch := epoch, mapped := true }

theorem setMapped_eq (c : Capability) (asid : SeLe4n.ASID) (vaddr : SeLe4n.VAddr)
    (epoch : UInt64) : c.setMapped asid vaddr epoch = c.withMapping (some ⟨asid, vaddr, epoch⟩) := rfl

@[simp] theorem withMapping_mapping (cap : Capability) (m : Option FrameMapping) :
    (cap.withMapping m).mapping = m := by
  cases m <;> rfl

@[simp] theorem withMapping_target (cap : Capability) (m : Option FrameMapping) :
    (cap.withMapping m).target = cap.target := by cases m <;> rfl

@[simp] theorem withMapping_rights (cap : Capability) (m : Option FrameMapping) :
    (cap.withMapping m).rights = cap.rights := by cases m <;> rfl

@[simp] theorem withMapping_badgeWord (cap : Capability) (m : Option FrameMapping) :
    (cap.withMapping m).badgeWord = cap.badgeWord := by cases m <;> rfl

@[simp] theorem withMapping_badged (cap : Capability) (m : Option FrameMapping) :
    (cap.withMapping m).badged = cap.badged := by cases m <;> rfl

@[simp] theorem withMapping_freeIndex (cap : Capability) (m : Option FrameMapping) :
    (cap.withMapping m).freeIndex = cap.freeIndex := by cases m <;> rfl

/-- WS-SX SX2: **the capability with CNode guard `guard`, `guardSize` bits
wide**, every other field kept — seL4's `cap_cnode_cap_set_capCNodeGuard` and
`cap_cnode_cap_set_capCNodeGuardSize`. -/
@[inline] def withCNodeGuard (cap : Capability) (guard : UInt64) (guardSize : UInt8) : Capability :=
  { cap with cnodeGuard := guard, cnodeGuardSize := guardSize }

@[simp] theorem withCNodeGuard_target (cap : Capability) (g : UInt64) (gs : UInt8) :
    (cap.withCNodeGuard g gs).target = cap.target := rfl

@[simp] theorem withCNodeGuard_rights (cap : Capability) (g : UInt64) (gs : UInt8) :
    (cap.withCNodeGuard g gs).rights = cap.rights := rfl

@[simp] theorem withCNodeGuard_freeIndex (cap : Capability) (g : UInt64) (gs : UInt8) :
    (cap.withCNodeGuard g gs).freeIndex = cap.freeIndex := rfl

@[simp] theorem withCNodeGuard_cnodeGuard (cap : Capability) (g : UInt64) (gs : UInt8) :
    (cap.withCNodeGuard g gs).cnodeGuard = g := rfl

@[simp] theorem withCNodeGuard_cnodeGuardSize (cap : Capability) (g : UInt64) (gs : UInt8) :
    (cap.withCNodeGuard g gs).cnodeGuardSize = gs := rfl

@[simp] theorem withCNodeGuard_self (cap : Capability) :
    cap.withCNodeGuard cap.cnodeGuard cap.cnodeGuardSize = cap := rfl

/-- **The capability with free index word `w`**, every other field kept —
seL4's `cap_untyped_cap_set_capFreeIndex`. -/
@[inline] def withFreeIndexWord (cap : Capability) (w : UInt64) : Capability :=
  { cap with freeIndexWord := w }

/-- WS-ZA ZA5.4 part 13: **the capability with free index `idx`**, every other
field kept, read modulo the word. -/
@[inline] def withFreeIndex (cap : Capability) (idx : Nat) : Capability :=
  cap.withFreeIndexWord (UInt64.ofNat idx)

@[simp] theorem withFreeIndex_freeIndex (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).freeIndex = idx % 2 ^ 64 := UInt64.toNat_ofNat'

theorem withFreeIndex_freeIndex_of_lt (cap : Capability) {idx : Nat} (h : idx < 2 ^ 64) :
    (cap.withFreeIndex idx).freeIndex = idx := by
  rw [withFreeIndex_freeIndex, Nat.mod_eq_of_lt h]

@[simp] theorem withFreeIndexWord_freeIndex (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).freeIndex = w.toNat := rfl

/-- A word's own index is the word: `withFreeIndex` of a word's view writes the
word back. -/
theorem withFreeIndex_toNat (cap : Capability) (w : UInt64) :
    cap.withFreeIndex w.toNat = cap.withFreeIndexWord w := by
  unfold withFreeIndex; rw [UInt64.ofNat_toNat]

@[simp] theorem withFreeIndex_target (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).target = cap.target := rfl

@[simp] theorem withFreeIndex_rights (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).rights = cap.rights := rfl

@[simp] theorem withFreeIndex_badgeWord (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).badgeWord = cap.badgeWord := rfl

@[simp] theorem withFreeIndex_badged (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).badged = cap.badged := rfl

@[simp] theorem withFreeIndex_mapped (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).mapped = cap.mapped := rfl

@[simp] theorem withFreeIndexWord_target (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).target = cap.target := rfl

@[simp] theorem withFreeIndexWord_rights (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).rights = cap.rights := rfl

@[simp] theorem withFreeIndexWord_badgeWord (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).badgeWord = cap.badgeWord := rfl

@[simp] theorem withFreeIndexWord_badged (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).badged = cap.badged := rfl

@[simp] theorem withFreeIndexWord_mapped (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).mapped = cap.mapped := rfl

@[simp] theorem withFreeIndexWord_mapAsid (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).mapAsid = cap.mapAsid := rfl

@[simp] theorem withFreeIndexWord_mapVaddr (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).mapVaddr = cap.mapVaddr := rfl

@[simp] theorem withFreeIndexWord_mapEpoch (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).mapEpoch = cap.mapEpoch := rfl

@[simp] theorem withFreeIndexWord_cnodeGuard (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).cnodeGuard = cap.cnodeGuard := rfl

@[simp] theorem withFreeIndexWord_cnodeGuardSize (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).cnodeGuardSize = cap.cnodeGuardSize := rfl


/-- WS-ZA ZA5.3 part 6: **the capability's badge**, the `Option` view of the
`badged` flag and `badgeWord`. -/
@[inline] def badge (cap : Capability) : Option SeLe4n.Badge :=
  if cap.badged then some cap.badgeWord else none

@[simp] theorem of_badge (t : CapTarget) (r : AccessRightSet) : (of t r).badge = none := rfl

@[simp] theorem of_cnodeGuard (t : CapTarget) (r : AccessRightSet) : (of t r).cnodeGuard = 0 := rfl

@[simp] theorem of_cnodeGuardSize (t : CapTarget) (r : AccessRightSet) :
    (of t r).cnodeGuardSize = 0 := rfl

/-- A capability whose badge word and flag spell `o` has the badge `o`. -/
theorem badge_of_option (cap : Capability) (o : Option SeLe4n.Badge)
    (hw : cap.badgeWord = SeLe4n.Badge.ofOption o) (hb : cap.badged = o.isSome) :
    cap.badge = o := by
  unfold badge
  rw [hw, hb]
  cases o <;> rfl

/-- **The badge a signal through this capability ORs into its notification**:
the badge minted into the capability, and the zero badge for an unbadged one —
seL4's `sendSignal` argument `cap_notification_cap_get_capNtfnBadge(cap)`.  The
caller has no say in it: no message register is read.  Read from the word and
the flag, so a signal that reads them from the slot in place builds no
`Option`. -/
@[inline] def signalBadge (cap : Capability) : SeLe4n.Badge :=
  if cap.badged then cap.badgeWord else SeLe4n.Badge.zero

/-- A signal's badge is the capability's badge, the zero badge when it has
none. -/
theorem signalBadge_eq_ofOption (cap : Capability) :
    cap.signalBadge = SeLe4n.Badge.ofOption cap.badge := by
  unfold signalBadge badge
  cases cap.badged <;> rfl

/-- The capability with its badge replaced: the word and flag of `b`. -/
@[inline] def withBadge (cap : Capability) (b : Option SeLe4n.Badge) : Capability :=
  { cap with badgeWord := SeLe4n.Badge.ofOption b, badged := b.isSome }

@[simp] theorem withBadge_badge (cap : Capability) (b : Option SeLe4n.Badge) :
    (cap.withBadge b).badge = b := by
  cases b <;> rfl

@[simp] theorem withCNodeGuard_badge (cap : Capability) (g : UInt64) (gs : UInt8) :
    (cap.withCNodeGuard g gs).badge = cap.badge := rfl

@[simp] theorem withBadge_target (cap : Capability) (b : Option SeLe4n.Badge) :
    (cap.withBadge b).target = cap.target := rfl

@[simp] theorem withBadge_rights (cap : Capability) (b : Option SeLe4n.Badge) :
    (cap.withBadge b).rights = cap.rights := rfl

@[simp] theorem withBadge_mapping (cap : Capability) (b : Option SeLe4n.Badge) :
    (cap.withBadge b).mapping = cap.mapping := rfl

@[simp] theorem withBadge_freeIndex (cap : Capability) (b : Option SeLe4n.Badge) :
    (cap.withBadge b).freeIndex = cap.freeIndex := rfl

@[simp] theorem withFreeIndex_mapping (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).mapping = cap.mapping := rfl

@[simp] theorem withFreeIndex_badge (cap : Capability) (idx : Nat) :
    (cap.withFreeIndex idx).badge = cap.badge := rfl

@[simp] theorem withFreeIndexWord_mapping (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).mapping = cap.mapping := rfl

@[simp] theorem withFreeIndexWord_badge (cap : Capability) (w : UInt64) :
    (cap.withFreeIndexWord w).badge = cap.badge := rfl

/-- The capability of the given target, rights, badge words and mapping record. -/
@[inline] def ofWords (target : CapTarget) (rights : AccessRightSet) (badgeWord : SeLe4n.Badge)
    (badged : Bool) (m : Option FrameMapping) : Capability :=
  match m with
  | some m => { of target rights with
                badgeWord, badged, mapAsid := m.asid, mapVaddr := m.vaddr,
                mapEpoch := m.epoch, mapped := true }
  | none => { of target rights with badgeWord, badged }

@[simp] theorem ofWords_target (t : CapTarget) (r : AccessRightSet) (w : SeLe4n.Badge) (b : Bool)
    (m : Option FrameMapping) : (ofWords t r w b m).target = t := by
  cases m <;> exact of_target t r

@[simp] theorem ofWords_rights (t : CapTarget) (r : AccessRightSet) (w : SeLe4n.Badge) (b : Bool)
    (m : Option FrameMapping) : (ofWords t r w b m).rights = r := by cases m <;> rfl

@[simp] theorem ofWords_badgeWord (t : CapTarget) (r : AccessRightSet) (w : SeLe4n.Badge) (b : Bool)
    (m : Option FrameMapping) : (ofWords t r w b m).badgeWord = w := by cases m <;> rfl

@[simp] theorem ofWords_badged (t : CapTarget) (r : AccessRightSet) (w : SeLe4n.Badge) (b : Bool)
    (m : Option FrameMapping) : (ofWords t r w b m).badged = b := by cases m <;> rfl

@[simp] theorem ofWords_mapping (t : CapTarget) (r : AccessRightSet) (w : SeLe4n.Badge) (b : Bool)
    (m : Option FrameMapping) : (ofWords t r w b m).mapping = m := by cases m <;> rfl

@[simp] theorem ofWords_freeIndex (t : CapTarget) (r : AccessRightSet) (w : SeLe4n.Badge) (b : Bool)
    (m : Option FrameMapping) : (ofWords t r w b m).freeIndex = 0 := by cases m <;> rfl

/-- The capability of the given target, rights, badge and mapping. -/
@[inline] def ofParts (target : CapTarget) (rights : AccessRightSet)
    (badge : Option SeLe4n.Badge) (mapping : Option FrameMapping := none) : Capability :=
  ofWords target rights (SeLe4n.Badge.ofOption badge) badge.isSome mapping

@[simp] theorem ofParts_target (t : CapTarget) (r : AccessRightSet) (b : Option SeLe4n.Badge)
    (m : Option FrameMapping) : (ofParts t r b m).target = t := by simp [ofParts]

@[simp] theorem ofParts_rights (t : CapTarget) (r : AccessRightSet) (b : Option SeLe4n.Badge)
    (m : Option FrameMapping) : (ofParts t r b m).rights = r := by simp [ofParts]

@[simp] theorem ofParts_badge (t : CapTarget) (r : AccessRightSet) (b : Option SeLe4n.Badge)
    (m : Option FrameMapping) : (ofParts t r b m).badge = b := by
  cases b <;> cases m <;> rfl

@[simp] theorem ofParts_mapping (t : CapTarget) (r : AccessRightSet) (b : Option SeLe4n.Badge)
    (m : Option FrameMapping) : (ofParts t r b m).mapping = m := by simp [ofParts]

@[simp] theorem ofParts_freeIndex (t : CapTarget) (r : AccessRightSet) (b : Option SeLe4n.Badge)
    (m : Option FrameMapping) : (ofParts t r b m).freeIndex = 0 := by simp [ofParts]

/-- Two capabilities are equal exactly when their parts are. -/
theorem ofParts_inj {t t' : CapTarget} {r r' : AccessRightSet} {b b' : Option SeLe4n.Badge}
    {m m' : Option FrameMapping} :
    ofParts t r b m = ofParts t' r' b' m' ↔ t = t' ∧ r = r' ∧ b = b' ∧ m = m' := by
  constructor
  · intro h
    have h1 := congrArg target h; have h2 := congrArg rights h
    have h3 := congrArg badge h; have h4 := congrArg mapping h
    simp only [ofParts_target, ofParts_rights, ofParts_badge, ofParts_mapping] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- A capability of no badge has the `none` badge. -/
@[simp] theorem badge_of_unbadged (cap : Capability) (h : cap.badged = false) :
    cap.badge = none := by
  simp [badge, h]

/-- WS-F5/D2b: Check if a capability has a specific right. O(1) bit test. -/
@[inline] def hasRight (cap : Capability) (right : AccessRight) : Bool :=
  cap.rights.mem right

/-- **Whether the capability admits an invocation's required right** (WS-SX
SX44): `none` where seL4 checks no right of the invoked capability, so every
capability admits it; `some r` where the capability must hold `r`. -/
@[inline, reducible] def admitsRight (cap : Capability) : Option AccessRight → Bool
  | none => true
  | some right => cap.hasRight right

@[simp] theorem admitsRight_none (cap : Capability) : cap.admitsRight none = true := rfl

@[simp] theorem admitsRight_some (cap : Capability) (right : AccessRight) :
    cap.admitsRight (some right) = cap.hasRight right := rfl

/-- **WS-BP BP7.1 (`v0.36.7`): the capability a derivation produces** — this one
with its mapping record cleared, seL4's `deriveCap` for a frame capability.  A
copy or a transfer is a *new* authority over the frame, not the authority that
made the mapping: were the record carried, two capabilities would each claim one
mapping and destroying either would unmap the other's. -/
@[inline] def withoutMapping (cap : Capability) : Capability :=
  cap.withMapping none

@[simp] theorem withoutMapping_target (cap : Capability) :
    cap.withoutMapping.target = cap.target := rfl

/-- **The capability with its rights masked by `mask`**, seL4's
`maskCapRights` (`AccessRightSet.maskBy`), every other field kept.  A copy
derives its capability so (`cspaceCopy`), never refusing a mask, as seL4's
`CNode_Copy` does not. -/
@[inline] def maskRights (cap : Capability) (mask : AccessRightSet) : Capability :=
  { cap with rights := cap.rights.maskBy mask }

@[simp] theorem maskRights_target (cap : Capability) (mask : AccessRightSet) :
    (cap.maskRights mask).target = cap.target := rfl

@[simp] theorem maskRights_rights (cap : Capability) (mask : AccessRightSet) :
    (cap.maskRights mask).rights = cap.rights.maskBy mask := rfl

@[simp] theorem maskRights_badge (cap : Capability) (mask : AccessRightSet) :
    (cap.maskRights mask).badge = cap.badge := rfl

@[simp] theorem maskRights_freeIndex (cap : Capability) (mask : AccessRightSet) :
    (cap.maskRights mask).freeIndex = cap.freeIndex := rfl

/-- The mask of every right leaves the capability as it is. -/
@[simp] theorem maskRights_full (cap : Capability) : cap.maskRights .full = cap := by
  unfold maskRights; rw [AccessRightSet.maskBy_full]

/-- AK7-I (F-M07 / MEDIUM): Null capability predicate.

Returns `true` when the capability is sentinel-initialised — its target
references the reserved `ObjId.sentinel` (value 0) and carries no access
rights. This mirrors seL4's `seL4_CapNull` convention, which combines a
null object reference with the empty rights set.

**Callers:** Sensitive entry points (`cspaceInvoke`, `cspaceMint`,
`cspaceCopy`) should reject null capabilities at the ABI boundary by
combining `isNull cap = false` with the usual access-right checks. A null
capability carrying bits in the target's `replyCap` arm is
treated as non-null so that structural capability pointers survive the
check. -/
@[inline] def isNull (cap : Capability) : Bool :=
  match cap.target with
  | .object oid => oid.isReserved && cap.rights.word = 0
  | _           => false

/-- AK7-I: Structural negation — a capability is NOT null when either its
target is non-object, its object id is non-sentinel, or it carries any
access right. The predicate is `Bool`-valued so callers can discharge it
with `decide`. -/
@[inline] def isNotNull (cap : Capability) : Bool := !cap.isNull

/-- AK7-I: `isNotNull` reflects `!isNull`. -/
theorem isNotNull_iff (cap : Capability) :
    cap.isNotNull = true ↔ cap.isNull = false := by
  simp [isNotNull]

/-- AK7-I: Canonical null capability. Mirrors `seL4_CapNull` — target is
`ObjId.sentinel`, rights set is empty, badge is `none`. Useful as a
default/sentinel capability for CSpace slot initialisation. -/
def null : Capability :=
  (Capability.of (.object ObjId.sentinel) AccessRightSet.empty)

/-- AK7-I: The canonical null capability satisfies `isNull`. -/
theorem null_isNull : (Capability.null).isNull = true := by
  simp [null, isNull, AccessRightSet.empty, ObjId.isReserved, ObjId.sentinel]

/-- WS-SM SM9.A.9: **the read-only audit capability** a monitoring deployment
mints for a subject that should be able to read the declassification audit trail
but not to drain it.

Named rather than left to each mint site to assemble, because the distinction
between this and `auditTrailManage` is the whole reason the two audit syscalls
require different rights: a deployment that hands out only this one has a reader
that provably cannot remove evidence. -/
def auditTrailRead : Capability :=
  (Capability.of (.auditTrail CapTarget.authorityCode) (AccessRightSet.ofList [.read]))

/-- WS-SM SM9.A.9: **the read-and-drain audit capability**, for the deployment's
audit monitor.  Draining additionally requires the configured
`LabelingContext.auditMonitorClearance`, so this right is necessary and not
sufficient. -/
def auditTrailManage : Capability :=
  (Capability.of (.auditTrail CapTarget.authorityCode) (AccessRightSet.ofList [.read, .write]))

/-- WS-SM SM9.A.9 (**the separation, as a theorem**): a read-only audit
capability grants the reader's right and **not** the drain's.

The property a monitoring deployment relies on when it hands one out. -/
theorem auditTrailRead_cannot_drain :
    Capability.auditTrailRead.hasRight .read = true ∧
    Capability.auditTrailRead.hasRight .write = false := by
  constructor <;> rfl

/-- WS-SM SM9.A.9: the monitor's capability grants both. -/
theorem auditTrailManage_can_drain :
    Capability.auditTrailManage.hasRight .read = true ∧
    Capability.auditTrailManage.hasRight .write = true := by
  constructor <;> rfl

/-- WS-SM SM9.A.9: both audit capabilities are non-null, so they survive the
AK7-I null-capability gate at every entry point that runs it. -/
theorem auditTrail_capabilities_not_null :
    Capability.auditTrailRead.isNull = false ∧
    Capability.auditTrailManage.isNull = false := by
  constructor <;> rfl

/-- WS-ZA ZA6.4: **core `core`'s scheduling-control capability**, as the boot
hands it to the root task: the `.write` right a configure requires
(`syscallRequiredRight .schedContextConfigure`) and nothing else. -/
def schedControlOf (core : UInt64) : Capability :=
  (Capability.of (.schedControl core) (AccessRightSet.ofList [.write]))

/-- WS-ZA ZA6.4: a scheduling-control capability is non-null, so it survives the
null-capability gate at every entry point that runs it. -/
theorem schedControlOf_not_null (core : UInt64) : (Capability.schedControlOf core).isNull = false := by
  rfl

/-- WS-ZA ZA6.32: **the interrupt-control capability**, as the boot hands it to
the root task: the `.write` right `seL4_IRQControl_Get` requires
(`syscallRequiredRight .irqControlGet`) and nothing else. -/
def irqControl : Capability :=
  (Capability.of (.irqControl CapTarget.authorityCode) (AccessRightSet.ofList [.write]))

/-- WS-ZA ZA6.32: the interrupt-control capability is non-null. -/
theorem irqControl_not_null : Capability.irqControl.isNull = false := by
  rfl

/-- WS-SX SX6.7: **the service-registry capability**, as the boot hands it to
the root task: `.read` to query (`syscallRequiredRight .serviceQuery`) and
`.write` to register and revoke.  A holder can mint a read-only copy that
queries and provably cannot register or revoke. -/
def serviceRegistry : Capability :=
  (Capability.of (.serviceRegistry CapTarget.authorityCode) (AccessRightSet.ofList [.read, .write]))

/-- WS-SX SX6.7: the service-registry capability is non-null. -/
theorem serviceRegistry_not_null : Capability.serviceRegistry.isNull = false := by
  rfl

/-- WS-SX SX53.2 (D84): **the ASID-control capability**, as the boot hands it to
the root task: the `.write` right, as the interrupt control's, and nothing
else. -/
def asidControl : Capability :=
  (Capability.of (.asidControl CapTarget.authorityCode) (AccessRightSet.ofList [.write]))

/-- WS-SX SX53.2 (D84): **the capability to the ASID pool object `pool`**, as
the boot hands the root task its own ASID's pool: the `.write` right and
nothing else. -/
def asidPoolOf (pool : SeLe4n.ObjId) : Capability :=
  (Capability.of (.asidPool pool) (AccessRightSet.ofList [.write]))

/-- WS-ZA ZA6.32: **interrupt line `irq`'s handler capability**, as
`seL4_IRQControl_Get` issues it: the `.write` right the handler invocations
require (`syscallRequiredRight .irqHandlerAck`) and nothing else. -/
@[inline] def irqHandlerOf (irq : UInt64) : Capability :=
  (Capability.of (.irqHandler irq) (AccessRightSet.ofList [.write]))

/-- WS-ZA ZA6.32: an interrupt-handler capability is non-null. -/
theorem irqHandlerOf_not_null (irq : UInt64) : (Capability.irqHandlerOf irq).isNull = false := by
  rfl

/-- AK7-I (F-M07 / MEDIUM): Fail-closed gate helper for capability-using
entry points. Returns `some cap` when the capability is non-null, `none`
otherwise. Callers at the syscall boundary (e.g., `cspaceInvoke`,
`cspaceMint`, `cspaceCopy`) should chain through `requireNotNull` when
accepting caller-supplied capabilities to reject `seL4_CapNull`-style
sentinel caps early.

This is an additive helper; existing code continues to compile. The
integration obligation — routing all capability-using entry points
through this gate — is tracked as AK7-I.cascade (post-1.0). -/
@[inline] def requireNotNull (cap : Capability) : Option Capability :=
  if cap.isNull then none else some cap

/-- AK7-I: `requireNotNull` returns `some cap` iff the cap is not null. -/
theorem requireNotNull_isSome_iff (cap : Capability) :
    (cap.requireNotNull).isSome = true ↔ cap.isNull = false := by
  unfold requireNotNull
  cases h : cap.isNull <;> simp

/-- AK7-I: `requireNotNull` rejects the canonical null cap. -/
theorem requireNotNull_null : (Capability.null).requireNotNull = none := by
  simp [requireNotNull, null_isNull]

/-- AK7-I: The value returned by `requireNotNull` is not null. -/
theorem requireNotNull_some_not_null {cap cap' : Capability}
    (h : cap.requireNotNull = some cap') : cap'.isNull = false := by
  unfold requireNotNull at h
  split at h
  · cases h
  · rename_i hNotNull
    cases h
    simp [hNotNull]

end Capability

-- ============================================================================
-- WS-AL AL1b (cascades AK7-I): `NonNullCap` subtype for type-level null-cap
-- rejection. Replaces the earlier runtime-guard approach (reverted because
-- it overloaded `.invalidCapability`).
-- ============================================================================

/-- AL1b: Subtype witnessing that a capability is not the `seL4_CapNull`
sentinel. Any function that takes `NonNullCap` as a formal argument is
guaranteed by the Lean type system that no caller can feed it a null cap —
construction of a `NonNullCap` requires a proof of `cap.isNull = false`.

This is the *type-level* discipline counterpart to `ValidThreadId`
(AK7-E baseline). Callers who need to convert a raw `Capability` must
go through `Capability.toNonNull?`, which returns `Option NonNullCap`;
on `none` the caller is forced to either propagate a `NullCapability`
error or take a different path. -/
abbrev NonNullCap := { cap : Capability // cap.isNull = false }

namespace Capability

/-- AL1b: Forget the non-null witness — project `NonNullCap` back to a
raw `Capability`. -/
@[inline] def ofNonNull (c : NonNullCap) : Capability := c.val

/-- AL1b: Runtime-checked promotion. Returns `some ⟨cap, _⟩` when
`cap.isNull = false` and `none` otherwise. This is the canonical way a
runtime-discovered capability (e.g., the result of `cspaceLookupSlot`) is
promoted to the non-null type before being passed into an operation that
requires `NonNullCap`.

Callers that receive `none` MUST produce `KernelError.nullCapability`
(or propagate it) — the error code dedicated to this failure mode. -/
@[inline] def toNonNull? (cap : Capability) : Option NonNullCap :=
  if h : cap.isNull = false then some ⟨cap, h⟩ else none

end Capability

/-- AL1b: `toNonNull?` succeeds iff the capability is not null. -/
theorem Capability.toNonNull?_isSome_iff (cap : Capability) :
    (cap.toNonNull?).isSome = true ↔ cap.isNull = false := by
  unfold Capability.toNonNull?
  constructor
  · intro h; split at h
    · rename_i hNotNull; exact hNotNull
    · cases h
  · intro h; simp [h]

/-- AL1b: `toNonNull?` rejects the canonical null cap. -/
theorem Capability.toNonNull?_null : (Capability.null).toNonNull? = none := by
  unfold Capability.toNonNull?
  simp [null_isNull]

/-- AL1b: Projecting a `NonNullCap` back via `ofNonNull` round-trips through
`toNonNull?` — the result is `some` with the original cap. -/
theorem Capability.toNonNull?_ofNonNull (c : NonNullCap) :
    (Capability.ofNonNull c).toNonNull? = some c := by
  unfold Capability.toNonNull? Capability.ofNonNull
  simp [c.property]

/-- AL1b: Bridge lemma — if `cap.isNull = false`, then `toNonNull?` returns
`some ⟨cap, _⟩`. This is the canonical introduction pattern for callers who
have established non-nullness externally. -/
theorem Capability.toNonNull?_of_not_null
    {cap : Capability} (h : cap.isNull = false) :
    cap.toNonNull? = some ⟨cap, h⟩ := by
  unfold Capability.toNonNull?
  simp [h]

/-- AL1b: Implicit coercion `NonNullCap → Capability` via the subtype's
`.val` projection. Enables `nn.rights`, `nn.target`, `nn.badge` syntax on
`NonNullCap` values without explicit `.val` or `Capability.ofNonNull`
calls. The coercion is safe because the subtype projection is injective:
two distinct `NonNullCap`s have distinct underlying capabilities. -/
instance : CoeHead NonNullCap Capability where
  coe := Subtype.val

/-- WS-H12d/A-09: Maximum number of message registers per IPC message.
Matches seL4's `seL4_MsgMaxLength` (120 words). -/
def maxMessageRegisters : Nat := 120

/-- WS-H12d/A-09: Maximum number of extra capabilities per IPC message.
Matches seL4's `seL4_MsgMaxExtraCaps` (3 extra caps). -/
def maxExtraCaps : Nat := 3

/-- A capability in transit, **with the slot it was resolved from**.

The source travels with the capability because the receiving end is where the
derivation edge is recorded: the receiving copy is a child of the source slot
in the derivation tree, so revoking the source reaches the copy.

Carrying the pair in one array rather than two parallel ones is deliberate.  A
`caps` array beside a `capSrcSlots` array would have to be kept the same length
and the same order by every producer, and nothing in the type would say so —
exactly the implicit invariant this codebase requires to be structural.  A
transfer capability cannot be half-built. -/
structure TransferCap where
  /-- The capability being transferred. -/
  cap : Capability
  /-- The **slot it was resolved from** — the derivation-tree parent the
      receiving copy is recorded against (seL4's `transferCaps` passes the
      source `cte_t` the same way).

      A slot address is exact here because the resolution and the install run
      in one step: since WS-ZA ZA4.7 a blocked sender keeps capability
      addresses, not resolved capabilities (`IpcMessage` has no capability
      field), so no
      thread can delete the source slot and install something else there
      between the two.  Since WS-ZA ZA5.3 part 2 the slot is the tree's node,
      as seL4's `cte_t` is its own mapping-database node. -/
  srcSlot : SlotRef
  deriving Repr, DecidableEq

/-- A transfer capability with its source slot spelled out.

For fixtures, which build messages by hand rather than through
`resolveExtraCaps`.  There is deliberately **no** default: a stand-in derivation
parent is exactly the defect this structure exists to prevent, so a caller with
no real slot to name has to say so explicitly. -/
noncomputable def TransferCap.fromSlot (cap : Capability) (src : SlotRef) : TransferCap :=
  { cap := cap, srcSlot := src }

/-- WS-E4/M-02: Structured IPC message payload for endpoint transfers.

Models seL4 message registers plus the sender badge and grant right.
WS-H12d/A-09: Registers are a bounded `Array` matching seL4's
`seL4_MsgMaxLength` (120); the bound is enforced at IPC send boundaries.

**A message holds no capabilities.**  As in seL4, the extra capabilities a
sender names are looked up in its CSpace at the rendezvous (`lookupExtraCaps`,
here `resolveExtraCaps`) and installed in the same step from a transient array
(`ipcUnwrapCaps`), so no resolved capability can be parked in a thread's
`pendingMessage`: the type has nowhere to put one. -/
structure IpcMessage where
  /-- S4-D: Changed from `Array Nat` to `Array RegValue` for type consistency
      with the machine register model. All register values in IPC messages
      are now typed, matching the `RegValue` wrapper used throughout the
      register decode and context-switch infrastructure. -/
  registers : Array SeLe4n.RegValue
  badge : Option SeLe4n.Badge := none
  /-- **The `seL4_MessageInfo_t` label this message is delivered under.**

      It exists because a fault message is a `seL4_Fault_tag` plus words: a VM
      fault and a user exception differ only in their label, so a handler
      reading a label-`0` frame could tell neither apart — nor either from a
      successful receive, `0` being the WS-RA success label too.  The model
      discards a message's label at decode time and `returnMessageInfo`
      synthesized `0` at delivery, so before RR4 there was no channel from a
      transition that *knows* the label to the receiver that needs it.  This
      field is that channel: `Architecture.encodeFault` sets it to
      `Architecture.faultLabel`, and `returnMessageInfo` carries it into the
      handler's return frame.

      **Set by kernel-originated messages only, and that is a security
      property, not an omission.**  The user syscall arms leave it at the
      default, so a thread holding a send capability to a fault-handler
      endpoint cannot mint a message bearing a `seL4_Fault_tag` — a forgery
      channel seL4 closes only by convention ("do not hand out send caps to a
      fault endpoint").  Restoring seL4's sender-side label pass-through
      therefore needs its own authority story (a badge or endpoint distinction
      that separates kernel-originated fault deliveries from user sends) and is
      registered debt rather than folded in here (`docs/REGISTERED_DEBT.md`
      table A, "A user send's `MessageInfo` label is discarded at delivery",
      owned by WS-CB) — wiring it silently
      would open the channel this default keeps shut.

      Bounded by `MessageInfo.maxLabel` on every path that sets it: the fault
      encoder emits `seL4_Fault_tag` constants
      (`Architecture.encodeFault_messageInfo_wellFormed`).
      `returnMessageInfo` additionally clamps, so even an out-of-range label
      cannot produce a malformed return word. -/
  label : Nat := 0
  deriving Repr, DecidableEq

namespace IpcMessage

def empty : IpcMessage := { registers := (#[] : Array SeLe4n.RegValue) }

/-- WS-H12d/A-09: Predicate asserting that a message's payload respects
seL4 message-register bound. -/
def bounded (msg : IpcMessage) : Prop :=
  msg.registers.size ≤ maxMessageRegisters

/-- WS-H12d/A-09: Decidable bounds check for runtime enforcement at IPC
send boundaries. Returns `true` iff the message satisfies payload bounds. -/
def checkBounds (msg : IpcMessage) : Bool :=
  msg.registers.size ≤ maxMessageRegisters

theorem empty_bounded : IpcMessage.empty.bounded := by
  unfold bounded empty maxMessageRegisters
  simp [Array.size]

theorem checkBounds_iff_bounded (msg : IpcMessage) :
    msg.checkBounds = true ↔ msg.bounded := by
  unfold checkBounds bounded maxMessageRegisters
  simp

end IpcMessage

/-- M-D01: **what the transfer did with one extra capability** — seL4's
`transferCaps` either unwraps a capability to the endpoint the message was sent
on (only its badge is delivered, in the receiver's IPC buffer) or installs a
derivation of it in the receiver's receive slot.  The transfer stops at the
first capability it can do neither with, so the results are the capabilities it
processed, in order. -/
inductive CapTransferResult where
  /-- Installed in the receive slot: the CNode and slot it was installed at. -/
  | installed (cnode : SeLe4n.ObjId) (slot : SeLe4n.Slot)
  /-- A capability to the endpoint the message was sent on: its badge was
  written to the receiver's `caps_or_badges` word, and no capability was
  installed (seL4's `setExtraBadge` and `capsUnwrapped`). -/
  | unwrapped (badge : SeLe4n.Badge)

/-- M-D01: the capabilities a transfer processed, one entry each, in order. -/
structure CapTransferSummary where
  results : Array CapTransferResult := #[]

namespace CapTransferSummary

/-- One processed capability's contribution to the report: the count, and the
unwrapped bit at its index. -/
noncomputable def capInfoStep : Nat × Nat → CapTransferResult → Nat × Nat
  | (n, m), .installed _ _ => (n + 1, m)
  | (n, m), .unwrapped _ => (n + 1, m + 2 ^ n)

/-- **The transfer's report, as the receiver's `MessageInfo` carries it**
(seL4's `transferCaps` answer): the number of extra capabilities processed
(`extraCaps`, the low two bits) and which of them were unwrapped
(`capsUnwrapped`, the next three).  Never the sender's requested count: a
transfer that stops at its first capability reports none. -/
noncomputable def capInfo (s : CapTransferSummary) : Nat :=
  let p := s.results.foldl capInfoStep (0, 0)
  p.1 + 4 * p.2

@[simp] theorem capInfo_empty : capInfo { results := #[] } = 0 := rfl

end CapTransferSummary

/-- WS-Z Z6-H: Result of a timeout-aware IPC operation.
Distinguishes successful message delivery from budget-driven timeout.
Used by `timeoutAwareReceive` and related timeout-aware IPC wrappers. -/
inductive IpcTimeoutResult where
  /-- IPC completed successfully with a delivered message. -/
  | completed (msg : IpcMessage)
  /-- The thread's SchedContext budget expired while blocked — IPC timed out.
      The thread has been unblocked, removed from the endpoint queue, and
      re-enqueued in the RunQueue with a timeout error code. -/
  | timedOut
  deriving Repr, DecidableEq

/-- Per-thread IPC scheduler-visible status.

WS-E3/H-09: Endpoint-local blocking states for deterministic handshake.
WS-E4/M-12: Added `blockedOnReply` for bidirectional IPC (sender waiting for reply).
WS-H1/C-01: Added `blockedOnCall` — a Call sender blocked on the send queue carries
  this state (distinct from `blockedOnSend`) so that upon dequeue the sender
  transitions to `blockedOnReply`, not `.ready`.
WS-H1/M-02: `blockedOnReply` now carries an optional `replyTarget` recording which
  server thread is authorized to reply, preventing confused-deputy attacks. -/
inductive ThreadIpcState where
  | ready
  | blockedOnSend (endpoint : SeLe4n.ObjId)
  | blockedOnReceive (endpoint : SeLe4n.ObjId)
  | blockedOnNotification (notification : SeLe4n.ObjId)
  | blockedOnReply (endpoint : SeLe4n.ObjId) (replyTarget : Option SeLe4n.ThreadId := none)
  | blockedOnCall (endpoint : SeLe4n.ObjId)
  deriving Repr, DecidableEq

namespace ThreadIpcState

/-- Equality of two IPC states as a test of their tags and words, inline, so
that a comparison with a constant state (`tcb.ipcState = .ready`) compiles to a
test of the stored words and builds no state view (`decEqInline`). -/
@[inline] def beqW : ThreadIpcState → ThreadIpcState → Bool
  | .ready, .ready => true
  | .blockedOnSend x, .blockedOnSend y => decide (x = y)
  | .blockedOnReceive x, .blockedOnReceive y => decide (x = y)
  | .blockedOnNotification x, .blockedOnNotification y => decide (x = y)
  | .blockedOnReply x r, .blockedOnReply y s => decide (x = y) && decide (r = s)
  | .blockedOnCall x, .blockedOnCall y => decide (x = y)
  | _, _ => false

theorem beqW_iff (a b : ThreadIpcState) : beqW a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqW]

/-- The derived equality decided by `beqW`, inline (`instDecidableEq_eq_inline`). -/
@[inline] def decEqInline (a b : ThreadIpcState) : Decidable (a = b) :=
  if h : beqW a b = true then isTrue ((beqW_iff a b).mp h)
  else isFalse (fun e => h ((beqW_iff a b).mpr e))

@[csimp] theorem instDecidableEq_eq_inline :
    @instDecidableEqThreadIpcState = @decEqInline := by
  funext a b; exact Subsingleton.elim _ _

/-! WS-ZA ZA4.7: a thread's IPC state as three scalar words, the form the TCB
stores it in (`TCB.ipcObjectCode`, `TCB.ipcStateCode`, `TCB.ipcReplierCode`),
as seL4's `thread_state` holds a state type, a blocking object and a reply
target apart: a constructor with a payload is a heap cell, so a store of
`.blockedOnReceive ep` or `.blockedOnReply ep (some r)` allocated on every IPC
that blocks.  The state word is a tag (`0` ready, `1` receive, `2`
notification, `3` call, `4` send, `5` reply with no target, `6` reply with a
target, so a thread waits on a reply exactly when its tag is at least `5`); the
object word is the object's id; the replier word is the reply target's id under
tag `6`.  Marking a thread ready writes the tag alone, as seL4's
`setThreadState` writes the state type alone.  Every state reads
back from its words (`ofCodes_codesOr`), and a tag past `6` reads as a reply with
a target, so every triple of words is some state.  Words a state does not read
(the object word of `ready`, the replier word below tag `6`) are not
compared: `codesAre` decides which state a triple stands for. -/

/-- The object word of the state's code. -/
@[inline] def objectCode : ThreadIpcState → UInt64
  | .ready => 0
  | .blockedOnSend e => e.word
  | .blockedOnReceive e => e.word
  | .blockedOnNotification n => n.word
  | .blockedOnReply e _ => e.word
  | .blockedOnCall e => e.word

/-- The state word (tag) of the state's code. -/
@[inline] def stateCode : ThreadIpcState → UInt64
  | .ready => 0
  | .blockedOnSend _ => 4
  | .blockedOnReceive _ => 1
  | .blockedOnNotification _ => 2
  | .blockedOnReply _ none => 5
  | .blockedOnReply _ (some _) => 6
  | .blockedOnCall _ => 3

/-- The replier word of the state's code: the reply target's id, and `0`
for every other state. -/
@[inline] def replierCode : ThreadIpcState → UInt64
  | .blockedOnReply _ (some t) => t.word
  | _ => 0

/-- The object word `TCB.setIpcState` writes: the state's, except that `.ready`,
whose tag reads no object word, keeps the word `k` already held (seL4's
`setThreadState` writes the state type alone). -/
@[inline] def objectCodeOr : ThreadIpcState → UInt64 → UInt64
  | .ready, k => k
  | s, _ => s.objectCode

/-- The replier word `TCB.setIpcState` writes: the reply target's id for a
reply with a target, and the word `k` already held otherwise (no other tag
reads it). -/
@[inline] def replierCodeOr : ThreadIpcState → UInt64 → UInt64
  | .blockedOnReply _ (some t), _ => t.word
  | _, k => k

/-- The state three codes stand for. -/
@[inline] def ofCodes (obj state replier : UInt64) : ThreadIpcState :=
  if state = 0 then .ready
  else if state = 1 then .blockedOnReceive ⟨obj⟩
  else if state = 2 then .blockedOnNotification ⟨obj⟩
  else if state = 3 then .blockedOnCall ⟨obj⟩
  else if state = 4 then .blockedOnSend ⟨obj⟩
  else if state = 5 then .blockedOnReply ⟨obj⟩ none
  else .blockedOnReply ⟨obj⟩ (some ⟨replier⟩)

/-- The words `TCB.setIpcState` writes stand for the state it sets, whatever
words the record held. -/
@[simp] theorem ofCodes_codesOr (s : ThreadIpcState) (k r : UInt64) :
    ofCodes (s.objectCodeOr k) s.stateCode (s.replierCodeOr r) = s := by
  rcases s with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | (rename_i r; cases r <;> rfl)

/-- A tag that is none of `0` to `4` is a reply tag: at least `5`. -/
theorem five_le_of_ne {c : UInt64} (h0 : ¬c = 0) (h1 : ¬c = 1) (h2 : ¬c = 2) (h3 : ¬c = 3)
    (h4 : ¬c = 4) : 5 ≤ c := by
  have n0 : c.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simp [e]))
  have n1 : c.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp (by simp [e]))
  have n2 : c.toNat ≠ 2 := fun e => h2 (UInt64.toNat_inj.mp (by simp [e]))
  have n3 : c.toNat ≠ 3 := fun e => h3 (UInt64.toNat_inj.mp (by simp [e]))
  have n4 : c.toNat ≠ 4 := fun e => h4 (UInt64.toNat_inj.mp (by simp [e]))
  exact UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)

/-- A tag of at least `5` reads as reply-blocked: the tags below `5` are the
other states. -/
theorem ofCodes_of_five_le {obj c replier : UInt64} (h : 5 ≤ c) :
    ∃ ep rt, ofCodes obj c replier = .blockedOnReply ep rt := by
  have hn := UInt64.le_iff_toNat_le.mp h
  simp only [UInt64.reduceToNat] at hn
  have ne : ∀ k : UInt64, k.toNat < 5 → c ≠ k := fun k hk e => by subst e; omega
  unfold ofCodes
  rw [if_neg (ne 0 (by decide)), if_neg (ne 1 (by decide)), if_neg (ne 2 (by decide)),
    if_neg (ne 3 (by decide)), if_neg (ne 4 (by decide))]
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A reply-blocked reading that names a replier has a tag of at least `6`,
and the replier is the third word. -/
theorem six_le_of_ofCodes_eq_some {obj c r : UInt64} {ep : SeLe4n.ObjId} {srv : SeLe4n.ThreadId}
    (h : ofCodes obj c r = .blockedOnReply ep (some srv)) : 6 ≤ c ∧ r = srv.word := by
  unfold ofCodes at h
  by_cases h0 : c = 0; · simp [h0] at h
  by_cases h1 : c = 1; · simp [h1] at h
  by_cases h2 : c = 2; · simp [h2] at h
  by_cases h3 : c = 3; · simp [h3] at h
  by_cases h4 : c = 4; · simp [h4] at h
  by_cases h5 : c = 5; · simp [h5] at h
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5] at h
  simp only [blockedOnReply.injEq, Option.some.injEq] at h
  refine ⟨?_, by rw [← h.2]⟩
  have n5 := UInt64.le_iff_toNat_le.mp (five_le_of_ne h0 h1 h2 h3 h4)
  have e5 : c.toNat ≠ 5 := fun e => h5 (UInt64.toNat_inj.mp (by simp [e]))
  simp only [UInt64.reduceToNat] at n5
  exact UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)

@[simp] theorem ofCodes_zero (obj replier : UInt64) : ofCodes obj 0 replier = .ready := rfl

/-- **Whether three codes stand for `s`**: the tag is `s`'s, and so is every
word the tag reads. -/
@[inline] def codesAre (obj state replier : UInt64) : ThreadIpcState → Bool
  | .ready => state == 0
  | .blockedOnReceive e => state == 1 && obj == e.word
  | .blockedOnNotification e => state == 2 && obj == e.word
  | .blockedOnCall e => state == 3 && obj == e.word
  | .blockedOnReply e none => state == 5 && obj == e.word
  | .blockedOnSend e => state == 4 && obj == e.word
  | .blockedOnReply e (some t) =>
      !(state == 0) && !(state == 1) && !(state == 2) && !(state == 3) && !(state == 4)
        && !(state == 5) && obj == e.word && replier == t.word

/-- Three codes stand for `s` exactly when `codesAre` says so. -/
theorem ofCodes_eq_iff (obj state replier : UInt64) (s : ThreadIpcState) :
    ofCodes obj state replier = s ↔ codesAre obj state replier s = true := by
  unfold ofCodes
  rcases s with _ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩, _ | ⟨⟨t⟩⟩⟩ | ⟨⟨e⟩⟩
  all_goals
    by_cases h0 : state = 0 <;> by_cases h1 : state = 1 <;> by_cases h2 : state = 2 <;>
      by_cases h3 : state = 3 <;> by_cases h4 : state = 4 <;> by_cases h5 : state = 5 <;>
      simp_all [codesAre]

/-- Deciding which state three codes stand for compares the words its tag
reads, so a test of a thread's state (`decide (tcb.ipcState = .ready)`) builds
no constructor cell.  Inlined, so the state it is compared with is never built
either: its words are read off the constructor where the test is written. -/
@[inline] instance (priority := high) decEqOfCodes (obj state replier : UInt64)
    (s : ThreadIpcState) : Decidable (ofCodes obj state replier = s) :=
  decidable_of_iff (codesAre obj state replier s = true) (ofCodes_eq_iff obj state replier s).symm

end ThreadIpcState

/-- V8-G1: Explicit thread lifecycle state.
Previously, thread state was inferred from queue membership and `ThreadIpcState`.
This enum makes the state machine explicit, improving debuggability and
enabling the `threadState_consistent` invariant predicate.

The 9 states correspond to the seL4 thread model:
- `Running`: Currently dispatched (is `scheduler.current`)
- `Ready`: In the run queue, eligible for scheduling
- `BlockedSend`: Blocked on endpoint send queue
- `BlockedRecv`: Blocked on endpoint receive queue
- `BlockedCall`: Blocked on endpoint call (send then wait for reply)
- `BlockedReply`: Blocked waiting for a reply after ReplyRecv (server-side)
- `BlockedNotif`: Blocked waiting for notification
- `Inactive`: Freshly created or cleaned up, not yet scheduled
- `Restart`: runnable, and re-running the system call it was blocked in — seL4's
  `ThreadState_Restart` (WS-SX SX4).  A cancelled IPC (`cancelAllIPC`,
  `cancelAllSignals`) and a resume (seL4's `restart`) set it; the thread's saved
  program counter is its restart PC (`TCB.restartPc`), so the activation that
  makes it run (`activateThread`'s `Restart` arm, `setNextPC(getRestartPC)`)
  resumes it at the `SVC` it was blocked in. -/
inductive ThreadState where
  | Running
  | Ready
  | BlockedSend
  | BlockedRecv
  | BlockedCall
  | BlockedReply
  | BlockedNotif
  | Inactive
  | Restart
  deriving Repr, DecidableEq, Inhabited

/-- Thread Control Block.

M-03/WS-E6: `deadline` field for EDF tie-breaking. Default 0 = no deadline.
M-04/WS-E6: `timeSlice` field for preemption. Default 5 ticks per quantum.
V8-G1: `threadState` field for explicit lifecycle state machine. -/
inductive QueuePPrev where
  | endpointHead
  | tcbNext (tid : SeLe4n.ThreadId)
  deriving Repr, DecidableEq

/-- Which of the three back-pointer shapes a thread carries.  The thread a
`tcbNext` back-pointer names is a separate word (`TCB.queuePPrevThread`), so
reading or writing a back-pointer takes no arithmetic: the tag is a byte and
the thread is the id itself. -/
inductive QueuePPrevTag where
  | detached
  | endpointHead
  | tcbNext
  deriving Repr, DecidableEq

namespace QueuePPrev

/-- The tag an optional back-pointer is stored under. -/
@[inline] def tagOf : Option QueuePPrev → QueuePPrevTag
  | none => .detached
  | some .endpointHead => .endpointHead
  | some (.tcbNext _) => .tcbNext

/-- The thread word an optional back-pointer is stored with: the thread a
`tcbNext` names, and otherwise the word already there (`old`), which no read
of a `detached` or `endpointHead` back-pointer looks at. -/
@[inline] def threadOf (o : Option QueuePPrev) (old : UInt64) : UInt64 :=
  match o with
  | some (.tcbNext t) => t.word
  | _ => old

/-- The optional back-pointer a tag and a thread word stand for. -/
@[inline] def ofTag : QueuePPrevTag → UInt64 → Option QueuePPrev
  | .detached, _ => none
  | .endpointHead, _ => some .endpointHead
  | .tcbNext, n => some (.tcbNext ⟨n⟩)

@[simp] theorem ofTag_tagOf (o : Option QueuePPrev) (old : UInt64) :
    ofTag (tagOf o) (threadOf o old) = o := by
  rcases o with _ | _ | _ <;> rfl

@[simp] theorem tagOf_ofTag (g : QueuePPrevTag) (n : UInt64) : tagOf (ofTag g n) = g := by
  cases g <;> rfl

@[simp] theorem threadOf_ofTag (g : QueuePPrevTag) (n : UInt64) : threadOf (ofTag g n) n = n := by
  cases g <;> rfl

@[simp] theorem ofTag_detached (n : UInt64) : ofTag .detached n = none := rfl

@[simp] theorem tagOf_none : tagOf none = .detached := rfl

@[simp] theorem threadOf_none (old : UInt64) : threadOf none old = old := rfl

@[simp] theorem ofTag_eq_none_iff (g : QueuePPrevTag) (n : UInt64) :
    ofTag g n = none ↔ g = .detached := by
  cases g <;> simp [ofTag]

end QueuePPrev

/-- WS-ZA ZA5.3 part 4: the words of derivation links one slot holds (parent,
first child, next sibling, previous sibling; a CNode word and a slot word each). -/
def slotLinkWords : Nat := 8

