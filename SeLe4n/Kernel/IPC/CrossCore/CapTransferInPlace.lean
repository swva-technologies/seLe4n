-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.IPC.CrossCore.TransferCommute

/-!
# seL4's `transferCaps`, in place

The specification's transfer (`receiveTransferCaps`) resolves the sender's
extra capability addresses into an array, collects the capabilities they name,
reads the receiver's side into an option of a pair, and runs the loop
(`ipcUnwrapCapsLoop`) over the array, pushing each result into a summary.
Every one of those is a heap cell.  The transfer here runs the same steps on
words: each address is read and resolved in place (`extraCapRefK`), the
capabilities are read from their slots once, before any write, as the
specification reads them, and held as the slots' own records; the receive slot
is read in place (`receiveSlotK`); and the loop (`capStepsApply`) writes each
badge and the one install straight into the state, its report
(`capStepsInfo`) counted in two numbers.

Every decision the loop makes reads the objects alone, and the badge writes
before the install keep them, so the report is read off the state the
transfer starts from (`capStepsInfo_eq`) and the arm computes it before the
writes, which then consume the state they are handed.  The whole is the
specification's transfer (`capTransferK_eq`).
-/

-- Every definition here is inlined into the kernel arms that run it, so none
-- extracts boot-time constants into the kernel image.
set_option compiler.extract_closed false

namespace SeLe4n.Kernel

open SeLe4n.Model
open SeLe4n.Kernel.Architecture.IpcBufferRead

/-! ### A thread's buffer and root slots as words

A transfer reads two of a thread's space slots after it has written the thread,
so they enter it as words: the buffer slot's frame and rights, and the root
slot's CNode, guard and guard size.  A slot naming no object enters as an empty
rights set, or as a guard wider than any address (`TCB.rootGuardSize`), which the
reads refuse as they refuse the slot itself. -/

/-- The object the thread's buffer slot names. -/
@[inline] def _root_.SeLe4n.Model.TCB.bufferFrame (t : TCB) : SeLe4n.ObjId :=
  match t.ipcBufferCap with
  | some cap => ⟨cap.targetWord.toUInt32⟩
  | none => ⟨0⟩

/-- The rights the thread's buffer slot holds to that object; none for a slot
that names no object. -/
@[inline] def _root_.SeLe4n.Model.TCB.bufferRights (t : TCB) : AccessRightSet :=
  match t.ipcBufferCap with
  | some cap => if cap.targetTag = 0 then cap.rights else .empty
  | none => .empty

/-- The CNode the thread's CSpace root slot names. -/
@[inline] def _root_.SeLe4n.Model.TCB.rootNode (t : TCB) : SeLe4n.ObjId :=
  match t.cspaceRootCap with
  | some cap => ⟨cap.targetWord.toUInt32⟩
  | none => ⟨0⟩

/-- The guard of the thread's CSpace root capability. -/
@[inline] def _root_.SeLe4n.Model.TCB.rootGuard (t : TCB) : UInt64 :=
  match t.cspaceRootCap with
  | some cap => cap.cnodeGuard
  | none => 0

/-- The guard size of the thread's CSpace root capability, or 255, wider than
any address, for a slot that names no object. -/
@[inline] def _root_.SeLe4n.Model.TCB.rootGuardSize (t : TCB) : UInt8 :=
  match t.cspaceRootCap with
  | some cap => if cap.targetTag = 0 then cap.cnodeGuardSize else 255
  | none => 255

/-- The buffer slot two words stand for. -/
@[inline] def bufferCellOf (bf : SeLe4n.ObjId) (br : AccessRightSet) : Option Capability :=
  some (Capability.of (.object bf) br)

/-- The CSpace root slot three words stand for. -/
@[inline] def rootCellOf (node : SeLe4n.ObjId) (guard : UInt64) (gsz : UInt8) :
    Option Capability :=
  some ((Capability.of (.object node) .empty).withCNodeGuard guard gsz)

/-! ### Any CSpace root as four words

A receive and a reply-receive resolve an address at a root they read before a
write, so the root is held as words: whether it names an object, the CNode, the
guard and the guard size.  A root that names none fails every address as an
empty slot does, with `.invalidRoot`. -/

/-- Whether a CSpace root slot names an object. -/
@[inline] def rootHeldOf (r : Option Capability) : Bool :=
  match r with
  | some cap => cap.targetTag == 0
  | none => false

/-- The CNode a CSpace root slot names. -/
@[inline] def rootNodeOf (r : Option Capability) : SeLe4n.ObjId :=
  match r with
  | some cap => ⟨cap.targetWord.toUInt32⟩
  | none => ⟨0⟩

/-- The guard of a CSpace root slot. -/
@[inline] def rootGuardOf (r : Option Capability) : UInt64 :=
  match r with
  | some cap => cap.cnodeGuard
  | none => 0

/-- The guard size of a CSpace root slot. -/
@[inline] def rootGuardSizeOf (r : Option Capability) : UInt8 :=
  match r with
  | some cap => cap.cnodeGuardSize
  | none => 0

/-- The CSpace root four words stand for. -/
@[inline] def rootOfWords (held : Bool) (node : SeLe4n.ObjId) (guard : UInt64) (gsz : UInt8) :
    Option Capability :=
  if held then some ((Capability.of (.object node) .empty).withCNodeGuard guard gsz) else none

/-- **An address resolves at the root's words as at the root**, its failure
included. -/
theorem lookupSlotFrom_rootOfWords (st : SystemState) (r : Option Capability) (a : SeLe4n.CPtr) :
    (match rootOfWords (rootHeldOf r) (rootNodeOf r) (rootGuardOf r) (rootGuardSizeOf r) with
      | none => Except.error LookupFault.invalidRoot
      | some root => lookupSlotFrom root a st) =
      match r with
      | none => .error .invalidRoot
      | some root => lookupSlotFrom root a st := by
  unfold rootOfWords rootHeldOf rootNodeOf rootGuardOf rootGuardSizeOf
  cases r with
  | none => rfl
  | some cap =>
    by_cases h : cap.targetTag = 0
    · simp only [h, BEq.rfl, ↓reduceIte]
      unfold lookupSlotFrom
      rw [resolveAddressBits.eq_def cap, resolveAddressBits, target_of_targetTag_zero h]
      simp only [Capability.withCNodeGuard_target, Capability.of_target,
        Capability.withCNodeGuard_cnodeGuard, Capability.withCNodeGuard_cnodeGuardSize] <;> rfl
    · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
      unfold lookupSlotFrom
      rw [resolveAddressBits]
      cases hT : cap.target with
      | object id => exact absurd hT (target_ne_object h id)
      | _ => rfl

/-- **The buffer is found from the slot's words as from the slot.** -/
theorem bufferFrameBase?_bufferCellOf (st : SystemState) (w : Bool) (t : TCB)
    (buf : SeLe4n.VAddr) :
    bufferFrameBase? st w (bufferCellOf t.bufferFrame t.bufferRights) buf =
      bufferFrameBase? st w t.ipcBufferCap buf := by
  unfold bufferFrameBase? bufferCellOf TCB.bufferFrame TCB.bufferRights
  simp only [Capability.of_target, Capability.of_rights]
  have hE : ∀ r : AccessRight, AccessRightSet.empty.mem r = false := by intro r; cases r <;> decide
  cases t.ipcBufferCap with
  | none => simp only [hE, Bool.and_false]; split <;> rfl
  | some cap =>
    by_cases h : cap.targetTag = 0
    · simp only [target_of_targetTag_zero h, h, ↓reduceIte]
    · simp only [h, hE, Bool.and_false, ↓reduceIte]
      cases hT : cap.target with
      | object id => exact absurd hT (target_ne_object h id)
      | _ => simp only []; split <;> rfl

/-- **An address resolves from the root's words as from the slot**, where every
failure is answered alike. -/
theorem lookupSlotFrom_rootCellOf (st : SystemState) (t : TCB) (a : SeLe4n.CPtr) :
    (match rootCellOf t.rootNode t.rootGuard t.rootGuardSize with
      | none => none
      | some root => (lookupSlotFrom root a st).toOption) =
      match t.cspaceRootCap with
      | none => none
      | some root => (lookupSlotFrom root a st).toOption := by
  have hW : ∀ (node : SeLe4n.ObjId) (g : UInt64),
      (lookupSlotFrom ((Capability.of (.object node) .empty).withCNodeGuard g 255) a st).toOption =
        none := by
    intro node g
    unfold lookupSlotFrom
    rw [resolveAddressBits]
    simp only [Capability.withCNodeGuard_target, Capability.of_target,
        Capability.withCNodeGuard_cnodeGuard, Capability.withCNodeGuard_cnodeGuardSize]
    cases st.getCNode? node with
    | none => rfl
    | some cn =>
      simp only [show (255 : UInt8).toNat > 64 by decide, true_or, ↓reduceIte]
      rfl
  unfold rootCellOf TCB.rootNode TCB.rootGuard TCB.rootGuardSize
  cases t.cspaceRootCap with
  | none => exact hW _ _
  | some cap =>
    simp only
    by_cases h : cap.targetTag = 0
    · rw [ite_eq_left h]
      unfold lookupSlotFrom
      rw [resolveAddressBits.eq_def cap, resolveAddressBits, target_of_targetTag_zero h]
      simp only [Capability.withCNodeGuard_target, Capability.of_target,
        Capability.withCNodeGuard_cnodeGuard, Capability.withCNodeGuard_cnodeGuardSize] <;> rfl
    · rw [ite_eq_right h, hW]
      unfold lookupSlotFrom
      rw [resolveAddressBits]
      cases hT : cap.target with
      | object id => exact absurd hT (target_ne_object h id)
      | _ => simp only []; rfl

/-! ### Reading the request and the receive slot in place

A thread enters the transfer as three words read before the rendezvous: its
VSpace root and buffer address, which its buffer reads read, and its CSpace
root.  No thread record is held across the writes, so each write finds the
record it rewrites unshared.
-/

/-- Word `idx` of the buffer of the thread whose buffer slot holds `cell` and
whose buffer is at `buf`: `lookupIPCBuffer` on those two words, then the word's
address in the frame (`ipcBufferWordPAddrIn?`, `bufferWordPAddrOf?_eq`). -/
@[inline] def bufferWordPAddrOf? (st : SystemState) (cell : Option Capability) (buf : SeLe4n.VAddr)
    (idx : Nat) (isReceiver : Bool) : Option SeLe4n.PAddr :=
  ipcBufferWordPAddrIn? (bufferFrameBase? st isReceiver cell buf) idx

theorem bufferWordPAddrOf?_eq (st : SystemState) (tcb : TCB) (idx : Nat) (w : Bool) :
    ipcBufferWordPAddrIn? (lookupIPCBuffer w st tcb) idx =
      bufferWordPAddrOf? st tcb.ipcBufferCap tcb.ipcBuffer idx w :=
  rfl

/-- `receiverBufferWord?` of a thread named by its two buffer words. -/
@[inline] def bufferWordOf? (st : SystemState) (cell : Option Capability) (buf : SeLe4n.VAddr)
    (idx : Nat) : Option UInt64 :=
  (bufferWordPAddrOf? st cell buf idx true).map (userWordAt st.machine)

/-- `receiverHasBuffer` of a thread named by its two buffer words. -/
@[inline] def hasBufferOf (st : SystemState) (cell : Option Capability) (buf : SeLe4n.VAddr) : Bool :=
  (bufferWordPAddrOf? st cell buf 0 true).isSome

/-- `recordUnwrappedBadge` of a receiver named by its two buffer words. -/
@[inline] def recordBadgeOf (st : SystemState) (cell : Option Capability) (buf : SeLe4n.VAddr)
    (i : Nat) (badge : SeLe4n.Badge) : SystemState :=
  match bufferWordPAddrOf? st cell buf (ipcBufferCapsOrBadgesWord i) true with
  | some pa => Architecture.recordPhysicalWrites st [.storeUserWord pa badge.word]
  | none => st

/-- `recordBadgeOf` as compiled: the word's index and address on machine words. -/
@[inline] def recordBadgeOfImpl (st : SystemState) (cell : Option Capability) (buf : SeLe4n.VAddr)
    (i : Nat) (badge : SeLe4n.Badge) : SystemState :=
  match capsWordPAddrIn? (bufferFrameBase? st true cell buf) i with
  | some pa => Architecture.recordPhysicalWrites st [.storeUserWord pa badge.word]
  | none => st

@[csimp] theorem recordBadgeOf_eq_impl : @recordBadgeOf = @recordBadgeOfImpl := by
  funext st cell buf i badge
  unfold recordBadgeOf recordBadgeOfImpl bufferWordPAddrOf?
  rw [capsWordPAddrIn?_eq]

theorem recordUnwrappedBadge_eq_of (st : SystemState) (tcb : TCB) (i : Nat) (b : SeLe4n.Badge) :
    recordUnwrappedBadge st tcb i b = recordBadgeOf st tcb.ipcBufferCap tcb.ipcBuffer i b := rfl

theorem recordUnwrappedBadge_eq_words (st : SystemState) (tcb : TCB) (i : Nat) (b : SeLe4n.Badge) :
    recordUnwrappedBadge st tcb i b =
      recordBadgeOf st (bufferCellOf tcb.bufferFrame tcb.bufferRights) tcb.ipcBuffer i b := by
  rw [recordUnwrappedBadge_eq_of]
  unfold recordBadgeOf bufferWordPAddrOf?
  rw [bufferFrameBase?_bufferCellOf]

/-- **The sender's extra capability address `i`, read in place**:
`senderExtraCapAddr?` with its answer handed to a continuation. -/
@[inline] def senderCapAddrK {α : Type} (st : SystemState) (sv : Option Capability) (sb : SeLe4n.VAddr)
    (i : Nat) (kNone : Unit → α) (k : SeLe4n.CPtr → α) : α :=
  match bufferWordPAddrOf? st sv sb (ipcBufferCapsOrBadgesWord i) false with
  | none => kNone ()
  | some pa => k (SeLe4n.CPtr.ofWord (userWordAt st.machine pa))

/-- `senderCapAddrK` as compiled: the word's index and address on machine words. -/
@[inline] def senderCapAddrKImpl {α : Type} (st : SystemState) (sv : Option Capability)
    (sb : SeLe4n.VAddr) (i : Nat) (kNone : Unit → α) (k : SeLe4n.CPtr → α) : α :=
  match capsWordPAddrIn? (bufferFrameBase? st false sv sb) i with
  | none => kNone ()
  | some pa => k (SeLe4n.CPtr.ofWord (userWordAt st.machine pa))

@[csimp] theorem senderCapAddrK_eq_impl : @senderCapAddrK = @senderCapAddrKImpl := by
  funext α st sv sb i kNone k
  unfold senderCapAddrK senderCapAddrKImpl bufferWordPAddrOf?
  rw [capsWordPAddrIn?_eq]

theorem senderCapAddrK_eq {α : Type} (st : SystemState) (stcb : TCB) (i : Nat)
    (kNone : Unit → α) (k : SeLe4n.CPtr → α) :
    senderCapAddrK st stcb.ipcBufferCap stcb.ipcBuffer i kNone k =
      match senderExtraCapAddr? st stcb i with
      | none => kNone ()
      | some a => k a := by
  unfold senderCapAddrK senderExtraCapAddr?
  rw [bufferWordPAddrOf?_eq]
  cases bufferWordPAddrOf? st stcb.ipcBufferCap stcb.ipcBuffer (ipcBufferCapsOrBadgesWord i) false <;>
    rfl

/-- **The slot the sender's extra capability address `i` names**, read and
resolved in place from the sender's CSpace root capability `root` at 64 bits
(`lookupSlotFromK`). -/
@[inline] def extraCapRefK {α : Type} (st : SystemState) (sv : Option Capability) (sb : SeLe4n.VAddr)
    (root : Capability) (i : Nat) (kFail : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α) :
    α :=
  senderCapAddrK st sv sb i kFail fun a =>
    lookupSlotFromK root a st (fun _ _ _ _ => kFail ()) k

theorem extraCapRefK_eq {α : Type} (st : SystemState) (stcb : TCB) (root : Capability)
    (i : Nat) (kFail : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α) :
    extraCapRefK st stcb.ipcBufferCap stcb.ipcBuffer root i kFail k =
      match senderExtraCapAddr? st stcb i with
      | none => kFail ()
      | some a =>
        match lookupSlotFrom root a st with
        | .error _ => kFail ()
        | .ok ref => k ref.cnode ref.slot := by
  unfold extraCapRefK
  rw [senderCapAddrK_eq]
  cases senderExtraCapAddr? st stcb i with
  | none => rfl
  | some a =>
    simp only [lookupSlotFromK_eq]
    cases lookupSlotFrom root a st <;> rfl

/-- **The receive slot a receive path names, in place** (`receivePathSlot?`),
from the receiver's CSpace root slot `croot` (`TCB.spaceCells` slot 0). -/
@[inline] def receivePathSlotK {α : Type} (st : SystemState) (croot : Option Capability)
    (cnodeWord indexWord depthWord : UInt64)
    (kNone : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α) : α :=
  match croot with
  | none => kNone ()
  | some root =>
    lookupSlotFromK root (SeLe4n.CPtr.ofWord cnodeWord) st
      (fun _ _ _ _ => kNone ())
      (fun cn sl =>
        match SystemState.lookupSlotCap st ⟨cn, sl⟩ with
        | none => kNone ()
        | some cap =>
          if depthWord == 0 || (64 : UInt64) < depthWord then kNone () else
          lookupSlotForCNodeOpInRangeK false cap (SeLe4n.CPtr.ofWord indexWord) depthWord st
            (fun _ => kNone ())
            (fun cn' sl' =>
              match SystemState.lookupSlotCap st ⟨cn', sl'⟩ with
              | none => k cn' sl'
              | some _ => kNone ()))

theorem receivePathSlotK_eq {α : Type} (st : SystemState) (tcb : TCB) (c i d : UInt64)
    (kNone : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α) :
    receivePathSlotK st tcb.cspaceRootCap c i d kNone k =
      match receivePathSlot? st tcb c i d with
      | none => kNone ()
      | some dst => k dst.cnode dst.slot := by
  unfold receivePathSlotK receivePathSlot? lookupSlot
  cases tcb.cspaceRootCap with
  | none => rfl
  | some root =>
    simp only [lookupSlotFromK_eq]
    cases lookupSlotFrom root (SeLe4n.CPtr.ofWord c) st with
    | error _ => rfl
    | ok ref =>
      simp only []
      cases SystemState.lookupSlotCap st ⟨ref.cnode, ref.slot⟩ with
      | none => rfl
      | some cap =>
        simp only []
        split
        · rfl
        next hd =>
        rw [lookupSlotForCNodeOpInRangeK_eq _ _ _ _ _ _ _ hd]
        simp only [lookupSlotForCNodeOpK_eq]
        cases lookupSlotForCNodeOp false cap (SeLe4n.CPtr.ofWord i) d.toNat st with
        | error _ => rfl
        | ok ref' =>
          simp only []
          cases SystemState.lookupSlotCap st ⟨ref'.cnode, ref'.slot⟩ <;> rfl

/-- **The receiver's receive slot, in place** (`receiveSlot?`). -/
@[inline] def receiveSlotK {α : Type} (st : SystemState) (rv : Option Capability) (rb : SeLe4n.VAddr)
    (croot : Option Capability) (kNone : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α) : α :=
  match bufferWordOf? st rv rb ipcBufferReceiveCNodeWord,
      bufferWordOf? st rv rb ipcBufferReceiveIndexWord,
      bufferWordOf? st rv rb ipcBufferReceiveDepthWord with
  | some c, some i, some d => receivePathSlotK st croot c i d kNone k
  | _, _, _ => kNone ()

theorem receiveSlotK_eq {α : Type} (st : SystemState) (tcb : TCB)
    (kNone : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α) :
    receiveSlotK st tcb.ipcBufferCap tcb.ipcBuffer tcb.cspaceRootCap kNone k =
      match receiveSlot? st tcb with
      | none => kNone ()
      | some dst => k dst.cnode dst.slot := by
  unfold receiveSlotK receiveSlot?
  have hw : ∀ idx, receiverBufferWord? st tcb idx = bufferWordOf? st tcb.ipcBufferCap tcb.ipcBuffer idx :=
    fun _ => rfl
  simp only [hw]
  cases bufferWordOf? st tcb.ipcBufferCap tcb.ipcBuffer ipcBufferReceiveCNodeWord <;>
    cases bufferWordOf? st tcb.ipcBufferCap tcb.ipcBuffer ipcBufferReceiveIndexWord <;>
    cases bufferWordOf? st tcb.ipcBufferCap tcb.ipcBuffer ipcBufferReceiveDepthWord <;>
    first | rfl | exact receivePathSlotK_eq _ _ _ _ _ _ _

/-! ### The transfer loop, in place -/

/-- One of three, by index (the third for every index past the second). -/
@[inline] def pick3 {β : Type} (i : Nat) (a b c : β) : β :=
  match i with
  | 0 => a
  | 1 => b
  | _ => c

/-- The badge an unwrapped capability delivers (`cap.badge.getD Badge.zero`). -/
@[inline] def capBadgeOrZero (cap : Capability) : SeLe4n.Badge :=
  if cap.badged then cap.badgeWord else SeLe4n.Badge.zero

theorem capBadgeOrZero_eq (cap : Capability) :
    capBadgeOrZero cap = cap.badge.getD SeLe4n.Badge.zero := by
  unfold capBadgeOrZero Capability.badge
  cases cap.badged <;> rfl

/-- **The endpoint a transfer unwraps at**: `ep` for a message sent on it
(`unw`), none for a reply, which seL4's `doReplyTransfer` sends on no endpoint.
The in-place loop takes the flag and the word, so it builds no option. -/
@[inline] def transferEndpoint? (unw : Bool) (ep : SeLe4n.ObjId) : Option SeLe4n.ObjId :=
  if unw then some ep else none

theorem capUnwrapsAt_transferEndpoint (cap : Capability) (unw : Bool) (ep : SeLe4n.ObjId) :
    capUnwrapsAt cap (transferEndpoint? unw ep) = (unw && capUnwrapsAt cap (some ep)) := by
  cases unw with
  | true => rfl
  | false =>
    show capUnwrapsAt cap none = false
    unfold capUnwrapsAt
    cases cap.target <;> rfl

/-- **seL4's `transferCapsToSlots` loop, in place**, over the capabilities the
slots `r0c`/`r0s` … `r2c`/`r2s` hold, read where each is used, as seL4 reads
`slot->cap`: from index `idx`, a capability to the endpoint unwraps (its badge to
the buffer the words `bf br rb` name) when the message was sent on one (`unw`);
any other is installed in the receive slot `(dcn, dsl)` if it is still free and
the install's checks pass, and the slot is used up; or the loop stops, as it
does past the third slot. -/
noncomputable def capStepsApply (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId) (br : AccessRightSet)
    (rb : SeLe4n.VAddr)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot) :
    (idx fuel : Nat) → (free : Bool) → SystemState → SystemState
  | _, 0, _, st => st
  | idx, fuel + 1, free, st =>
    if maxExtraCaps ≤ idx then st else
    match SystemState.lookupSlotCap st ⟨pick3 idx r0c r1c r2c, pick3 idx r0s r1s r2s⟩ with
    | none => st
    | some cap =>
      if unw && capUnwrapsAt cap (some ep) then
        capStepsApply ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl (idx + 1) fuel free
          (recordBadgeOf st (bufferCellOf bf br) rb idx (capBadgeOrZero cap))
      else if free && transferInstallAdmitted (pick3 idx r0c r1c r2c) (pick3 idx r0s r1s r2s)
          dcn dsl cap st then
        capStepsApply ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl (idx + 1) fuel false
          (transferInstallPerform (pick3 idx r0c r1c r2c) (pick3 idx r0s r1s r2s) dcn dsl cap st)
      else st

/-- **The loop's report, read off the state it starts from**: the count of the
capabilities it processes plus four times the mask of those it unwraps
(`CapTransferSummary.capInfo`), from the counts `n` and `m` so far.  The
install's checks read objects only, which the badge writes before it keep. -/
noncomputable def capStepsInfo (ep : SeLe4n.ObjId) (unw : Bool)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (st : SystemState) : (idx fuel : Nat) → (free : Bool) → (n m : Nat) → Nat
  | _, 0, _, n, m => n + 4 * m
  | idx, fuel + 1, free, n, m =>
    if maxExtraCaps ≤ idx then n + 4 * m else
    match SystemState.lookupSlotCap st ⟨pick3 idx r0c r1c r2c, pick3 idx r0s r1s r2s⟩ with
    | none => n + 4 * m
    | some cap =>
      if unw && capUnwrapsAt cap (some ep) then
        capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st (idx + 1) fuel free (n + 1)
          (m + 2 ^ n)
      else if free && transferInstallAdmitted (pick3 idx r0c r1c r2c) (pick3 idx r0s r1s r2s)
          dcn dsl cap st then
        capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st (idx + 1) fuel false (n + 1) m
      else n + 4 * m

/-- The loop's report from its first index with nothing counted yet: the
report the callers hand on (`capStepsInfo` from index 0, both counts 0). -/
noncomputable def capStepsReport (ep : SeLe4n.ObjId) (unw : Bool)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (st : SystemState) (fuel : Nat) (free : Bool) : Nat :=
  capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st 0 fuel free 0 0

/-! ### The loop as compiled: its three turns written out

The loop visits at most the three slots, so the compiled form writes each turn
out and keeps no counter: a turn's index is a literal, whether a later turn runs
is a comparison of the fuel with one, and the report is read off which turns ran
and which of them unwrapped (`reportAfter`), so neither form adds a number. -/

/-- The report once `k` capabilities are processed, the first three unwrapped
as `u0 u1 u2` say: `k` plus four times the mask, read as a literal. -/
@[inline] def reportAfter (k : Nat) (u0 u1 u2 : Bool) : Nat :=
  match k with
  | 0 => 0
  | 1 => if u0 then 5 else 1
  | 2 => if u0 then (if u1 then 14 else 6) else (if u1 then 10 else 2)
  | _ =>
    if u0 then
      if u1 then (if u2 then 31 else 15) else (if u2 then 23 else 7)
    else
      if u1 then (if u2 then 27 else 11) else (if u2 then 19 else 3)

/-- One turn of the loop at index `j`: the capability the slot holds unwraps
(the badge written), or is installed while the receive slot is free, and `k`
runs on the receive slot's freedom and the state the turn left; otherwise the
loop stops on the state it was handed. -/
@[inline] def capStepThen (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId)
    (br : AccessRightSet) (rb : SeLe4n.VAddr) (rc : SeLe4n.ObjId) (rs : SeLe4n.Slot)
    (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot) (j : Nat) (free : Bool) (st : SystemState)
    (k : Bool → SystemState → SystemState) : SystemState :=
  match SystemState.lookupSlotCap st ⟨rc, rs⟩ with
  | none => st
  | some cap =>
    if unw && capUnwrapsAt cap (some ep) then
      k free (recordBadgeOf st (bufferCellOf bf br) rb j (capBadgeOrZero cap))
    else if free && transferInstallAdmitted rc rs dcn dsl cap st then
      k false (transferInstallPerform rc rs dcn dsl cap st)
    else st

/-- The loop's last turn, at index 2, when `run` says it runs. -/
def capStepsLast (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId) (br : AccessRightSet)
    (rb : SeLe4n.VAddr) (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId)
    (dsl : SeLe4n.Slot) (run free : Bool) (st : SystemState) : SystemState :=
  if run then capStepThen ep unw bf br rb r2c r2s dcn dsl 2 free st fun _ s => s else st

/-- The loop's turns from index 1, each when its flag says it runs. -/
def capStepsMiddle (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId) (br : AccessRightSet)
    (rb : SeLe4n.VAddr) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot) (r2c : SeLe4n.ObjId)
    (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot) (run1 run2 free : Bool)
    (st : SystemState) : SystemState :=
  if run1 then
    capStepThen ep unw bf br rb r1c r1s dcn dsl 1 free st fun f s =>
      capStepsLast ep unw bf br rb r2c r2s dcn dsl run2 f s
  else st

/-- `capStepsApply` as compiled (`capStepsApply_eq_impl`): from index `idx`,
the turns the fuel reaches, none past the third. -/
def capStepsApplyImpl (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId)
    (br : AccessRightSet) (rb : SeLe4n.VAddr)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (idx fuel : Nat) (free : Bool) (st : SystemState) : SystemState :=
  match idx with
  | 0 =>
    if 1 ≤ fuel then
      capStepThen ep unw bf br rb r0c r0s dcn dsl 0 free st fun f s =>
        capStepsMiddle ep unw bf br rb r1c r1s r2c r2s dcn dsl (2 ≤ fuel) (3 ≤ fuel) f s
    else st
  | 1 => capStepsMiddle ep unw bf br rb r1c r1s r2c r2s dcn dsl (1 ≤ fuel) (2 ≤ fuel) free st
  | 2 => capStepsLast ep unw bf br rb r2c r2s dcn dsl (1 ≤ fuel) free st
  | _ => st

/-- One turn of the specification's loop is `capStepThen` of the rest. -/
theorem capStepsApply_succ (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId)
    (br : AccessRightSet) (rb : SeLe4n.VAddr)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (idx fuel : Nat) (free : Bool) (st : SystemState) (h : idx < maxExtraCaps) :
    capStepsApply ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl idx (fuel + 1) free st =
      capStepThen ep unw bf br rb (pick3 idx r0c r1c r2c) (pick3 idx r0s r1s r2s) dcn dsl
        idx free st fun f s =>
          capStepsApply ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl (idx + 1) fuel f s := by
  rw [capStepsApply, ite_eq_right (Nat.not_le.mpr h)]
  rfl

/-- The specification's loop stops past the third index. -/
theorem capStepsApply_past (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId)
    (br : AccessRightSet) (rb : SeLe4n.VAddr)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (idx fuel : Nat) (free : Bool) (st : SystemState) (h : maxExtraCaps ≤ idx) :
    capStepsApply ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl idx fuel free st = st := by
  cases fuel with
  | zero => rfl
  | succ f => rw [capStepsApply, ite_eq_left h]

theorem capStepThen_congr (ep : SeLe4n.ObjId) (unw : Bool) (bf : SeLe4n.ObjId)
    (br : AccessRightSet) (rb : SeLe4n.VAddr) (rc : SeLe4n.ObjId) (rs : SeLe4n.Slot)
    (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot) (j : Nat) (free : Bool) (st : SystemState)
    {k k' : Bool → SystemState → SystemState} (h : ∀ f s, k f s = k' f s) :
    capStepThen ep unw bf br rb rc rs dcn dsl j free st k =
      capStepThen ep unw bf br rb rc rs dcn dsl j free st k' := by
  unfold capStepThen
  simp only [h]

@[csimp] theorem capStepsApply_eq_impl : @capStepsApply = @capStepsApplyImpl := by
  funext ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl idx fuel free st
  have hLast : ∀ (f : Nat) (free : Bool) (s : SystemState),
      capStepsApply ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl 2 f free s =
        capStepsLast ep unw bf br rb r2c r2s dcn dsl (decide (1 ≤ f)) free s := by
    intro f free s
    cases f with
    | zero => rfl
    | succ f =>
      rw [capStepsApply_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
      unfold capStepsLast
      rw [ite_eq_left (by simp)]
      exact capStepThen_congr _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ =>
        capStepsApply_past _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
  have hMid : ∀ (f : Nat) (free : Bool) (s : SystemState),
      capStepsApply ep unw bf br rb r0c r0s r1c r1s r2c r2s dcn dsl 1 f free s =
        capStepsMiddle ep unw bf br rb r1c r1s r2c r2s dcn dsl (decide (1 ≤ f))
          (decide (2 ≤ f)) free s := by
    intro f free s
    cases f with
    | zero => rfl
    | succ f =>
      rw [capStepsApply_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
      unfold capStepsMiddle
      rw [ite_eq_left (by simp)]
      refine capStepThen_congr _ _ _ _ _ _ _ _ _ _ _ _ fun f' s' => (hLast f f' s').trans ?_
      have h2 : decide (2 ≤ f + 1) = decide (1 ≤ f) := by
        simp only [decide_eq_decide]; omega
      rw [h2]
  unfold capStepsApplyImpl
  match idx, fuel with
  | 0, 0 => rfl
  | 0, f + 1 =>
    rw [capStepsApply_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide), ite_eq_left (by simp)]
    refine capStepThen_congr _ _ _ _ _ _ _ _ _ _ _ _ fun f' s' => (hMid f f' s').trans ?_
    have h2 : decide (2 ≤ f + 1) = decide (1 ≤ f) := by
      simp only [decide_eq_decide]; omega
    have h3 : decide (3 ≤ f + 1) = decide (2 ≤ f) := by
      simp only [decide_eq_decide]; omega
    rw [h2, h3]
  | 1, f => exact hMid f free st
  | 2, f => exact hLast f free st
  | i + 3, f => exact capStepsApply_past _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by
      show 3 ≤ i + 3; omega)

/-- The report's last turn, at index 2, when `run` says it runs, the first two
turns having processed a capability each, unwrapping as `u0 u1` say. -/
def capReportLast (ep : SeLe4n.ObjId) (unw : Bool) (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot)
    (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot) (st : SystemState) (run free u0 u1 : Bool) : Nat :=
  if run then
    match SystemState.lookupSlotCap st ⟨r2c, r2s⟩ with
    | none => reportAfter 2 u0 u1 false
    | some c2 =>
      if (unw && capUnwrapsAt c2 (some ep)) ||
          (free && transferInstallAdmitted r2c r2s dcn dsl c2 st) then
        reportAfter 3 u0 u1 (unw && capUnwrapsAt c2 (some ep))
      else reportAfter 2 u0 u1 false
  else reportAfter 2 u0 u1 false

/-- The report's turns from index 1, each when its flag says it runs, the first
turn having processed a capability, unwrapping as `u0` says. -/
def capReportMiddle (ep : SeLe4n.ObjId) (unw : Bool) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (st : SystemState) (run1 run2 free u0 : Bool) : Nat :=
  if run1 then
    match SystemState.lookupSlotCap st ⟨r1c, r1s⟩ with
    | none => reportAfter 1 u0 false false
    | some c1 =>
      if (unw && capUnwrapsAt c1 (some ep)) ||
          (free && transferInstallAdmitted r1c r1s dcn dsl c1 st) then
        capReportLast ep unw r2c r2s dcn dsl st run2 ((unw && capUnwrapsAt c1 (some ep)) && free)
          u0 (unw && capUnwrapsAt c1 (some ep))
      else reportAfter 1 u0 false false
  else reportAfter 1 u0 false false

/-- `capStepsReport` as compiled (`capStepsReport_eq_impl`): the turns the
fuel reaches, read off the state the loop starts from, each turn's unwrap kept
as a flag and the report read off the flags (`reportAfter`). -/
def capStepsReportImpl (ep : SeLe4n.ObjId) (unw : Bool)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (st : SystemState) (fuel : Nat) (free : Bool) : Nat :=
  if 1 ≤ fuel then
    match SystemState.lookupSlotCap st ⟨r0c, r0s⟩ with
    | none => 0
    | some c0 =>
      if (unw && capUnwrapsAt c0 (some ep)) ||
          (free && transferInstallAdmitted r0c r0s dcn dsl c0 st) then
        capReportMiddle ep unw r1c r1s r2c r2s dcn dsl st (decide (2 ≤ fuel)) (decide (3 ≤ fuel))
          ((unw && capUnwrapsAt c0 (some ep)) && free) (unw && capUnwrapsAt c0 (some ep))
      else 0
  else 0

/-- One turn of the specification's report. -/
theorem capStepsInfo_succ (ep : SeLe4n.ObjId) (unw : Bool)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (st : SystemState) (idx fuel : Nat) (free : Bool) (n m : Nat) (h : idx < maxExtraCaps) :
    capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st idx (fuel + 1) free n m =
      match SystemState.lookupSlotCap st ⟨pick3 idx r0c r1c r2c, pick3 idx r0s r1s r2s⟩ with
      | none => n + 4 * m
      | some cap =>
        if unw && capUnwrapsAt cap (some ep) then
          capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st (idx + 1) fuel free (n + 1)
            (m + 2 ^ n)
        else if free && transferInstallAdmitted (pick3 idx r0c r1c r2c) (pick3 idx r0s r1s r2s)
            dcn dsl cap st then
          capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st (idx + 1) fuel false (n + 1) m
        else n + 4 * m := by
  rw [capStepsInfo, ite_eq_right (Nat.not_le.mpr h)]

theorem capStepsInfo_past (ep : SeLe4n.ObjId) (unw : Bool)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (st : SystemState) (idx fuel : Nat) (free : Bool) (n m : Nat) (h : maxExtraCaps ≤ idx) :
    capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st idx fuel free n m = n + 4 * m := by
  cases fuel with
  | zero => rfl
  | succ f => rw [capStepsInfo, ite_eq_left h]

/-- The mask two turns leave, unwrapping as `u0 u1` say. -/
noncomputable def maskOf (u0 u1 : Bool) : Nat := (if u0 then 1 else 0) + (if u1 then 2 else 0)

@[csimp] theorem capStepsReport_eq_impl : @capStepsReport = @capStepsReportImpl := by
  funext ep unw r0c r0s r1c r1s r2c r2s dcn dsl st fuel free
  have hLast : ∀ (f : Nat) (free u0 u1 : Bool),
      capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st 2 f free 2 (maskOf u0 u1) =
        capReportLast ep unw r2c r2s dcn dsl st (decide (1 ≤ f)) free u0 u1 := by
    intro f free u0 u1
    cases f with
    | zero => cases u0 <;> cases u1 <;> rfl
    | succ f =>
      rw [capStepsInfo_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
      unfold capReportLast
      rw [ite_eq_left (by simp)]
      simp only [pick3]
      split
      · cases u0 <;> cases u1 <;> rfl
      · rename_i c2 _
        cases hU : (unw && capUnwrapsAt c2 (some ep)) <;>
          cases hA : (free && transferInstallAdmitted r2c r2s dcn dsl c2 st) <;>
          simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true] <;>
          (try rw [capStepsInfo_past _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]) <;>
          cases u0 <;> cases u1 <;> rfl
  have hMid : ∀ (f : Nat) (free u0 : Bool),
      capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl st 1 f free 1 (maskOf u0 false) =
        capReportMiddle ep unw r1c r1s r2c r2s dcn dsl st (decide (1 ≤ f)) (decide (2 ≤ f))
          free u0 := by
    intro f free u0
    cases f with
    | zero => cases u0 <;> rfl
    | succ f =>
      rw [capStepsInfo_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
      unfold capReportMiddle
      rw [ite_eq_left (by simp)]
      simp only [pick3]
      have h2 : decide (2 ≤ f + 1) = decide (1 ≤ f) := by
        simp only [decide_eq_decide]; omega
      rw [h2]
      split
      · cases u0 <;> rfl
      · rename_i c1 _
        cases hU : (unw && capUnwrapsAt c1 (some ep)) <;>
          cases hA : (free && transferInstallAdmitted r1c r1s dcn dsl c1 st) <;>
          simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
            Bool.true_and, Bool.false_and]
        · cases u0 <;> rfl
        · exact (hLast f false u0 false).symm ▸ by cases u0 <;> rfl
        · exact (hLast f free u0 true).symm ▸ by cases u0 <;> rfl
        · exact (hLast f free u0 true).symm ▸ by cases u0 <;> rfl
  unfold capStepsReport capStepsReportImpl
  cases fuel with
  | zero => rfl
  | succ f =>
    rw [capStepsInfo_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide), ite_eq_left (by simp)]
    simp only [pick3]
    have h2 : decide (2 ≤ f + 1) = decide (1 ≤ f) := by
      simp only [decide_eq_decide]; omega
    have h3 : decide (3 ≤ f + 1) = decide (2 ≤ f) := by
      simp only [decide_eq_decide]; omega
    rw [h2, h3]
    split
    · rfl
    · rename_i c0 _
      cases hU : (unw && capUnwrapsAt c0 (some ep)) <;>
        cases hA : (free && transferInstallAdmitted r0c r0s dcn dsl c0 st) <;>
        simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
          Bool.true_and, Bool.false_and]
      · exact hMid f false false
      · exact hMid f free true
      · exact hMid f free true

/-! ### What the loop's slots hold after its install

The loop reads each capability from its slot as it comes to it.  Its one install
fills a slot it found empty and may rewrite its source's free index, so every
slot that held a capability holds one with the same target and badge, which are
all the loop reads once the receive slot is used up. -/

/-- Slot `r` holds a capability with the target and badge of `cap`. -/
def SlotHolds (s : SystemState) (r : SlotRef) (cap : Capability) : Prop :=
  ∃ c, SystemState.lookupSlotCap s r = some c ∧ c.target = cap.target ∧ c.badge = cap.badge

theorem SlotHolds.of_objects_eq {s s' : SystemState} {r : SlotRef} {cap : Capability}
    (h : SlotHolds s r cap) (hO : s'.objects = s.objects) : SlotHolds s' r cap := by
  unfold SlotHolds; rw [SystemState.lookupSlotCap_eq_of_objects_eq _ _ _ hO]; exact h

/-- A write of one present key that keeps a CNode a CNode, and in its slot `r`
a capability of the same target and badge, keeps what `r` holds. -/
theorem SlotHolds.mapValueAt {s : SystemState} {r : SlotRef} {cap : Capability}
    (h : SlotHolds s r cap) (k : SeLe4n.ObjId) (F : KernelObject → KernelObject)
    (hF : ∀ cn c, s.objects[k]? = some (.cnode cn) → cn.lookup r.slot = some c → k = r.cnode →
      ∃ cn' c', F (.cnode cn) = .cnode cn' ∧ cn'.lookup r.slot = some c' ∧
        c'.target = c.target ∧ c'.badge = c.badge) :
    SlotHolds { s with objects := s.objects.mapValueAt k F } r cap := by
  obtain ⟨c, hL, hT, hB⟩ := h
  obtain ⟨cn, hO, hS⟩ := SystemState.lookupSlotCap_cnode hL
  unfold SlotHolds SystemState.lookupSlotCap SystemState.lookupCNode
  simp only [ObjectStore.getElem?_mapValueAt]
  by_cases hk : k = r.cnode
  · obtain ⟨cn', c', hF', hL', hT', hB'⟩ := hF cn c (hk ▸ hO) hS hk
    rw [ite_eq_left (beq_iff_eq.mpr hk), hO]
    simp only [Option.map_some, hF']
    exact ⟨c', hL', hT'.trans hT, hB'.trans hB⟩
  · rw [ite_eq_right (fun e => hk (beq_iff_eq.mp e)), hO]
    exact ⟨c, hS, hT, hB⟩

theorem SlotHolds.setSlotLinkWords {s : SystemState} {r : SlotRef} {cap : Capability}
    (h : SlotHolds s r cap) (o : SeLe4n.ObjId) (sl : SeLe4n.Slot) (f : LinkField) (c : UInt32) (w : UInt64) :
    SlotHolds (s.setSlotLinkWords o sl f c w) r cap := by
  rw [setSlotLinkWords_eq_modifyObject _ _ _ _ _ _, SystemState.modifyObject_eq_mapValueAt _ _ _]
  exact h.mapValueAt o _ fun cn c' _ hL _ => ⟨_, c', rfl, hL, rfl, rfl⟩

theorem SlotHolds.linkAddChild {s : SystemState} {r : SlotRef} {cap : Capability}
    (h : SlotHolds s r cap) (p c : SlotRef) : SlotHolds (s.linkAddChild p c) r cap := by
  unfold SystemState.linkAddChild
  dsimp only
  split <;> (repeat apply SlotHolds.setSlotLinkWords) <;> exact h

theorem SlotHolds.storeObject_cnode {s s' : SystemState} {r : SlotRef} {cap : Capability}
    (h : SlotHolds s r cap) (k : SeLe4n.ObjId) (cn0 cn : CNode)
    (hk : s.objects[k]? = some (.cnode cn0))
    (hS : storeObject k (.cnode cn) s = .ok ((), s'))
    (hKeep : ∀ c, cn0.lookup r.slot = some c →
      ∃ c', cn.lookup r.slot = some c' ∧ c'.target = c.target ∧ c'.badge = c.badge) :
    SlotHolds s' r cap := by
  unfold storeObject at hS
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
  have := h.mapValueAt k (fun _ => .cnode cn) fun cn1 c hO hL _ => by
    rw [hk] at hO; cases hO
    obtain ⟨c', h1, h2, h3⟩ := hKeep c hL
    exact ⟨cn, c', rfl, h1, h2, h3⟩
  refine this.of_objects_eq ?_
  rw [← hS]
  exact ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hk)

theorem SlotHolds.untypedSourceSetFull {s : SystemState} {r : SlotRef} {cap : Capability}
    (h : SlotHolds s r cap) (src : CSpaceAddr) (c0 : Capability) :
    SlotHolds (untypedSourceSetFull s src c0) r cap := by
  refine untypedSourceSetFull_of (P := fun s => SlotHolds s r cap) h fun idx => ?_
  unfold setCapFreeIndex
  rcases SystemState.storeCNodeWith_cases s src.cnode (·.setFreeIndex src.slot idx)
    with ⟨cn, hk, hS⟩ | e
  · refine h.storeObject_cnode src.cnode cn _ hk hS fun c hL => ?_
    by_cases hs : src.slot = r.slot
    · refine ⟨c.withFreeIndex idx, ?_, Capability.withFreeIndex_target c idx, rfl⟩
      rw [← hs, CNode.lookup_setFreeIndex_self, hs, hL]; rfl
    · exact ⟨c, by rw [CNode.lookup_setFreeIndex_ne _ _ hs]; exact hL, rfl, rfl⟩
  · rw [e]; exact h

/-- **An admitted install keeps what every filled slot holds**, up to the free
index of its source. -/
theorem SlotHolds.transferInstallPerform {s : SystemState} {r : SlotRef} {cap : Capability}
    (h : SlotHolds s r cap) {scn : SeLe4n.ObjId} {ssl : SeLe4n.Slot} {dcn : SeLe4n.ObjId}
    {dsl : SeLe4n.Slot} {c0 : Capability}
    (hA : transferInstallAdmitted scn ssl dcn dsl c0 s = true) :
    SlotHolds (transferInstallPerform scn ssl dcn dsl c0 s) r cap := by
  have hT := ipcTransferSingleCap_of_admitted (src := ⟨scn, ssl⟩) (dst := ⟨dcn, dsl⟩) hA
  obtain ⟨_, s2, -, -, -, hIns, e⟩ := ipcTransferSingleCap_ok_cases hT
  dsimp only at e
  rw [e]
  obtain ⟨cn, hC, -, hN, hS⟩ := cspaceInsertSlot_ok_decompose _ _ _ _ hIns
  have hk := (SystemState.getCNode?_eq_some_iff _ _ _).mp hC
  obtain ⟨c1, hL1, hT1, hB1⟩ := h
  obtain ⟨cn1, hO1, hS1⟩ := SystemState.lookupSlotCap_cnode hL1
  have h2 : SlotHolds s2 r cap := by
    by_cases hc : dcn = r.cnode
    · subst hc
      rw [hk] at hO1; cases hO1
      refine SlotHolds.storeObject_cnode ⟨c1, hL1, hT1, hB1⟩ _ cn _ hk hS fun c hL => ?_
      refine ⟨c, ?_, rfl, rfl⟩
      rw [CNode.lookup_insert_ne _ _ _ _ (fun e => by rw [e, hL] at hN; cases hN)
        (CNode.slotsUnique_holds _)]
      exact hL
    · unfold storeObject at hS
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hS
      have := SlotHolds.mapValueAt ⟨c1, hL1, hT1, hB1⟩ dcn
        (fun _ => .cnode (cn.insert dsl c0.withoutMapping)) fun _ _ _ _ e => absurd e hc
      refine this.of_objects_eq ?_
      rw [← hS]
      exact ObjectStore.insert_eq_mapValueAt_of_findsKey _ (ObjectStore.findsKey_of_getElem? hk)
  exact (SlotHolds.linkAddChild (s := s2.modifyCdt _) h2 _ _).untypedSourceSetFull _ _

theorem capUnwrapsAt_congr {c c' : Capability} (h : c.target = c'.target)
    (ep : Option SeLe4n.ObjId) : capUnwrapsAt c ep = capUnwrapsAt c' ep := by
  unfold capUnwrapsAt; rw [h]

/-- The transfer's capability `j` of the three. -/
noncomputable def transferCapAt (c0 c1 c2 : Capability)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (j : Nat) : TransferCap :=
  TransferCap.fromSlot (pick3 j c0 c1 c2) ⟨pick3 j r0c r1c r2c, pick3 j r0s r1s r2s⟩

/-- The report's counts over the results so far. -/
noncomputable def capInfoCounts (acc : Array CapTransferResult) : Nat × Nat :=
  acc.foldl CapTransferSummary.capInfoStep (0, 0)

/-- `Z` is `Zs` with only its physical-write ledger written. -/
def LedgerOnly (Zs Z : SystemState) : Prop :=
  ∃ (L : SeLe4n.Kernel.Architecture.PhysicalWriteLedger) (D : Bool),
    Z = { Zs with physicalWrites := L, physicalWritesDrained := D }

theorem LedgerOnly.refl (Z : SystemState) : LedgerOnly Z Z :=
  ⟨Z.physicalWrites, Z.physicalWritesDrained, rfl⟩

theorem LedgerOnly.badge {Zs Z : SystemState} (h : LedgerOnly Zs Z) (rt : TCB) (i : Nat)
    (b : SeLe4n.Badge) : LedgerOnly Zs (recordUnwrappedBadge Z rt i b) := by
  obtain ⟨L, D, rfl⟩ := h
  unfold recordUnwrappedBadge
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨L, D, rfl⟩

theorem LedgerOnly.lookupSlotCap {Zs Z : SystemState} (h : LedgerOnly Zs Z) (r : SlotRef) :
    SystemState.lookupSlotCap Z r = SystemState.lookupSlotCap Zs r := by
  obtain ⟨L, D, rfl⟩ := h; rfl

theorem transferInstallAdmitted_ledgerOnly {Zs Z : SystemState} (h : LedgerOnly Zs Z)
    (scn : SeLe4n.ObjId) (ssl : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (cap : Capability) :
    transferInstallAdmitted scn ssl dcn dsl cap Z = transferInstallAdmitted scn ssl dcn dsl cap Zs := by
  obtain ⟨L, D, rfl⟩ := h
  rfl

/-- **The specification's loop is the loop in place**, over capabilities the
array holds at the indices the loop visits and the slots held when the transfer
began (`Zs`): the same state, and a summary whose report is the in-place report
read off the state the loop starts from. -/
theorem ipcUnwrapCapsLoop_eq_capSteps (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB) (c0 c1 c2 : Capability)
    (r0c : SeLe4n.ObjId) (r0s : SeLe4n.Slot) (r1c : SeLe4n.ObjId) (r1s : SeLe4n.Slot)
    (r2c : SeLe4n.ObjId) (r2s : SeLe4n.Slot) (dcn : SeLe4n.ObjId) (dsl : SeLe4n.Slot)
    (caps : Array TransferCap) (Zs : SystemState) :
    ∀ (fuel idx : Nat) (free : Bool) (acc : Array CapTransferResult) (Z : SystemState),
      idx + fuel ≤ maxExtraCaps →
      (∀ j, j < fuel → caps[idx + j]? = some (transferCapAt c0 c1 c2 r0c r0s r1c r1s r2c r2s (idx + j))) →
      (∀ j, j < fuel → SystemState.lookupSlotCap Zs
        ⟨pick3 (idx + j) r0c r1c r2c, pick3 (idx + j) r0s r1s r2s⟩ = some (pick3 (idx + j) c0 c1 c2)) →
      (∀ j, j < fuel → SlotHolds Z
        ⟨pick3 (idx + j) r0c r1c r2c, pick3 (idx + j) r0s r1s r2s⟩ (pick3 (idx + j) c0 c1 c2)) →
      (free = true → LedgerOnly Zs Z) →
      ∃ s : CapTransferSummary,
        ipcUnwrapCapsLoop caps (transferEndpoint? unw ep) rt idx (if free then some ⟨dcn, dsl⟩ else none) acc fuel Z =
          .ok (s, capStepsApply ep unw rt.bufferFrame rt.bufferRights rt.ipcBuffer
            r0c r0s r1c r1s r2c r2s dcn dsl idx fuel free Z) ∧
        s.capInfo = capStepsInfo ep unw r0c r0s r1c r1s r2c r2s dcn dsl Zs idx fuel free
          (capInfoCounts acc).1 (capInfoCounts acc).2
  | 0, idx, free, acc, Z, _, _, _, _, _ => ⟨{ results := acc }, rfl, rfl⟩
  | fuel + 1, idx, free, acc, Z, hB3, hC, hR, hH, hL => by
    have hI : idx < maxExtraCaps := by omega
    have hB3' : idx + 1 + fuel ≤ maxExtraCaps := by omega
    have h0 := hC 0 (Nat.succ_pos _)
    have hR0 := hR 0 (Nat.succ_pos _)
    have hH0 := hH 0 (Nat.succ_pos _)
    rw [Nat.add_zero] at h0 hR0 hH0
    have hC' : ∀ j, j < fuel → caps[idx + 1 + j]? =
        some (transferCapAt c0 c1 c2 r0c r0s r1c r1s r2c r2s (idx + 1 + j)) := by
      intro j hj
      have := hC (j + 1) (Nat.succ_lt_succ hj)
      rwa [show idx + (j + 1) = idx + 1 + j by omega] at this
    have hR' : ∀ j, j < fuel → SystemState.lookupSlotCap Zs
        ⟨pick3 (idx + 1 + j) r0c r1c r2c, pick3 (idx + 1 + j) r0s r1s r2s⟩ =
          some (pick3 (idx + 1 + j) c0 c1 c2) := by
      intro j hj
      have := hR (j + 1) (Nat.succ_lt_succ hj)
      rwa [show idx + (j + 1) = idx + 1 + j by omega] at this
    have hH' : ∀ j, j < fuel → SlotHolds Z
        ⟨pick3 (idx + 1 + j) r0c r1c r2c, pick3 (idx + 1 + j) r0s r1s r2s⟩
          (pick3 (idx + 1 + j) c0 c1 c2) := by
      intro j hj
      have := hH (j + 1) (Nat.succ_lt_succ hj)
      rwa [show idx + (j + 1) = idx + 1 + j by omega] at this
    obtain ⟨c, hZ, hT, hB⟩ := hH0
    have hEq : free = true → c = pick3 idx c0 c1 c2 := fun hf => by
      rw [(hL hf).lookupSlotCap, hR0] at hZ; exact (Option.some.inj hZ).symm
    rw [capStepsApply_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI,
      capStepsInfo_succ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hI]
    unfold capStepThen
    simp only [ipcUnwrapCapsLoop_succ, h0, hZ, hR0]
    unfold transferCapAt TransferCap.fromSlot
    dsimp only
    rw [capUnwrapsAt_transferEndpoint, capUnwrapsAt_congr hT]
    split
    · next hU =>
      have hCounts : capInfoCounts (acc.push (.unwrapped ((pick3 idx c0 c1 c2).badge.getD
          SeLe4n.Badge.zero))) = ((capInfoCounts acc).1 + 1,
            (capInfoCounts acc).2 + 2 ^ (capInfoCounts acc).1) := by
        unfold capInfoCounts; rw [Array.foldl_push]; rfl
      obtain ⟨s, hs, hi⟩ := ipcUnwrapCapsLoop_eq_capSteps ep unw rt c0 c1 c2 r0c r0s r1c r1s r2c r2s
        dcn dsl caps Zs fuel (idx + 1) free _
        (recordUnwrappedBadge Z rt idx ((pick3 idx c0 c1 c2).badge.getD SeLe4n.Badge.zero)) hB3' hC' hR'
        (fun j hj => (hH' j hj).of_objects_eq (recordUnwrappedBadge_objects _ _ _ _))
        (fun hf => (hL hf).badge rt idx _)
      refine ⟨s, ?_, ?_⟩
      · rw [capBadgeOrZero_eq, hB, ← recordUnwrappedBadge_eq_words]; exact hs
      · rw [hi, hCounts]
    · next hU =>
      cases free with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact ⟨{ results := acc }, rfl, rfl⟩
      | true =>
        cases hEq rfl
        simp only [↓reduceIte, Bool.true_and]
        rw [transferInstallAdmitted_ledgerOnly (hL rfl)]
        cases hA : transferInstallAdmitted (pick3 idx r0c r1c r2c) (pick3 idx r0s r1s r2s) dcn dsl
            (pick3 idx c0 c1 c2) Zs with
        | true =>
          have hA' := (transferInstallAdmitted_ledgerOnly (hL rfl) _ _ _ _ _).trans hA
          rw [ipcTransferSingleCap_of_admitted (src := ⟨pick3 idx r0c r1c r2c, pick3 idx r0s r1s r2s⟩) (dst := ⟨dcn, dsl⟩) hA']
          simp only [↓reduceIte]
          have hCounts : capInfoCounts (acc.push (.installed dcn dsl)) =
              ((capInfoCounts acc).1 + 1, (capInfoCounts acc).2) := by
            unfold capInfoCounts; rw [Array.foldl_push]; rfl
          obtain ⟨s, hs, hi⟩ := ipcUnwrapCapsLoop_eq_capSteps ep unw rt c0 c1 c2 r0c r0s r1c r1s
            r2c r2s dcn dsl caps Zs fuel (idx + 1) false _ _ hB3' hC' hR'
            (fun j hj => (hH' j hj).transferInstallPerform hA') (fun hf => by cases hf)
          refine ⟨s, ?_, ?_⟩
          · exact hs
          · rw [hi, hCounts]
        | false =>
          have hA' := (transferInstallAdmitted_ledgerOnly (hL rfl) _ _ _ _ _).trans hA
          obtain ⟨e, he⟩ := ipcTransferSingleCap_of_refused (src := ⟨pick3 idx r0c r1c r2c, pick3 idx r0s r1s r2s⟩) (dst := ⟨dcn, dsl⟩) hA'
          rw [he]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨{ results := acc }, rfl, rfl⟩

/-! ### The whole transfer, in place -/

/-- **How many of the slots hold a capability, up to the first empty one**
(`extraCapsFromSlots`), counted once, before any write. -/
@[inline] def transferCapsReadK {α : Type} (st : SystemState) (count : Nat)
    (a0 : SeLe4n.ObjId) (b0 : SeLe4n.Slot) (a1 : SeLe4n.ObjId) (b1 : SeLe4n.Slot)
    (a2 : SeLe4n.ObjId) (b2 : SeLe4n.Slot) (k : Nat → α) : α :=
  match SystemState.lookupSlotCap st ⟨a0, b0⟩ with
  | none => k 0
  | some _ =>
    if count ≤ 1 then k 1 else
    match SystemState.lookupSlotCap st ⟨a1, b1⟩ with
    | none => k 1
    | some _ =>
      if count ≤ 2 then k 2 else
      match SystemState.lookupSlotCap st ⟨a2, b2⟩ with
      | none => k 2
      | some _ => k 3

/-- **The slots the sender's addresses name, all or nothing**
(`senderExtraCapAddrs`, then `resolveExtraCaps`'s lookup): each of the first
`count` addresses (at most three) read from the sender's buffer and resolved in
its CSpace; any that does not read or resolve fails the whole request. -/
@[inline] def transferRefsK {α : Type} (st : SystemState) (sv : Option Capability) (sb : SeLe4n.VAddr)
    (root : Capability)
    (count : Nat) (kFail : Unit → α)
    (k : SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → α) :
    α :=
  if count = 0 then kFail () else
  extraCapRefK st sv sb root 0 kFail fun a0 b0 =>
  if count ≤ 1 then k a0 b0 a0 b0 a0 b0 else
  extraCapRefK st sv sb root 1 kFail fun a1 b1 =>
  if count ≤ 2 then k a0 b0 a1 b1 a1 b1 else
  extraCapRefK st sv sb root 2 kFail fun a2 b2 => k a0 b0 a1 b1 a2 b2

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **seL4's `transferCaps`, in place**, for a sender (its buffer words `sv`, `sb`
and CSpace root `sroot`) naming `count` extra capabilities and a receiver (`rv`,
`rb`, `rroot`), of a message sent on `ep`: everything
the loop reads, handed to `kRun` as words: whether the receive slot is free and
where it is, how many capabilities there are, and the slots they are in. -/
@[inline] def capTransferCellsK {α : Type} (st : SystemState) (ep : SeLe4n.ObjId)
    (sv : Option Capability) (sb : SeLe4n.VAddr) (sroot : Option Capability) (count : Nat)
    (rv : Option Capability) (rb : SeLe4n.VAddr) (rroot : Option Capability)
    (kRun : Bool → SeLe4n.ObjId → SeLe4n.Slot → Nat →
      SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → α) :
    α :=
  if hasBufferOf st rv rb then
    match sroot with
    | none => kRun false ep default 0 ep default ep default ep default
    | some root =>
      transferRefsK st sv sb root count
        (fun _ => kRun false ep default 0 ep default ep default ep default)
        fun a0 b0 a1 b1 a2 b2 =>
          transferCapsReadK st count a0 b0 a1 b1 a2 b2 fun n =>
            receiveSlotK st rv rb rroot
              (fun _ => kRun false ep default n a0 b0 a1 b1 a2 b2)
              (fun dcn dsl => kRun true dcn dsl n a0 b0 a1 b1 a2 b2)
  else kRun false ep default 0 ep default ep default ep default

/-- **`capTransferCellsK` on the two threads' slots as words**: the sender's
buffer frame and rights and its CSpace root's node, guard and guard size, and the
receiver's the same (`TCB.bufferFrame` … `TCB.rootGuardSize`).  No capability
record is held across the writes that come before it. -/
@[inline] def capTransferK {α : Type} (st : SystemState) (ep : SeLe4n.ObjId)
    (sf : SeLe4n.ObjId) (sr : AccessRightSet) (sb : SeLe4n.VAddr)
    (sn : SeLe4n.ObjId) (sg : UInt64) (sz : UInt8) (count : Nat)
    (rf : SeLe4n.ObjId) (rr : AccessRightSet) (rb : SeLe4n.VAddr)
    (rn : SeLe4n.ObjId) (rg : UInt64) (rz : UInt8)
    (kRun : Bool → SeLe4n.ObjId → SeLe4n.Slot → Nat →
      SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → α) :
    α :=
  capTransferCellsK st ep (bufferCellOf sf sr) sb (rootCellOf sn sg sz) count
    (bufferCellOf rf rr) rb (rootCellOf rn rg rz) kRun

/-- A lookup from the root's words answers as one from the slot, every failure
alike. -/
theorem lookupSlotFromK_rootCellOf {α : Type} (st : SystemState) (t : TCB) (a : SeLe4n.CPtr)
    (kF : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α) :
    (match rootCellOf t.rootNode t.rootGuard t.rootGuardSize with
      | none => kF ()
      | some root => lookupSlotFromK root a st (fun _ _ _ _ => kF ()) k) =
      match t.cspaceRootCap with
      | none => kF ()
      | some root => lookupSlotFromK root a st (fun _ _ _ _ => kF ()) k := by
  have h := lookupSlotFrom_rootCellOf st t a
  simp only [lookupSlotFromK_eq]
  unfold rootCellOf at h ⊢
  simp only at h ⊢
  cases hR : t.cspaceRootCap with
  | none =>
    rw [hR] at h
    simp only at h ⊢
    revert h
    cases lookupSlotFrom _ a st with
    | error _ => intro _; rfl
    | ok _ => intro h; cases h
  | some root =>
    rw [hR] at h
    simp only at h ⊢
    revert h
    cases lookupSlotFrom _ a st <;> cases lookupSlotFrom root a st <;> intro h <;> cases h <;> rfl

/-- **The transfer on the threads' words is the transfer on their slots.** -/
theorem capTransferK_eq_cells {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (stcb : TCB)
    (count : Nat) (rt : TCB)
    (kRun : Bool → SeLe4n.ObjId → SeLe4n.Slot → Nat →
      SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → SeLe4n.ObjId → SeLe4n.Slot → α) :
    capTransferK st ep stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer stcb.rootNode
        stcb.rootGuard stcb.rootGuardSize count rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize kRun =
      capTransferCellsK st ep stcb.ipcBufferCap stcb.ipcBuffer stcb.cspaceRootCap count
        rt.ipcBufferCap rt.ipcBuffer rt.cspaceRootCap kRun := by
  have hW : ∀ (t : TCB) i w, bufferWordPAddrOf? st (bufferCellOf t.bufferFrame t.bufferRights)
      t.ipcBuffer i w = bufferWordPAddrOf? st t.ipcBufferCap t.ipcBuffer i w := by
    intro t i w; unfold bufferWordPAddrOf?; rw [bufferFrameBase?_bufferCellOf]
  have hRecv : ∀ (c i d : UInt64) (kN : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α),
      receivePathSlotK st (rootCellOf rt.rootNode rt.rootGuard rt.rootGuardSize) c i d kN k =
        receivePathSlotK st rt.cspaceRootCap c i d kN k := by
    intro c i d kN k
    unfold receivePathSlotK
    exact lookupSlotFromK_rootCellOf st rt _ kN _
  have hExtra : ∀ (i : Nat) (kF : Unit → α) (k : SeLe4n.ObjId → SeLe4n.Slot → α),
      (match rootCellOf stcb.rootNode stcb.rootGuard stcb.rootGuardSize with
        | none => kF ()
        | some root => extraCapRefK st stcb.ipcBufferCap stcb.ipcBuffer root i kF k) =
        match stcb.cspaceRootCap with
        | none => kF ()
        | some root => extraCapRefK st stcb.ipcBufferCap stcb.ipcBuffer root i kF k := by
    intro i kF k
    unfold extraCapRefK senderCapAddrK
    cases bufferWordPAddrOf? st stcb.ipcBufferCap stcb.ipcBuffer (ipcBufferCapsOrBadgesWord i)
        false with
    | none => cases stcb.cspaceRootCap <;> rfl
    | some pa => exact lookupSlotFromK_rootCellOf st stcb _ kF k
  unfold capTransferK capTransferCellsK hasBufferOf receiveSlotK bufferWordOf? transferRefsK
  simp only [hW, hRecv]
  split
  · have hE : ∀ root i (kF : Unit → α) k,
        extraCapRefK st (bufferCellOf stcb.bufferFrame stcb.bufferRights) stcb.ipcBuffer root i kF k =
          extraCapRefK st stcb.ipcBufferCap stcb.ipcBuffer root i kF k := by
      intro root i kF k; unfold extraCapRefK senderCapAddrK; rw [hW]
    unfold rootCellOf at hExtra ⊢
    simp only [hE] at hExtra ⊢
    simp only [hExtra]
    cases stcb.cspaceRootCap with
    | none => simp only [ite_self]
    | some root => rfl
  · rfl

/-- The request a sender's frame makes once it decodes (`senderFrameCapRequest`
past its decode), for `count` extra capabilities. -/
noncomputable def frameCapRequestOf (st : SystemState) (stcb : TCB) (count : Nat) :
    Option (Capability × Array SeLe4n.CPtr) :=
  let addrs := senderExtraCapAddrs st stcb count
  if addrs.isEmpty then none else
  match stcb.cspaceRootCap with
  | some root => some (root, addrs)
  | none => none

/-- The receiver's side as the specification reads it (`receiverCapTarget?`
past the receiver's lookup). -/
noncomputable def capTargetOf (st : SystemState) (rt : TCB) : Option (TCB × Option CSpaceAddr) :=
  if receiverHasBuffer st rt then some (rt, receiveSlot? st rt) else none

/-- **The specification's transfer over capabilities read into the three**:
its loop from the start is the loop in place, its summary's report the
in-place report. -/
theorem ipcUnwrapCaps_eq_run {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB)
    (K : Nat → SystemState → α) (caps : Array TransferCap) (n : Nat)
    (x0 x1 x2 : Capability) (a0 : SeLe4n.ObjId) (b0 : SeLe4n.Slot) (a1 : SeLe4n.ObjId)
    (b1 : SeLe4n.Slot) (a2 : SeLe4n.ObjId) (b2 : SeLe4n.Slot)
    (hSize : caps.size = n) (hN : n ≤ maxExtraCaps)
    (hAt : ∀ j, j < n → caps[j]? = some (transferCapAt x0 x1 x2 a0 b0 a1 b1 a2 b2 j))
    (hRead : ∀ j, j < n → SystemState.lookupSlotCap st ⟨pick3 j a0 a1 a2, pick3 j b0 b1 b2⟩ =
      some (pick3 j x0 x1 x2)) :
    receiveSlotK st rt.ipcBufferCap rt.ipcBuffer rt.cspaceRootCap
        (fun _ => K (capStepsReport ep unw a0 b0 a1 b1 a2 b2 ep default st n false)
          (capStepsApply ep unw rt.bufferFrame rt.bufferRights rt.ipcBuffer a0 b0 a1 b1 a2 b2 ep default 0 n false st))
        (fun dcn dsl => K (capStepsReport ep unw a0 b0 a1 b1 a2 b2 dcn dsl st n true)
          (capStepsApply ep unw rt.bufferFrame rt.bufferRights rt.ipcBuffer a0 b0 a1 b1 a2 b2 dcn dsl 0 n true st)) =
      match ipcUnwrapCaps caps (transferEndpoint? unw ep) rt (receiveSlot? st rt) st with
      | .ok (s, st') => K s.capInfo st'
      | .error _ => K 0 st := by
  have hAt' : ∀ j, j < n → caps[0 + j]? = some (transferCapAt x0 x1 x2 a0 b0 a1 b1 a2 b2 (0 + j)) := by
    intro j hj; rw [Nat.zero_add]; exact hAt j hj
  have hRead' : ∀ j, j < n → SystemState.lookupSlotCap st
      ⟨pick3 (0 + j) a0 a1 a2, pick3 (0 + j) b0 b1 b2⟩ = some (pick3 (0 + j) x0 x1 x2) := by
    intro j hj; rw [Nat.zero_add]; exact hRead j hj
  have hHold : ∀ j, j < n → SlotHolds st
      ⟨pick3 (0 + j) a0 a1 a2, pick3 (0 + j) b0 b1 b2⟩ (pick3 (0 + j) x0 x1 x2) :=
    fun j hj => ⟨_, hRead' j hj, rfl, rfl⟩
  rw [receiveSlotK_eq]
  unfold ipcUnwrapCaps
  rw [hSize]
  cases receiveSlot? st rt with
  | none =>
    obtain ⟨s, hs, hi⟩ := ipcUnwrapCapsLoop_eq_capSteps ep unw rt x0 x1 x2 a0 b0 a1 b1 a2 b2 ep
      default caps st n 0 false #[] st (by omega) hAt' hRead' hHold (fun h => by cases h)
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    simp only [hs, hi]
    rfl
  | some d =>
    obtain ⟨s, hs, hi⟩ := ipcUnwrapCapsLoop_eq_capSteps ep unw rt x0 x1 x2 a0 b0 a1 b1 a2 b2 d.cnode
      d.slot caps st n 0 true #[] st (by omega) hAt' hRead' hHold (fun _ => LedgerOnly.refl st)
    simp only [↓reduceIte] at hs
    simp only [hs, hi]
    rfl

theorem senderExtraCapAddrs_one (st : SystemState) (tcb : TCB) :
    senderExtraCapAddrs st tcb 1 =
      match senderExtraCapAddr? st tcb 0 with
      | some a => #[a]
      | none => #[] := by
  unfold senderExtraCapAddrs
  simp only [show min 1 maxExtraCaps = 1 by decide, List.range_one, List.mapM_cons,
    List.mapM_nil]
  cases senderExtraCapAddr? st tcb 0 <;> rfl

theorem senderExtraCapAddrs_two (st : SystemState) (tcb : TCB) :
    senderExtraCapAddrs st tcb 2 =
      match senderExtraCapAddr? st tcb 0, senderExtraCapAddr? st tcb 1 with
      | some a, some b => #[a, b]
      | _, _ => #[] := by
  unfold senderExtraCapAddrs
  simp only [show min 2 maxExtraCaps = 2 by decide, show List.range 2 = [0, 1] from rfl,
    List.mapM_cons, List.mapM_nil]
  cases senderExtraCapAddr? st tcb 0 <;> cases senderExtraCapAddr? st tcb 1 <;> rfl

theorem senderExtraCapAddrs_three (st : SystemState) (tcb : TCB) (c : Nat) :
    senderExtraCapAddrs st tcb (c + 3) =
      match senderExtraCapAddr? st tcb 0, senderExtraCapAddr? st tcb 1,
          senderExtraCapAddr? st tcb 2 with
      | some a, some b, some d => #[a, b, d]
      | _, _, _ => #[] := by
  unfold senderExtraCapAddrs
  simp only [show min (c + 3) maxExtraCaps = 3 by simp [maxExtraCaps],
    show List.range 3 = [0, 1, 2] from rfl, List.mapM_cons, List.mapM_nil]
  cases senderExtraCapAddr? st tcb 0 <;> cases senderExtraCapAddr? st tcb 1 <;>
    cases senderExtraCapAddr? st tcb 2 <;> rfl

/-- The specification's transfer of a request whose addresses resolve to the
slots `refs`, to a receiver with a buffer. -/
theorem receiveTransferCaps_some (root : Capability) (addrs : Array SeLe4n.CPtr)
    (ep : Option SeLe4n.ObjId) (rt : TCB) (slot? : Option CSpaceAddr) (st : SystemState) :
    receiveTransferCaps (some (root, addrs)) ep (some (rt, slot?)) st =
      let caps := resolveExtraCaps root addrs true st
      if caps.isEmpty then .ok ({ results := #[] }, st) else ipcUnwrapCaps caps ep rt slot? st :=
  rfl

/-- The in-place transfer's last step: the loop in place over `n` capabilities,
its report and state handed to `K`, the receive slot free when the buffer names
one. -/
abbrev capRunFinish {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB)
    (K : Nat → SystemState → α) (n : Nat) (a0 : SeLe4n.ObjId)
    (b0 : SeLe4n.Slot) (a1 : SeLe4n.ObjId) (b1 : SeLe4n.Slot) (a2 : SeLe4n.ObjId)
    (b2 : SeLe4n.Slot) : α :=
  receiveSlotK st rt.ipcBufferCap rt.ipcBuffer rt.cspaceRootCap
    (fun _ => K (capStepsReport ep unw a0 b0 a1 b1 a2 b2 ep default st n false)
      (capStepsApply ep unw rt.bufferFrame rt.bufferRights rt.ipcBuffer a0 b0 a1 b1 a2 b2 ep default 0 n false st))
    (fun dcn dsl => K (capStepsReport ep unw a0 b0 a1 b1 a2 b2 dcn dsl st n true)
      (capStepsApply ep unw rt.bufferFrame rt.bufferRights rt.ipcBuffer a0 b0 a1 b1 a2 b2 dcn dsl 0 n true st))

/-- The specification's transfer over the capabilities `caps` resolved, to a
receiver with a buffer, its answer handed to `K`. -/
noncomputable abbrev capSpecFinish {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB)
    (K : Nat → SystemState → α) (caps : Array TransferCap) : α :=
  match (if caps.isEmpty then .ok ({ results := #[] }, st)
      else ipcUnwrapCaps caps (transferEndpoint? unw ep) rt (receiveSlot? st rt) st) with
  | .ok (s, st') => K s.capInfo st'
  | .error _ => K 0 st

theorem capRunFinish_zero {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB)
    (K : Nat → SystemState → α) (a0 : SeLe4n.ObjId)
    (b0 : SeLe4n.Slot) (a1 : SeLe4n.ObjId) (b1 : SeLe4n.Slot) (a2 : SeLe4n.ObjId)
    (b2 : SeLe4n.Slot) :
    capRunFinish st ep unw rt K 0 a0 b0 a1 b1 a2 b2 = capSpecFinish st ep unw rt K #[] := by
  unfold capRunFinish
  rw [receiveSlotK_eq]
  cases receiveSlot? st rt <;> rfl

theorem capRunFinish_eq {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB)
    (K : Nat → SystemState → α) (caps : Array TransferCap) (n : Nat)
    (x0 x1 x2 : Capability) (a0 : SeLe4n.ObjId) (b0 : SeLe4n.Slot) (a1 : SeLe4n.ObjId)
    (b1 : SeLe4n.Slot) (a2 : SeLe4n.ObjId) (b2 : SeLe4n.Slot)
    (hSize : caps.size = n) (hn : n ≠ 0) (hN : n ≤ maxExtraCaps)
    (hAt : ∀ j, j < n → caps[j]? = some (transferCapAt x0 x1 x2 a0 b0 a1 b1 a2 b2 j))
    (hRead : ∀ j, j < n → SystemState.lookupSlotCap st ⟨pick3 j a0 a1 a2, pick3 j b0 b1 b2⟩ =
      some (pick3 j x0 x1 x2)) :
    capRunFinish st ep unw rt K n a0 b0 a1 b1 a2 b2 = capSpecFinish st ep unw rt K caps := by
  have hE : caps.isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff]; intro h; rw [h] at hSize; exact hn hSize.symm
  unfold capRunFinish capSpecFinish
  rw [ipcUnwrapCaps_eq_run st ep unw rt K caps n x0 x1 x2 a0 b0 a1 b1 a2 b2 hSize hN hAt hRead, hE]
  rfl

section ReadLemmas
variable {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB)
  (K : Nat → SystemState → α) (a0 : SeLe4n.ObjId) (b0 : SeLe4n.Slot) (a1 : SeLe4n.ObjId)
  (b1 : SeLe4n.Slot) (a2 : SeLe4n.ObjId) (b2 : SeLe4n.Slot)

theorem transferCapsReadK_one :
    transferCapsReadK st 1 a0 b0 a1 b1 a2 b2
        (fun n => capRunFinish st ep unw rt K n a0 b0 a1 b1 a2 b2) =
      capSpecFinish st ep unw rt K (extraCapsFromSlots st [⟨a0, b0⟩] #[]) := by
  unfold transferCapsReadK
  simp only [extraCapsFromSlots]
  cases h0 : SystemState.lookupSlotCap st ⟨a0, b0⟩ with
  | none => exact capRunFinish_zero _ _ _ _ _ _ _ _ _ _ _
  | some x0 =>
    simp only [Nat.le_refl, ↓reduceIte]
    refine capRunFinish_eq st ep unw rt K _ 1 x0 x0 x0 a0 b0 a1 b1 a2 b2 rfl (by decide) (by decide) ?_ ?_
    · intro j hj
      match j, hj with
      | 0, _ => rfl
    · intro j hj
      match j, hj with
      | 0, _ => exact h0

theorem transferCapsReadK_two :
    transferCapsReadK st 2 a0 b0 a1 b1 a2 b2
        (fun n => capRunFinish st ep unw rt K n a0 b0 a1 b1 a2 b2) =
      capSpecFinish st ep unw rt K (extraCapsFromSlots st [⟨a0, b0⟩, ⟨a1, b1⟩] #[]) := by
  unfold transferCapsReadK
  simp only [extraCapsFromSlots]
  cases h0 : SystemState.lookupSlotCap st ⟨a0, b0⟩ with
  | none => exact capRunFinish_zero _ _ _ _ _ _ _ _ _ _ _
  | some x0 =>
    simp only [show ¬(2 ≤ 1) by decide, ↓reduceIte, Nat.le_refl]
    cases h1 : SystemState.lookupSlotCap st ⟨a1, b1⟩ with
    | none =>
      refine capRunFinish_eq st ep unw rt K _ 1 x0 x0 x0 a0 b0 a1 b1 a2 b2 rfl (by decide) (by decide) ?_ ?_
      · intro j hj
        match j, hj with
        | 0, _ => rfl
      · intro j hj
        match j, hj with
        | 0, _ => exact h0
    | some x1 =>
      refine capRunFinish_eq st ep unw rt K _ 2 x0 x1 x1 a0 b0 a1 b1 a2 b2 rfl (by decide) (by decide) ?_ ?_
      · intro j hj
        match j, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      · intro j hj
        match j, hj with
        | 0, _ => exact h0
        | 1, _ => exact h1

theorem transferCapsReadK_three (c : Nat) :
    transferCapsReadK st (c + 3) a0 b0 a1 b1 a2 b2
        (fun n => capRunFinish st ep unw rt K n a0 b0 a1 b1 a2 b2) =
      capSpecFinish st ep unw rt K (extraCapsFromSlots st [⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩] #[]) := by
  unfold transferCapsReadK
  simp only [extraCapsFromSlots]
  cases h0 : SystemState.lookupSlotCap st ⟨a0, b0⟩ with
  | none => exact capRunFinish_zero _ _ _ _ _ _ _ _ _ _ _
  | some x0 =>
    simp only [show ¬(c + 3 ≤ 1) by omega, show ¬(c + 3 ≤ 2) by omega, ↓reduceIte]
    cases h1 : SystemState.lookupSlotCap st ⟨a1, b1⟩ with
    | none =>
      refine capRunFinish_eq st ep unw rt K _ 1 x0 x0 x0 a0 b0 a1 b1 a2 b2 rfl (by decide) (by decide) ?_ ?_
      · intro j hj
        match j, hj with
        | 0, _ => rfl
      · intro j hj
        match j, hj with
        | 0, _ => exact h0
    | some x1 =>
      cases h2 : SystemState.lookupSlotCap st ⟨a2, b2⟩ with
      | none =>
        refine capRunFinish_eq st ep unw rt K _ 2 x0 x1 x1 a0 b0 a1 b1 a2 b2 rfl (by decide) (by decide) ?_ ?_
        · intro j hj
          match j, hj with
          | 0, _ => rfl
          | 1, _ => rfl
        · intro j hj
          match j, hj with
          | 0, _ => exact h0
          | 1, _ => exact h1
      | some x2 =>
        refine capRunFinish_eq st ep unw rt K _ 3 x0 x1 x2 a0 b0 a1 b1 a2 b2 rfl (by decide) (by decide) ?_ ?_
        · intro j hj
          match j, hj with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
        · intro j hj
          match j, hj with
          | 0, _ => exact h0
          | 1, _ => exact h1
          | 2, _ => exact h2

end ReadLemmas

theorem resolveExtraCaps_list (root : Capability) (st : SystemState)
    (l : List SeLe4n.CPtr) :
    resolveExtraCaps root l.toArray true st =
      match l.mapM (fun a => (lookupSlotFrom root a st).toOption) with
      | none => #[]
      | some refs => extraCapsFromSlots st refs #[] := by
  unfold resolveExtraCaps
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem capSpecFinish_request {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (rt : TCB)
    (K : Nat → SystemState → α) (root : Capability) (addrs : Array SeLe4n.CPtr) :
    (match receiveTransferCaps (if addrs.isEmpty then none else some (root, addrs))
        (transferEndpoint? unw ep) (some (rt, receiveSlot? st rt)) st with
      | .ok (s, st') => K s.capInfo st'
      | .error _ => K 0 st) =
      capSpecFinish st ep unw rt K (resolveExtraCaps root addrs true st) := by
  cases hE : addrs.isEmpty with
  | true =>
    have : addrs = #[] := by
      rcases addrs with ⟨l⟩; cases l
      · rfl
      · simp at hE
    subst this
    rfl
  | false => rfl

/-- **The transfer in place is the specification's transfer**: for a sender's
request read off its frame (`frameCapRequestOf`) and the receiver's side
(`capTargetOf`), the report and the state the in-place transfer hands on are the
summary's report and the state the specification's transfer answers, for a
message sent on `ep` (`unw`) or on no endpoint. -/
theorem capTransferK_eq_at {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (unw : Bool) (stcb : TCB)
    (count : Nat) (rt : TCB) (K : Nat → SystemState → α) :
    capTransferK st ep stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer stcb.rootNode
        stcb.rootGuard stcb.rootGuardSize count rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize (fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
        K (capStepsReport ep unw a0 b0 a1 b1 a2 b2 dcn dsl st n free)
          (capStepsApply ep unw rt.bufferFrame rt.bufferRights rt.ipcBuffer a0 b0 a1 b1 a2 b2 dcn dsl 0 n free st)) =
      match receiveTransferCaps (frameCapRequestOf st stcb count) (transferEndpoint? unw ep)
          (capTargetOf st rt) st with
      | .ok (s, st') => K s.capInfo st'
      | .error _ => K 0 st := by
  rw [capTransferK_eq_cells]
  unfold capTransferCellsK capTargetOf
  rw [show hasBufferOf st rt.ipcBufferCap rt.ipcBuffer = receiverHasBuffer st rt from rfl]
  cases hB : receiverHasBuffer st rt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, receiveTransferCaps_of_noTarget]
    rfl
  | true =>
  simp only [↓reduceIte]
  unfold frameCapRequestOf
  cases hR : stcb.cspaceRootCap with
  | none =>
    simp only [ite_self]
    rfl
  | some root =>
    simp only []
    rw [capSpecFinish_request]
    match count with
    | 0 =>
      simp only [transferRefsK, senderExtraCapAddrs_zero, ↓reduceIte]
      rfl
    | 1 =>
      simp only [transferRefsK, senderExtraCapAddrs_one, extraCapRefK_eq, Nat.one_ne_zero,
        ↓reduceIte, Nat.le_refl]
      cases h0 : senderExtraCapAddr? st stcb 0 with
      | none => rfl
      | some a =>
        simp only []
        rw [show (#[a] : Array SeLe4n.CPtr) = [a].toArray from rfl, resolveExtraCaps_list]
        simp only [List.mapM_cons, List.mapM_nil]
        cases hr0 : lookupSlotFrom root a st with
        | error _ => rfl
        | ok r0 =>
          exact transferCapsReadK_one st ep unw rt K r0.cnode r0.slot r0.cnode r0.slot r0.cnode r0.slot
    | 2 =>
      simp only [transferRefsK, senderExtraCapAddrs_two, extraCapRefK_eq,
        show (2 : Nat) ≠ 0 by decide, show ¬(2 ≤ 1) by decide, ↓reduceIte, Nat.le_refl]
      cases h0 : senderExtraCapAddr? st stcb 0 with
      | none => rfl
      | some a =>
        cases h1 : senderExtraCapAddr? st stcb 1 with
        | none =>
          simp only []
          cases lookupSlotFrom root a st <;> rfl
        | some b =>
          simp only []
          rw [show (#[a, b] : Array SeLe4n.CPtr) = [a, b].toArray from rfl, resolveExtraCaps_list]
          simp only [List.mapM_cons, List.mapM_nil]
          cases hr0 : lookupSlotFrom root a st with
          | error _ => rfl
          | ok r0 =>
            cases hr1 : lookupSlotFrom root b st with
            | error _ => rfl
            | ok r1 =>
              exact transferCapsReadK_two st ep unw rt K r0.cnode r0.slot r1.cnode r1.slot r1.cnode r1.slot
    | c + 3 =>
      simp only [transferRefsK, senderExtraCapAddrs_three, extraCapRefK_eq,
        show c + 3 ≠ 0 by omega, show ¬(c + 3 ≤ 1) by omega, show ¬(c + 3 ≤ 2) by omega,
        ↓reduceIte]
      cases h0 : senderExtraCapAddr? st stcb 0 with
      | none => rfl
      | some a =>
        cases h1 : senderExtraCapAddr? st stcb 1 with
        | none =>
          simp only []
          cases lookupSlotFrom root a st <;> rfl
        | some b =>
          cases h2 : senderExtraCapAddr? st stcb 2 with
          | none =>
            simp only []
            cases lookupSlotFrom root a st <;>
              cases lookupSlotFrom root b st <;> rfl
          | some d =>
            simp only []
            rw [show (#[a, b, d] : Array SeLe4n.CPtr) = [a, b, d].toArray from rfl,
              resolveExtraCaps_list]
            simp only [List.mapM_cons, List.mapM_nil]
            cases hr0 : lookupSlotFrom root a st with
            | error _ => rfl
            | ok r0 =>
              cases hr1 : lookupSlotFrom root b st with
              | error _ => rfl
              | ok r1 =>
                cases hr2 : lookupSlotFrom root d st with
                | error _ => rfl
                | ok r2 =>
                  exact transferCapsReadK_three st ep unw rt K r0.cnode r0.slot r1.cnode r1.slot
                    r2.cnode r2.slot c

/-- **The transfer in place is the specification's transfer** of a message
sent on `ep` (`capTransferK_eq_at`). -/
theorem capTransferK_eq {α : Type} (st : SystemState) (ep : SeLe4n.ObjId) (stcb : TCB)
    (count : Nat) (rt : TCB) (K : Nat → SystemState → α) :
    capTransferK st ep stcb.bufferFrame stcb.bufferRights stcb.ipcBuffer stcb.rootNode
        stcb.rootGuard stcb.rootGuardSize count rt.bufferFrame rt.bufferRights rt.ipcBuffer
        rt.rootNode rt.rootGuard rt.rootGuardSize (fun free dcn dsl n a0 b0 a1 b1 a2 b2 =>
        K (capStepsReport ep true a0 b0 a1 b1 a2 b2 dcn dsl st n free)
          (capStepsApply ep true rt.bufferFrame rt.bufferRights rt.ipcBuffer a0 b0 a1 b1 a2 b2 dcn dsl 0 n
            free st)) =
      match receiveTransferCaps (frameCapRequestOf st stcb count) (some ep)
          (capTargetOf st rt) st with
      | .ok (s, st') => K s.capInfo st'
      | .error _ => K 0 st :=
  capTransferK_eq_at st ep true stcb count rt K

end SeLe4n.Kernel
