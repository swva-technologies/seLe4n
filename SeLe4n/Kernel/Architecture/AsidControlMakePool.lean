-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.AsidPoolAssign
import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWindow
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWindowAdmission

/-!
# The ASID control's MakePool

WS-SX SX53.2 part 6: seL4's `ARM_ASIDControl_MakePool`
(`decodeARMMMUInvocation` and `performASIDControlInvocation`,
`arch/arm/64/kernel/vspace.c`).  An invocation of the ASID-control capability,
naming an untyped capability as extra capability 0 and a CNode root as extra
capability 1, makes an ASID pool from the untyped's memory, issues a capability
to it into the slot the root names by an index and a depth, and puts it in a
free slot of the pool table.  seL4's checks, in its order:

1. the pool table has a free slot (`seL4_DeleteFirst`, seLe4n's
   `targetSlotOccupied`, otherwise);
2. the untyped capability names a non-device untyped of exactly
   `2 ^ asidPoolBits` bytes (`seL4_InvalidCapability 1` otherwise);
3. the untyped capability's slot has no derivation child (seL4's
   `ensureNoChildren`, `seL4_RevokeFirst`, seLe4n's `revocationRequired`);
4. the root, index and depth name a slot (seL4's `lookupTargetSlot`, its own
   refusals);
5. that slot is empty (seL4's `ensureEmptySlot`, `seL4_DeleteFirst`).

WS-SX SX53.2 part 8: the pool is an object of its own, carved through the
retype window (`untypedRetypeWindow`, one object of `CarveRequest.asidPool`),
so the model's checks of every carve follow seL4's: the id range the untyped
lies in has a free id for it, the id lies in the physical address space, and
the kernel heap holds the pool (`untypedRetypeWindowRefusal`).  An untyped
seL4's checks admit passes the window's own checks of it: it is 8 KiB, holds
no child, and is not device memory.

The pool takes the table's first free slot, as seL4's does
(`asidControlPoolSlot`).  The pick is global, and no label rule scopes it: the
ASID-control capability authorises every ASID, so under l4v's `pas_refined` its
holder's label is every pool slot's label (`asidControlConfined`), and a
confined deployment's root task, the initialiser, drops or confines the
capability before it hands the system over.

The writes are seL4's: the pool object carved from the untyped at the first
free id of its range, its binding array built fresh with every entry empty
(`AsidPoolTable.freshPool`, seL4's `memzero` of the pool), the untyped's free
index advanced past it, which for an 8 KiB untyped is its region's size (no carve
may follow from it, `MAX_FREE_INDEX`), the pool capability inserted as a
derivation child of the untyped capability's slot (`cteInsert`), and the pool
object named in its slot of the table (`armKSASIDTable[i] = pool`).
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- The untyped a MakePool names as extra capability 0: its argument
capability `0` (seL4's `decodeARMMMUInvocation` answers an untyped capability
that is no 8 KiB non-device untyped's `invalidCapNumber = 1`). -/
def asidControlUntypedCapNumber : UInt64 := 1

/-- **Whether slot `k` of the pool table is free for a pool**: in the table, its
word zero (seL4's null `armKSASIDTable[i]`), read in place. -/
@[inline] def asidPoolSlotFree (st : SystemState) (k : Nat) : Bool :=
  decide (k < asidPoolCount) && st.asidPools.poolWord k == 0

/-- **The first free slot among `i`, `i + 1`, …**, `n` of them, as a word:
`asidPoolCount` when none is free.  A loop on two counters, so a scan builds
nothing. -/
noncomputable def asidFreeSlotLoop (st : SystemState) : Nat → Nat → Nat
  | _, 0 => asidPoolCount
  | i, n + 1 => if asidPoolSlotFree st i then i else asidFreeSlotLoop st (i + 1) n

/-- **What the scan answers**: a free slot from `i` on, before `i + n`, or
`asidPoolCount`. -/
theorem asidFreeSlotLoop_spec (st : SystemState) :
    ∀ (n i : Nat), asidFreeSlotLoop st i n = asidPoolCount ∨
      (asidPoolSlotFree st (asidFreeSlotLoop st i n) = true ∧ i ≤ asidFreeSlotLoop st i n ∧
        asidFreeSlotLoop st i n < i + n)
  | 0, _ => .inl rfl
  | n + 1, i => by
    unfold asidFreeSlotLoop
    split
    · next h => exact .inr ⟨h, Nat.le_refl _, by omega⟩
    · rcases asidFreeSlotLoop_spec st n (i + 1) with h | ⟨hF, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨hF, by omega, by omega⟩

/-- **A slot the scan answers below `asidPoolCount` is free and in its range.** -/
theorem asidFreeSlotLoop_lt {st : SystemState} {n i : Nat}
    (h : asidFreeSlotLoop st i n < asidPoolCount) :
    asidPoolSlotFree st (asidFreeSlotLoop st i n) = true ∧ i ≤ asidFreeSlotLoop st i n ∧
      asidFreeSlotLoop st i n < i + n := by
  rcases asidFreeSlotLoop_spec st n i with e | h'
  · rw [e] at h; exact absurd h (Nat.lt_irrefl _)
  · exact h'

/-- **The pool-table slot a MakePool takes**, or `asidPoolCount` when the
table is full: seL4's scan of `armKSASIDTable` for its first empty slot
(`for i < nASIDPools && armKSASIDTable[i]`), global, as seL4's is.  The one
place the slot rule lives, so the checks, the compiled arm and every proof read
it through this name.  The pick is global because the ASID-control capability
authorises every ASID: its holder's label is every pool slot's label
(`asidControlConfined`, l4v's `pas_refined` with `acap_asid'`), so no label
rule is needed to keep a pool in its maker's label. -/
noncomputable def asidControlPoolSlot (st : SystemState) : Nat :=
  asidFreeSlotLoop st 0 asidPoolCount

/-- **The slot scan as compiled**: slots `i`, `i + 1`, … to the table's end,
the counter a 16-bit word, so a trip does no `Nat` arithmetic
(`asidFreeSlotWordLoop_eq`). -/
def asidFreeSlotWordLoop (st : SystemState) (i : UInt16) : UInt16 :=
  if h : i < 128 then
    if asidPoolSlotFree st i.toNat then i else asidFreeSlotWordLoop st (i + 1)
  else 128
  termination_by 128 - i.toNat
  decreasing_by
    have h1 : i.toNat < 128 := UInt16.lt_iff_toNat_lt.mp h
    rw [SeLe4n.word16_succ_toNat (by omega)]; omega

/-- The word loop from slot `i` is the loop over the rest of the table. -/
theorem asidFreeSlotWordLoop_eq (st : SystemState) :
    ∀ (n i : Nat), i + n = asidPoolCount →
      (asidFreeSlotWordLoop st (UInt16.ofNat i)).toNat = asidFreeSlotLoop st i n
  | 0, i, h => by
    have hi : i = 128 := h
    subst hi
    unfold asidFreeSlotWordLoop; rfl
  | n + 1, i, h => by
    have h' : i + (n + 1) = 128 := h
    have hN : (UInt16.ofNat i).toNat = i := SeLe4n.word16_toNat_ofNat (by omega)
    have hw : UInt16.ofNat i < 128 := by
      rw [UInt16.lt_iff_toNat_lt, hN]; show i < 128; omega
    unfold asidFreeSlotWordLoop
    rw [dite_eq_left hw, hN]
    simp only [asidFreeSlotLoop]
    split
    · exact hN
    · rw [SeLe4n.word16_ofNat_succ]
      exact asidFreeSlotWordLoop_eq st n (i + 1) (by show _ = 128; omega)

/-- The pool-table slot a MakePool takes, read off the word loop. -/
def asidControlPoolSlotW (st : SystemState) : Nat :=
  (asidFreeSlotWordLoop st 0).toNat

@[csimp] theorem asidControlPoolSlot_eq_word : @asidControlPoolSlot = @asidControlPoolSlotW := by
  funext st
  exact (asidFreeSlotWordLoop_eq st asidPoolCount 0 (Nat.zero_add _)).symm

/-- **Whether the pool table has a free slot**, seL4's scan of `armKSASIDTable`
(`for i < nASIDPools && armKSASIDTable[i]`). -/
@[inline] def asidTableHasFreeSlot (st : SystemState) : Bool :=
  decide (asidControlPoolSlot st < asidPoolCount)

/-- **The slot the scan picks is free**: the table names no pool there. -/
theorem asidControlPoolSlot_free {st : SystemState} (h : asidControlPoolSlot st < asidPoolCount) :
    st.asidPools.poolAt? (asidControlPoolSlot st) = none := by
  obtain ⟨hS, -, -⟩ := asidFreeSlotLoop_lt h
  unfold asidPoolSlotFree at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hS
  unfold AsidPoolTable.poolAt? asidControlPoolSlot; rw [hS.2]; rfl

/-- An untyped whose size word is `8192` is `asidPoolBytes` long: the pool's
size is compared as a literal word, so no constant of it reaches the image. -/
theorem regionSize_eq_asidPoolBytes_of_word {ut : UntypedObject}
    (h : ut.regionSizeWord = 8192) : ut.regionSize = asidPoolBytes := by
  show ut.regionSizeWord.toNat = _
  rw [h]; rfl

/-- **Whether the capability names an untyped MakePool can take**: a
non-device untyped of exactly `asidPoolBytes` (seL4's `cap_untyped_cap`,
`capBlockSize == seL4_ASIDPoolBits`, not `capIsDevice`). -/
@[inline] def asidPoolUntypedAdmitted (st : SystemState) (cap : Capability) : Bool :=
  match cap.target with
  | .object u =>
    match st.getUntyped? u with
    | some ut => ut.regionSizeWord == 8192 && !ut.isDevice
    | none => false
  | _ => false

/-- **The slot the root, index and depth name**, seL4's `lookupTargetSlot` on
the capability in extra capability 1's slot: an empty root slot is
`seL4_FailedLookup` with `invalidRoot`, as `lookupSlotForCNodeOp` answers any
capability that is no CNode's. -/
noncomputable def asidControlDstSlot (rootCap? : Option Capability) (index : SeLe4n.CPtr)
    (depth : Nat) (st : SystemState) : Except KernelError CSpaceAddr :=
  match rootCap? with
  | none => .error (.failedLookup false .invalidRoot)
  | some rootCap => lookupSlotForCNodeOp false rootCap index depth st

set_option compiler.extract_closed false in
/-- **seL4's checks of a MakePool, in its order** (`decodeARMMMUInvocation`'s
`ARMASIDControlMakePool` case), answering the destination slot and the
pool-table slot: the table has a free slot (`targetSlotOccupied`, seL4's
`DeleteFirst`, otherwise), the untyped capability in `parent` names an 8 KiB
non-device untyped (`invalidCapability 1` otherwise), its slot has no derivation
child (`revocationRequired`, seL4's `RevokeFirst`, otherwise), the root names a
slot (`asidControlDstSlot`, its refusals), and the slot is empty
(`cspaceDstRefusal`, `targetSlotOccupied`); the pool takes the table's first
free slot (`asidControlPoolSlot`).  WS-SX SX53.2 part 8: then the window's
checks of the pool's carve (`untypedRetypeWindowRefusal`).  It reads the state
and writes nothing. -/
noncomputable def asidControlMakePoolChecks (parent : CSpaceAddr) (rootCap? : Option Capability)
    (index : SeLe4n.CPtr) (depth : Nat) (st : SystemState) :
    Except KernelError (CSpaceAddr × Nat) :=
  if !asidTableHasFreeSlot st then .error .targetSlotOccupied else
  match SystemState.lookupSlotCap st parent with
  | none => .error (.invalidCapability asidControlUntypedCapNumber)
  | some cap =>
    if !asidPoolUntypedAdmitted st cap then .error (.invalidCapability asidControlUntypedCapNumber)
    else if hasCdtChildren st parent then .error .revocationRequired
    else
      match asidControlDstSlot rootCap? index depth st with
      | .error e => .error e
      | .ok dst =>
        match cspaceDstRefusal dst st with
        | .error e => .error e
        | .ok () =>
          match untypedRetypeWindowRefusal st parent dst (.asidPool (asidControlPoolSlot st)) 1 with
          | some e => .error e
          | none => .ok (dst, asidControlPoolSlot st)

/-- **The id the pool object takes**: the first free id of the range the
untyped in `parent` lies in (`windowObjId`), read at the state the MakePool is
handed, the id the window's carve stores the pool at. -/
@[inline] def asidControlPoolObjId (st : SystemState) (parent : CSpaceAddr) : SeLe4n.ObjId :=
  windowObjId st.idPools (windowUntypedId st parent) 0

/-- **The pool table with pool object `oid` in slot `k`**, out of line, so the
state is handed over and the table written in place
(`AsidPoolTable.makePool`, seL4's `armKSASIDTable[i] = pool`). -/
@[noinline] def withAsidPoolMade (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) : SystemState :=
  { st with asidPools := st.asidPools.makePool k oid }

/-- **A MakePool's writes**, seL4's `performASIDControlInvocation`: the pool
object carved from the untyped in `parent` through the retype window
(`untypedRetypeWindowResult` of one `CarveRequest.asidPool`): the object stored
at the first free id of the untyped's range, recorded as the untyped's child,
the untyped capability's free index advanced past it (its region's size, seL4's
`MAX_FREE_INDEX`), the pool capability inserted into `dst` as a derivation child
of `parent` (`cteInsert`), and the id drawn; then the pool object named in slot
`k` of the table (`withAsidPoolMade`). -/
noncomputable def asidControlMakePoolPerform (parent dst : CSpaceAddr) (k : Nat) (st : SystemState) :
    SystemState :=
  withAsidPoolMade (untypedRetypeWindowResult parent dst (.asidPool k) 1 st) k
    (asidControlPoolObjId st parent)

/-- **`ARM_ASIDControl_MakePool`**: seL4's checks
(`asidControlMakePoolChecks`), then the writes (`asidControlMakePoolPerform`). -/
noncomputable def asidControlMakePool (parent : CSpaceAddr) (rootCap? : Option Capability)
    (index : SeLe4n.CPtr) (depth : Nat) : Kernel Unit := fun st =>
  match asidControlMakePoolChecks parent rootCap? index depth st with
  | .error e => .error e
  | .ok (dst, k) => .ok ((), asidControlMakePoolPerform parent dst k st)

/-- **What a successful MakePool consists of**: the checks' slots, and the
writes. -/
theorem asidControlMakePool_ok {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState}
    (h : asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    ∃ dst k, asidControlMakePoolChecks parent rootCap? index depth st = .ok (dst, k) ∧
      st' = asidControlMakePoolPerform parent dst k st := by
  unfold asidControlMakePool at h
  cases hC : asidControlMakePoolChecks parent rootCap? index depth st with
  | error e => rw [hC] at h; cases h
  | ok p =>
    obtain ⟨dst, k⟩ := p
    rw [hC] at h
    cases h
    exact ⟨dst, k, rfl, rfl⟩

/-- **What the checks answer**: the untyped capability in `parent` names a
8 KiB non-device untyped `u` whose slot has no derivation child; `dst` is the
slot the root names, an admitted destination; and `k` is the table's first free
slot. -/
theorem asidControlMakePoolChecks_ok {parent : CSpaceAddr} {rootCap? : Option Capability}
    {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState} {dst : CSpaceAddr} {k : Nat}
    (h : asidControlMakePoolChecks parent rootCap? index depth st = .ok (dst, k)) :
    ∃ (cap : Capability) (u : SeLe4n.ObjId) (ut : UntypedObject),
      SystemState.lookupSlotCap st parent = some cap ∧ cap.target = .object u ∧
      st.getUntyped? u = some ut ∧ ut.regionSize = asidPoolBytes ∧ ut.isDevice = false ∧
      hasCdtChildren st parent = false ∧
      asidControlDstSlot rootCap? index depth st = .ok dst ∧
      cspaceDstAdmitted dst st = true ∧
      k = asidControlPoolSlot st ∧ k < asidPoolCount ∧
      untypedRetypeWindowRefusal st parent dst (.asidPool k) 1 = none := by
  unfold asidControlMakePoolChecks at h
  by_cases hF : asidTableHasFreeSlot st = true
  · simp only [hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hL : SystemState.lookupSlotCap st parent with
    | none => rw [hL] at h; cases h
    | some cap =>
      rw [hL] at h
      simp only at h
      by_cases hU : asidPoolUntypedAdmitted st cap = true
      · simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hC : hasCdtChildren st parent = true
        · simp only [hC, ↓reduceIte] at h; cases h
        · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
          cases hD : asidControlDstSlot rootCap? index depth st with
          | error e => rw [hD] at h; cases h
          | ok d =>
            rw [hD] at h
            simp only at h
            cases hR : cspaceDstRefusal d st with
            | error e => rw [hR] at h; cases h
            | ok _ =>
              rw [hR] at h
              simp only at h
              cases hW : untypedRetypeWindowRefusal st parent d (.asidPool (asidControlPoolSlot st)) 1
                with
              | some e => rw [hW] at h; cases h
              | none =>
              rw [hW] at h
              simp only at h
              unfold asidPoolUntypedAdmitted at hU
              cases hT : cap.target with
              | object u =>
                rw [hT] at hU
                simp only at hU
                cases hG : st.getUntyped? u with
                | none => rw [hG] at hU; cases hU
                | some ut =>
                  rw [hG] at hU
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
                    Bool.not_true] at hU
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨cap, u, ut, rfl, hT, hG, regionSize_eq_asidPoolBytes_of_word hU.1, hU.2, by simpa using hC, rfl,
                    (cspaceDstRefusal_eq_ok_iff _ _).1 hR, rfl,
                    by simpa [asidTableHasFreeSlot] using hF, hW⟩
              | _ => all_goals (rw [hT] at hU; cases hU)
      · simp only [hU, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hF, Bool.not_false, ↓reduceIte] at h; cases h

/-- `withAsidPoolMade` writes the pool table alone. -/
@[simp] theorem withAsidPoolMade_objects (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).objects = st.objects := rfl

@[simp] theorem withAsidPoolMade_scheduler (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).scheduler = st.scheduler := rfl

@[simp] theorem withAsidPoolMade_machine (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).machine = st.machine := rfl

@[simp] theorem withAsidPoolMade_asidPools (st : SystemState) (k : Nat) (oid : SeLe4n.ObjId) :
    (withAsidPoolMade st k oid).asidPools = st.asidPools.makePool k oid := rfl

/-- **A successful MakePool, step by step**: the checks' facts, an admitted
window of one pool (`untypedRetypeWindowRefusal`), whose result is the pool's
carve (`untypedRetypeWindowResult`), and the table write naming the pool
object. -/
theorem asidControlMakePool_ok_decompose {parent : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState}
    (h : asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    ∃ (cap : Capability) (u : SeLe4n.ObjId) (ut : UntypedObject) (dst : CSpaceAddr) (k : Nat),
      SystemState.lookupSlotCap st parent = some cap ∧ cap.target = .object u ∧
      st.getUntyped? u = some ut ∧ ut.regionSize = asidPoolBytes ∧ ut.isDevice = false ∧
      hasCdtChildren st parent = false ∧
      asidControlDstSlot rootCap? index depth st = .ok dst ∧
      cspaceDstAdmitted dst st = true ∧
      k = asidControlPoolSlot st ∧ k < asidPoolCount ∧ st.asidPools.poolAt? k = none ∧
      untypedRetypeWindowRefusal st parent dst (.asidPool k) 1 = none ∧
      st' = withAsidPoolMade (untypedRetypeWindowResult parent dst (.asidPool k) 1 st) k
        (asidControlPoolObjId st parent) := by
  obtain ⟨dst, k, hC, rfl⟩ := asidControlMakePool_ok h
  obtain ⟨cap, u, ut, hL, hT, hG, hR, hDev, hCh, hD, hA, hK, hLt, hW⟩ :=
    asidControlMakePoolChecks_ok hC
  have hFree : st.asidPools.poolAt? k = none := hK ▸ asidControlPoolSlot_free (hK ▸ hLt)
  exact ⟨cap, u, ut, dst, k, hL, hT, hG, hR, hDev, hCh, hD, hA, hK, hLt, hFree, hW, rfl⟩

/-- **A successful MakePool is a retype window's steps, then the table write**,
on a store `retypeReady` holds of: the window of one pool is a chain of carves
at fresh ids and a draw (`untypedRetypeWindowResult_steps`), so every invariant
a single carve, the draw and a write of the table alone keep, the MakePool
keeps, as the `.untypedRetype` arm does (`untypedRetypeFromCap_chain`). -/
theorem asidControlMakePool_chain {parent : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st st' : SystemState}
    (hReady : st.retypeReady)
    (h : asidControlMakePool parent rootCap? index depth st = .ok ((), st')) :
    ∃ (s : SystemState) (k : Nat) (oid : SeLe4n.ObjId),
      RetypeWindowSteps st s ∧ st' = withAsidPoolMade s k oid := by
  obtain ⟨-, -, -, dst, k, -, -, -, -, -, -, -, -, -, -, -, hW, rfl⟩ :=
    asidControlMakePool_ok_decompose h
  exact ⟨_, k, _, untypedRetypeWindowResult_steps hReady hW, rfl⟩

/-- **What the pool's window does to the pools**, on a store `retypeReady`
holds of: it writes no slot of the table; the id it carves at
(`asidControlPoolObjId`, the untyped's first free id) held nothing and now holds
a pool object made for slot `k` with every entry empty
(`AsidPoolTable.freshPool`); and every other pool object reads as it did.  The
window of one pool is one carve, whose writes beside the new object are the
CNode writes, derivation links and a record only the proofs read, none a pool. -/
theorem asidPoolWindow_poolMade {parent dst : CSpaceAddr} {k : Nat} {st : SystemState}
    (hReady : st.retypeReady)
    (hW : untypedRetypeWindowRefusal st parent dst (.asidPool k) 1 = none) :
    (untypedRetypeWindowResult parent dst (.asidPool k) 1 st).asidPools = st.asidPools ∧
      st.objects[asidControlPoolObjId st parent]? = none ∧
      (untypedRetypeWindowResult parent dst (.asidPool k) 1 st).asidPoolAt?
        (asidControlPoolObjId st parent) =
        some { slot := k, entries := AsidPoolTable.freshPool asidPoolSize (SeLe4n.WordVec.fits_of_le (by decide)) } ∧
      ∀ o, o ≠ asidControlPoolObjId st parent →
        (untypedRetypeWindowResult parent dst (.asidPool k) 1 st).asidPoolAt? o = st.asidPoolAt? o := by
  obtain ⟨U, ut0, cap0, a0, hU, C, F⟩ :=
    untypedRetypeWindowRefusal_none_frame hReady.objectsInv hReady.bookkeeping hW
  have hWr := untypedRetypeWindowWrites_eq_carves_of_frame C 1 0 st cap0 rfl F
  have hOid : asidControlPoolObjId st parent = windowObjId st.idPools U 0 := by
    unfold asidControlPoolObjId; rw [hU]
  have hFresh : st.objects[windowObjId st.idPools U 0]? = none := F.fresh 0 (Nat.le_refl _) (by omega)
  have hInv := hReady.objectsInv
  -- the carve's writes, one by one
  generalize hI : windowObjId st.idPools U 0 = oid at hOid hFresh
  generalize hIdx : CarveRequest.carveIndex (CarveRequest.asidPool k) ut0
    (retypeFreeIndex st parent cap0) = idx
  have hP := untypedRetypePerformAt_eq (req := .asidPool k) (dst := retypeChildSlot dst 0)
    (childId := oid) F.lookup F.target F.untyped
  rw [hIdx] at hP
  have hEq : untypedRetypeWindowResult parent dst (.asidPool k) 1 st =
      { untypedRetypePerformAt parent (retypeChildSlot dst 0) oid (.asidPool k) st with
        idPools := drawObjIds st.idPools (windowUntypedId st parent) 1 } := by
    unfold untypedRetypeWindowResult
    rw [hU, hWr]; simp only [untypedRetypeWindowCarves]; rw [hI]
  have hS2 := storedState_objects (obj := (CarveRequest.asidPool k).object oid ut0 idx) hInv oid
  have hA2 := storedState_asidPools st oid ((CarveRequest.asidPool k).object oid ut0 idx)
  have hI2 := (storedState_tablesGrow (id := oid)
    (obj := (CarveRequest.asidPool k).object oid ut0 idx) hInv).objInv
  generalize storedState oid ((CarveRequest.asidPool k).object oid ut0 idx) st = s2
    at hS2 hI2 hA2 hP
  have hI3 := (storeCNodeWith_tablesGrow hI2 parent.cnode
    (·.setFreeIndex parent.slot (idx + (CarveRequest.asidPool k).size))).objInv
  have hA3 := storeCNodeWith_asidPools s2 parent.cnode
    (·.setFreeIndex parent.slot (idx + (CarveRequest.asidPool k).size))
  have hS3 := storeCNodeWith_asidPoolAt? hI2 parent.cnode
    (·.setFreeIndex parent.slot (idx + (CarveRequest.asidPool k).size))
  generalize s2.storeCNodeWith parent.cnode
    (·.setFreeIndex parent.slot (idx + (CarveRequest.asidPool k).size)) = s3 at hI3 hS3 hA3 hP
  have hS4 : ∀ x, ((CarveRequest.asidPool k).scrub s3 ut0 idx).asidPoolAt? x = s3.asidPoolAt? x :=
    SystemState.asidPoolAt?_of_objects_eq (CarveRequest.scrub_objects _ _ _ _)
  have hI4 : ((CarveRequest.asidPool k).scrub s3 ut0 idx).objects.invExt := by
    rw [CarveRequest.scrub_objects]; exact hI3
  have hA4 := (CarveRequest.scrub_ghostsKept s3 ut0 idx (.asidPool k)).asidPools
  generalize (CarveRequest.asidPool k).scrub s3 ut0 idx = s4 at hS4 hI4 hA4 hP
  have hI5 := (storeCNodeWith_tablesGrow hI4 (retypeChildSlot dst 0).cnode
    (·.insert (retypeChildSlot dst 0).slot ((CarveRequest.asidPool k).capability oid))).objInv
  have hA5 := storeCNodeWith_asidPools s4 (retypeChildSlot dst 0).cnode
    (·.insert (retypeChildSlot dst 0).slot ((CarveRequest.asidPool k).capability oid))
  have hS5 := storeCNodeWith_asidPoolAt? hI4 (retypeChildSlot dst 0).cnode
    (·.insert (retypeChildSlot dst 0).slot ((CarveRequest.asidPool k).capability oid))
  generalize s4.storeCNodeWith (retypeChildSlot dst 0).cnode
    (·.insert (retypeChildSlot dst 0).slot ((CarveRequest.asidPool k).capability oid)) = s5
    at hI5 hS5 hA5 hP
  have hS6 := (SystemState.cdtAddChild_reach s5 parent (retypeChildSlot dst 0) .retype).asidPoolAt?
    hI5
  have hT : (untypedRetypePerformAt parent (retypeChildSlot dst 0) oid (.asidPool k) st).asidPools =
      st.asidPools := by
    rw [hP]
    exact (SystemState.cdtAddChild_asidPools s5 parent (retypeChildSlot dst 0) .retype).trans
      (hA5.trans (hA4.trans (hA3.trans hA2)))
  have hAt : ∀ x, (untypedRetypePerformAt parent (retypeChildSlot dst 0) oid (.asidPool k) st).asidPoolAt? x =
      s2.asidPoolAt? x := fun x => by
    rw [hP]; exact (hS6 x).trans ((hS5 x).trans ((hS4 x).trans (hS3 x)))
  rw [hOid, hEq]
  refine ⟨hT, hFresh, ?_, fun o ho => ?_⟩
  · show (untypedRetypePerformAt parent (retypeChildSlot dst 0) oid (.asidPool k) st).asidPoolAt? oid = _
    rw [hAt]; unfold SystemState.asidPoolAt?; rw [hS2, ite_eq_left rfl]; rfl
  · show (untypedRetypePerformAt parent (retypeChildSlot dst 0) oid (.asidPool k) st).asidPoolAt? o = _
    rw [hAt]; unfold SystemState.asidPoolAt?; rw [hS2, ite_eq_right ho]

-- ============================================================================
-- The compiled MakePool: the checks as one word, the writes in place
-- ============================================================================

/-- **The checks of a MakePool whose slots are resolved, as one word**, read
before any write: the table has a free slot, `parent` holds a capability to a
8 KiB non-device untyped with no derivation child, `dst` is an admitted
destination, and (WS-SX SX53.2 part 8) the window admits the pool's carve, read
off its words (`untypedRetypeWindowRefusalCodeW` at the pool's kind code `10`).
An admitted MakePool is its writes (`asidControlMakePoolChecks_of_admitted`). -/
@[inline] def asidControlMakePoolAdmitted (parent dst : CSpaceAddr) (st : SystemState) : Bool :=
  asidTableHasFreeSlot st &&
  (match SystemState.lookupSlotCap st parent with
   | some cap => asidPoolUntypedAdmitted st cap && !hasCdtChildren st parent
   | none => false) &&
  cspaceDstAdmitted dst st &&
  (untypedRetypeWindowRefusalCodeW st parent dst 10 (asidControlPoolSlot st) 1 1).isNone

/-- The window's refusal of the pool's carve, read off its words, is the
window's refusal of the request. -/
theorem asidControlPoolWindowRefusal_eq (st : SystemState) (parent dst : CSpaceAddr) (k : Nat) :
    untypedRetypeWindowRefusalCodeW st parent dst 10 k 1 1 =
      untypedRetypeWindowRefusal st parent dst (.asidPool k) 1 :=
  (untypedRetypeWindowRefusalCodeW_eq st parent dst 10 k 1 (by decide)).trans
    (untypedRetypeWindowRefusalCode_eq_req st parent dst (.ofNat 0)
      SeLe4n.Kernel.Concurrency.bootCoreId (.asidPool k) 1)

/-- **An admitted MakePool's checks answer its destination and its slot.** -/
theorem asidControlMakePoolChecks_of_admitted {parent dst : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState}
    (hD : asidControlDstSlot rootCap? index depth st = .ok dst)
    (hA : asidControlMakePoolAdmitted parent dst st = true) :
    asidControlMakePoolChecks parent rootCap? index depth st =
      .ok (dst, asidControlPoolSlot st) := by
  unfold asidControlMakePoolAdmitted at hA
  simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨⟨hF, hP⟩, hDst⟩, hWin⟩ := hA
  rw [asidControlPoolWindowRefusal_eq, Option.isNone_iff_eq_none] at hWin
  unfold asidControlMakePoolChecks
  simp only [hF, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hL : SystemState.lookupSlotCap st parent with
  | none => rw [hL] at hP; cases hP
  | some cap =>
    rw [hL] at hP
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hP
    obtain ⟨hU, hC⟩ := hP
    simp only [hU, hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD,
      (cspaceDstRefusal_eq_ok_iff dst st).2 hDst, hWin]

/-- **The refusal of a MakePool whose slots are resolved**, read in place: the
first of seL4's checks that fails, in its order (`asidControlMakePoolChecks`),
on the untyped's slot `parent` and the destination `dst` the walks resolved.
It builds no `Except`, no slot pair and no capability `Option`, so a refused
MakePool allocates nothing; it is the checks' refusal whenever the admission
fails (`asidControlMakePoolChecks_of_refused`). -/
@[inline] def asidControlMakePoolRefusal (parent dst : CSpaceAddr) (st : SystemState) :
    KernelError :=
  if !asidTableHasFreeSlot st then .targetSlotOccupied else
    if !(match SystemState.lookupSlotCap st parent with
      | none => false
      | some cap => asidPoolUntypedAdmitted st cap) then
      .invalidCapability asidControlUntypedCapNumber
    else if hasCdtChildren st parent then .revocationRequired
    else if cspaceDstAdmitted dst st then
      -- WS-SX SX53.2 part 8: the window's refusal of the pool's carve, read off
      -- its words; an admitted window is no refusal and is not reached here.
      match untypedRetypeWindowRefusalCodeW st parent dst 10 (asidControlPoolSlot st) 1 1 with
      | some e => e
      | none => .targetSlotOccupied
    else
      -- `cspaceDstRefusal`'s refusals, read in place: the destination is not
      -- admitted, so an addressable slot of a CNode is occupied.
      match st.getCNode? dst.cnode with
      | some cn => if !cn.slotAddressable dst.slot then .invalidArgument 0 else .targetSlotOccupied
      | none => .objectNotFound

/-- **A refused MakePool's checks answer its refusal**: with the destination
resolved, a MakePool the admission refuses is refused by the checks with
`asidControlMakePoolRefusal`. -/
theorem asidControlMakePoolChecks_of_refused {parent dst : CSpaceAddr}
    {rootCap? : Option Capability} {index : SeLe4n.CPtr} {depth : Nat} {st : SystemState}
    (hD : asidControlDstSlot rootCap? index depth st = .ok dst)
    (hA : asidControlMakePoolAdmitted parent dst st = false) :
    asidControlMakePoolChecks parent rootCap? index depth st =
      .error (asidControlMakePoolRefusal parent dst st) := by
  unfold asidControlMakePoolAdmitted at hA
  unfold asidControlMakePoolChecks asidControlMakePoolRefusal
  cases hF : asidTableHasFreeSlot st with
  | false => rfl
  | true =>
    simp only [hF, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA ⊢
    cases hL : SystemState.lookupSlotCap st parent with
    | none => rfl
    | some cap =>
      rw [hL] at hA
      simp only at hA ⊢
      by_cases hU : asidPoolUntypedAdmitted st cap = true
      case neg => simp only [Bool.not_eq_true] at hU; simp only [hU, Bool.not_false, ↓reduceIte]
      case pos =>
        simp only [hU, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        cases hC : hasCdtChildren st parent with
        | true => rfl
        | false =>
          simp only [hC, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hD]
            at hA ⊢
          cases hDA : cspaceDstAdmitted dst st with
          | true =>
            simp only [hDA, Bool.true_and, ↓reduceIte, (cspaceDstRefusal_eq_ok_iff dst st).2 hDA,
              asidControlPoolWindowRefusal_eq] at hA ⊢
            cases hW : untypedRetypeWindowRefusal st parent dst
                (.asidPool (asidControlPoolSlot st)) 1 with
            | none => simp [hW] at hA
            | some e => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold cspaceDstAdmitted at hDA
            unfold cspaceDstRefusal
            cases hN : st.getCNode? dst.cnode with
            | none => rfl
            | some cn =>
              simp only [hN] at hDA ⊢
              cases hS : cn.slotAddressable dst.slot <;> cases hK : cn.lookup dst.slot <;>
                simp_all

/-- **A MakePool's writes on its slots' words**, the pool-table slot read
first, before any write (`asidControlPoolSlot`), so the live arm builds no
address record ahead of the writes. -/
noncomputable def asidControlMakePoolPerformAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let k := asidControlPoolSlot st
  asidControlMakePoolPerform ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ k st

/-- WS-SX SX53.2 part 8: **a MakePool's writes as compiled**: the pool-table
slot and the pool's id read first, then the window's carve of the pool read off
its words (`untypedRetypeWindowResultCodeW` at kind code `10` and the slot as its
size word), so no request is built, and the table write
(`asidControlMakePoolPerformAt_eq_code`). -/
def asidControlMakePoolPerformCode (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : SystemState :=
  let k := asidControlPoolSlot st
  let oid := asidControlPoolObjId st ⟨parentCnode, parentSlot⟩
  withAsidPoolMade
    (untypedRetypeWindowResultCodeW parentCnode parentSlot dstCnode dstSlot 10 k (.ofNat 0) SeLe4n.Kernel.Concurrency.bootCoreId 1 1
      st) k oid

@[csimp] theorem asidControlMakePoolPerformAt_eq_code :
    @asidControlMakePoolPerformAt = @asidControlMakePoolPerformCode := by
  funext pc ps dc ds st
  unfold asidControlMakePoolPerformAt asidControlMakePoolPerformCode asidControlMakePoolPerform
  dsimp only
  rw [show untypedRetypeWindowResultCodeW pc ps dc ds 10 (asidControlPoolSlot st) (.ofNat 0)
        SeLe4n.Kernel.Concurrency.bootCoreId 1 1 st
      = untypedRetypeWindowResult ⟨pc, ps⟩ ⟨dc, ds⟩ (.asidPool (asidControlPoolSlot st)) 1 st from
    (untypedRetypeWindowResultCodeW_eq pc ps dc ds 10 (asidControlPoolSlot st) (.ofNat 0)
      SeLe4n.Kernel.Concurrency.bootCoreId 1 st (by decide)).trans
    (untypedRetypeWindowResultCode_eq ⟨pc, ps⟩ ⟨dc, ds⟩ (.ofNat 0) SeLe4n.Kernel.Concurrency.bootCoreId
      (.asidPool (asidControlPoolSlot st)) 1 st)]

/-- `asidControlMakePoolRefusal` on the slots' words. -/
@[inline] def asidControlMakePoolRefusalAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : KernelError :=
  asidControlMakePoolRefusal ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ st

/-- `asidControlMakePoolAdmitted` on the slots' words. -/
def asidControlMakePoolAdmittedAt (parentCnode : SeLe4n.ObjId) (parentSlot : SeLe4n.Slot)
    (dstCnode : SeLe4n.ObjId) (dstSlot : SeLe4n.Slot) (st : SystemState) : Bool :=
  asidControlMakePoolAdmitted ⟨parentCnode, parentSlot⟩ ⟨dstCnode, dstSlot⟩ st

/-- `asidControlDstSlot` in continuation form: the walk is
`lookupSlotForCNodeOpK`'s, so a refusal is handed to `onErr` where it is made
and nothing reaches the out-of-line lookup (`asidControlDstSlotK_eq`). -/
@[inline] def asidControlDstSlotK {α : Type} (rootCap? : Option Capability)
    (index : SeLe4n.CPtr) (depth : Nat) (st : SystemState) (onErr : KernelError → α)
    (onOk : CSpaceAddr → α) : α :=
  match rootCap? with
  | none => onErr (.failedLookupOfWords false 1 0 0 0)
  | some rootCap =>
    lookupSlotForCNodeOpK false rootCap index depth st onErr (fun c s => onOk ⟨c, s⟩)

theorem asidControlDstSlotK_eq {α : Type} (rootCap? : Option Capability)
    (index : SeLe4n.CPtr) (depth : Nat) (st : SystemState) (onErr : KernelError → α)
    (onOk : CSpaceAddr → α) :
    asidControlDstSlotK rootCap? index depth st onErr onOk =
      match asidControlDstSlot rootCap? index depth st with
      | .error e => onErr e
      | .ok dst => onOk dst := by
  unfold asidControlDstSlotK asidControlDstSlot
  cases rootCap? with
  | none => exact congrArg onErr (KernelError.failedLookupOfWords_word false .invalidRoot)
  | some rootCap =>
    dsimp only
    rw [lookupSlotForCNodeOpK_eq]
    cases lookupSlotForCNodeOp false rootCap index depth st <;> rfl

/-- **seL4's first three checks of a MakePool**, in its order: the table has a
free slot, the untyped capability is admitted, and its slot has no derivation
child; `rest` answers when all three pass. -/
@[inline] def asidControlMakePoolHeadRefusal (parent : CSpaceAddr) (st : SystemState)
    (rest : Unit → KernelError) : KernelError :=
  if !asidTableHasFreeSlot st then .targetSlotOccupied else
  match SystemState.lookupSlotCap st parent with
  | none => .invalidCapability asidControlUntypedCapNumber
  | some cap =>
    if !asidPoolUntypedAdmitted st cap then .invalidCapability asidControlUntypedCapNumber
    else if hasCdtChildren st parent then .revocationRequired
    else rest ()

set_option compiler.extract_closed false in
/-- **The checks' refusal, read in place**: what `asidControlMakePoolChecks`
answers when it refuses, and `illegalState` when it admits.  seL4's checks run
in its order: the table, the untyped capability and its derivations first, then
the destination walk (`asidControlDstSlotK`), whose refusal is handed on where
it is made; a destination that resolves is answered by the admission and the
refusal read off words (`asidControlMakePoolAdmittedAt` out of line,
`asidControlMakePoolRefusalAt` inline, so its refusal reaches the report as
words, as the retype window's does), so no request and no refusal value is
built (`asidControlMakePoolChecksRefusal_eq`). -/
@[inline] def asidControlMakePoolChecksRefusal (parent : CSpaceAddr)
    (rootCap? : Option Capability) (index : SeLe4n.CPtr) (depth : Nat) (st : SystemState) :
    KernelError :=
  -- The root is matched first, where it is read, so no capability is built to
  -- carry across seL4's first three checks.
  match rootCap? with
  | none => asidControlMakePoolHeadRefusal parent st fun _ => .failedLookupOfWords false 1 0 0 0
  | some rootCap =>
    asidControlMakePoolHeadRefusal parent st fun _ =>
      lookupSlotForCNodeOpK false rootCap index depth st id fun c s =>
        if asidControlMakePoolAdmittedAt parent.cnode parent.slot c s st then .illegalState
        else asidControlMakePoolRefusalAt parent.cnode parent.slot c s st

/-- **The checks' refusal read in place is the checks' answer.** -/
theorem asidControlMakePoolChecksRefusal_eq (parent : CSpaceAddr)
    (rootCap? : Option Capability) (index : SeLe4n.CPtr) (depth : Nat) (st : SystemState) :
    asidControlMakePoolChecksRefusal parent rootCap? index depth st =
      match asidControlMakePoolChecks parent rootCap? index depth st with
      | .error e => e
      | .ok _ => .illegalState := by
  have hHead : asidControlMakePoolChecksRefusal parent rootCap? index depth st =
      asidControlMakePoolHeadRefusal parent st fun _ =>
        asidControlDstSlotK rootCap? index depth st id fun dst =>
          if asidControlMakePoolAdmittedAt parent.cnode parent.slot dst.cnode dst.slot st then
            .illegalState
          else asidControlMakePoolRefusalAt parent.cnode parent.slot dst.cnode dst.slot st := by
    unfold asidControlMakePoolChecksRefusal asidControlDstSlotK
    cases rootCap? <;> rfl
  rw [hHead]
  unfold asidControlMakePoolHeadRefusal
  cases hF : asidTableHasFreeSlot st
  · unfold asidControlMakePoolChecks; simp [hF]
  · cases hC : SystemState.lookupSlotCap st parent with
    | none => unfold asidControlMakePoolChecks; simp [hF, hC]
    | some cap =>
      cases hU : asidPoolUntypedAdmitted st cap
      · unfold asidControlMakePoolChecks; simp [hF, hC, hU]
      · cases hK : hasCdtChildren st parent
        · simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, asidControlDstSlotK_eq]
          cases hD : asidControlDstSlot rootCap? index depth st with
          | error e => unfold asidControlMakePoolChecks; simp [hF, hC, hU, hK, hD]
          | ok dst =>
            simp only [asidControlMakePoolAdmittedAt, asidControlMakePoolRefusalAt]
            change (if asidControlMakePoolAdmitted parent dst st = true then KernelError.illegalState
              else asidControlMakePoolRefusal parent dst st) = _
            cases hA : asidControlMakePoolAdmitted parent dst st with
            | true => rw [asidControlMakePoolChecks_of_admitted hD hA]; rfl
            | false => rw [asidControlMakePoolChecks_of_refused hD hA]; rfl
        · unfold asidControlMakePoolChecks; simp [hF, hC, hU, hK]

end SeLe4n.Kernel.Architecture
