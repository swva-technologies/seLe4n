-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Operations.CarvedObjectErase
import SeLe4n.Kernel.Architecture.AsidPoolAssign

/-!
# An ASID pool's delete (WS-SX SX53.4)

seL4's `deleteASIDPool`: when the last capability to an ASID pool is deleted,
every ASID the pool binds has its translations invalidated, the pool table's
slot is freed and the pool object leaves the store.  No address space is
written: a root the pool bound keeps its ASID and becomes stale, which every
path acting through an ASID already refuses (`releasedAsid`,
`proofLayerInvariantBundle.staleRootUnusable`).

Each bound ASID costs one recorded write (`PhysicalWrite.invalidateAsid`) and
its acknowledged round (`asidReleaseRound`), so a pool's delete records at most
`asidPoolSize` writes.  It is one unit of the delete loop, with no preemption
point inside it, as in seL4.

The entries are read from the state at each step (`asidPoolEntryWordAt`), and
the delete is handed the pool's slot as a number (`asidPoolSlotOf`), so no pool
read before the loop stays live while the ledger and the table are written in
place.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **Entry `i` of the pool at `id`, read from the state as its word**: `0`
when `id` holds no pool or `i` is past the pool's last entry. -/
@[inline] def asidPoolEntryWordAt (st : SystemState) (id : SeLe4n.ObjId) (i : Nat) : UInt64 :=
  match st.asidPoolAt? id with
  | some p => if h : i < asidPoolSize then p.entries[i] else 0
  | none => 0

/-- **A pool's slot, read out of line** as a number: what a pool's delete takes
in place of the pool, so the pool itself is not live while the state is handed
over. -/
@[noinline] def asidPoolSlotOf (p : AsidPool) : Nat := p.slot

/-- **One entry of a pool's delete** (seL4's `deleteASIDPool` loop body): an
entry `i` that binds a root has its ASID's invalidation recorded after the
writes still owed and its round posted (`asidReleaseRound`); an empty entry,
and `ASID.invalid` (the first entry of slot `0`, which binds nothing), owe
nothing. -/
@[inline] def asidPoolReleaseStep (executingCore : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (slot i : Nat) (st : SystemState) : SystemState :=
  if asidPoolEntryWordAt st id i = 0 then st else
  let a := Architecture.asidPoolEntry slot i
  if a = SeLe4n.ASID.invalid then st else
  asidReleaseRound executingCore a
    (st.recordPhysicalWrite (Architecture.PhysicalWrite.invalidateAsid a))

/-- **Entries `i`, `i + 1`, … of the pool's delete, `n` of them.** -/
noncomputable def asidPoolReleaseLoop (executingCore : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (slot : Nat) : Nat → Nat → SystemState → SystemState
  | 0, _, st => st
  | n + 1, i, st => asidPoolReleaseLoop executingCore id slot n (i + 1)
      (asidPoolReleaseStep executingCore id slot i st)

/-- **Every entry of the pool's delete**, from the first: seL4's loop over the
pool's `asidPoolSize` entries. -/
noncomputable def asidPoolRelease (executingCore : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (slot : Nat) (st : SystemState) : SystemState :=
  asidPoolReleaseLoop executingCore id slot asidPoolSize 0 st

/-- **The pool's delete loop as compiled**: entries `i`, `i + 1`, … to the
pool's end, the counter a 16-bit word, so a trip does no `Nat` arithmetic
(`asidPoolReleaseWordLoop_eq`). -/
def asidPoolReleaseWordLoop (executingCore : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (slot : Nat) (i : UInt16) (st : SystemState) : SystemState :=
  if h : i < 512 then
    asidPoolReleaseWordLoop executingCore id slot (i + 1)
      (asidPoolReleaseStep executingCore id slot i.toNat st)
  else st
  termination_by 512 - i.toNat
  decreasing_by
    have h1 : i.toNat < 512 := UInt16.lt_iff_toNat_lt.mp h
    rw [SeLe4n.word16_succ_toNat (by omega)]; omega

/-- The word loop from entry `i` is the loop over the rest of the pool. -/
theorem asidPoolReleaseWordLoop_eq (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat) :
    ∀ (n i : Nat) (st : SystemState), i + n = asidPoolSize →
      asidPoolReleaseWordLoop ec id slot (UInt16.ofNat i) st = asidPoolReleaseLoop ec id slot n i st
  | 0, i, st, h => by
    have hi : i = 512 := h
    subst hi
    unfold asidPoolReleaseWordLoop; rfl
  | n + 1, i, st, h => by
    have h' : i + (n + 1) = 512 := h
    have hN : (UInt16.ofNat i).toNat = i := SeLe4n.word16_toNat_ofNat (by omega)
    have hw : UInt16.ofNat i < 512 := by
      rw [UInt16.lt_iff_toNat_lt, hN]; show i < 512; omega
    unfold asidPoolReleaseWordLoop
    rw [dite_eq_left hw, hN, SeLe4n.word16_ofNat_succ]
    exact asidPoolReleaseWordLoop_eq ec id slot n (i + 1) _ (by show _ = 512; omega)

/-- The pool's delete loop as compiled, over the whole pool. -/
def asidPoolReleaseW (executingCore : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat)
    (st : SystemState) : SystemState :=
  asidPoolReleaseWordLoop executingCore id slot 0 st

@[csimp] theorem asidPoolRelease_eq_word : @asidPoolRelease = @asidPoolReleaseW := by
  funext ec id slot st
  exact (asidPoolReleaseWordLoop_eq ec id slot asidPoolSize 0 st (Nat.zero_add _)).symm

/-- **Slot `k` of the pool table freed**, out of line, so the state is handed
over and the table written in place (`AsidPoolTable.clearSlot`). -/
@[noinline] def withAsidPoolCleared (st : SystemState) (k : Nat) : SystemState :=
  { st with asidPools := st.asidPools.clearSlot k }

/-- WS-SX SX53.4: **the delete of the pool at `id`, made for table slot
`slot`**, seL4's `deleteASIDPool`: while the table's slot still names the pool,
every entry's ASID released (`asidPoolRelease`) and the slot freed
(`withAsidPoolCleared`); then the pool object leaves the store
(`withObjectErased`). -/
def deleteAsidPoolAt (executingCore : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (slot : Nat) (st : SystemState) : SystemState :=
  withObjectErased
    (if st.asidPools.poolWord slot == asidEntryWord id then
      withAsidPoolCleared (asidPoolRelease executingCore id slot st) slot
    else st) id

/-- WS-SX SX53.4: **the final delete of the ASID pool at `id`**, the identity at
a key holding no pool. -/
noncomputable def deleteAsidPool (executingCore : Concurrency.CoreId) (id : SeLe4n.ObjId)
    (st : SystemState) : SystemState :=
  match st.asidPoolAt? id with
  | some p => deleteAsidPoolAt executingCore id p.slot st
  | none => st

-- ============================================================================
-- What the pool's delete writes
-- ============================================================================

/-- **One entry of the delete writes the ledger and the TLB state alone.** -/
theorem asidPoolReleaseStep_eq_with (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot i : Nat)
    (st : SystemState) : ∃ l d t v sd, asidPoolReleaseStep ec id slot i st =
      { st with physicalWrites := l, physicalWritesDrained := d, tlb := t, perCoreTlb := v,
                tlbShootdown := sd } := by
  unfold asidPoolReleaseStep
  split
  · exact ⟨_, _, _, _, _, rfl⟩
  · dsimp only
    split
    · exact ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨t, v, sd, h⟩ := asidReleaseRound_eq_with ec (Architecture.asidPoolEntry slot i)
        (st.recordPhysicalWrite
          (Architecture.PhysicalWrite.invalidateAsid (Architecture.asidPoolEntry slot i)))
      rw [h]
      exact ⟨_, _, t, v, sd, rfl⟩

/-- **The delete loop writes the ledger and the TLB state alone.** -/
theorem asidPoolReleaseLoop_eq_with (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat) :
    ∀ (n i : Nat) (st : SystemState), ∃ l d t v sd, asidPoolReleaseLoop ec id slot n i st =
      { st with physicalWrites := l, physicalWritesDrained := d, tlb := t, perCoreTlb := v,
                tlbShootdown := sd }
  | 0, _, st => ⟨_, _, _, _, _, rfl⟩
  | n + 1, i, st => by
    obtain ⟨l, d, t, v, sd, h⟩ := asidPoolReleaseStep_eq_with ec id slot i st
    obtain ⟨l', d', t', v', sd', h'⟩ :=
      asidPoolReleaseLoop_eq_with ec id slot n (i + 1) (asidPoolReleaseStep ec id slot i st)
    refine ⟨l', d', t', v', sd', ?_⟩
    rw [asidPoolReleaseLoop, h', h]

/-- **The pool's release writes the ledger and the TLB state alone.** -/
theorem asidPoolRelease_eq_with (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat)
    (st : SystemState) : ∃ l d t v sd, asidPoolRelease ec id slot st =
      { st with physicalWrites := l, physicalWritesDrained := d, tlb := t, perCoreTlb := v,
                tlbShootdown := sd } :=
  asidPoolReleaseLoop_eq_with ec id slot asidPoolSize 0 st

/-- **What the pool's delete writes**: the ledger, the TLB state and, while the
table's slot names the pool, that slot freed; then the pool erased. -/
theorem deleteAsidPoolAt_eq_with (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat)
    (st : SystemState) : ∃ l d t v sd, deleteAsidPoolAt ec id slot st =
      withObjectErased
        { st with physicalWrites := l, physicalWritesDrained := d, tlb := t, perCoreTlb := v,
                  tlbShootdown := sd,
                  asidPools := if st.asidPools.poolWord slot == asidEntryWord id then
                    st.asidPools.clearSlot slot else st.asidPools } id := by
  unfold deleteAsidPoolAt
  split
  · next hH =>
    obtain ⟨l, d, t, v, sd, h⟩ := asidPoolRelease_eq_with ec id slot st
    refine ⟨l, d, t, v, sd, ?_⟩
    rw [h]; rfl
  · next hH =>
    refine ⟨st.physicalWrites, st.physicalWritesDrained, st.tlb, st.perCoreTlb, st.tlbShootdown, ?_⟩
    rfl

section fields
variable (ec : Concurrency.CoreId) (id : SeLe4n.ObjId) (slot : Nat) (st : SystemState)

@[simp] theorem deleteAsidPoolAt_objects :
    (deleteAsidPoolAt ec id slot st).objects = st.objects.erase id := by
  obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec id slot st; rw [h]; rfl

@[simp] theorem deleteAsidPoolAt_idPools :
    (deleteAsidPoolAt ec id slot st).idPools = returnObjId st.idPools id := by
  obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec id slot st; rw [h]; rfl

@[simp] theorem deleteAsidPoolAt_scheduler :
    (deleteAsidPoolAt ec id slot st).scheduler = st.scheduler := by
  obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec id slot st; rw [h]; rfl

@[simp] theorem deleteAsidPoolAt_machine :
    (deleteAsidPoolAt ec id slot st).machine = st.machine := by
  obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec id slot st; rw [h]; rfl

@[simp] theorem deleteAsidPoolAt_cdt :
    (deleteAsidPoolAt ec id slot st).cdt = st.cdt := by
  obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec id slot st; rw [h]; rfl

@[simp] theorem deleteAsidPoolAt_globalVSpaceRoot :
    (deleteAsidPoolAt ec id slot st).globalVSpaceRoot = st.globalVSpaceRoot := by
  obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec id slot st; rw [h]; rfl

theorem deleteAsidPoolAt_asidPools :
    (deleteAsidPoolAt ec id slot st).asidPools =
      if st.asidPools.poolWord slot == asidEntryWord id then st.asidPools.clearSlot slot
      else st.asidPools := by
  obtain ⟨_, _, _, _, _, h⟩ := deleteAsidPoolAt_eq_with ec id slot st; rw [h]; rfl

end fields

-- ============================================================================
-- What the pool's delete unbinds
-- ============================================================================

/-- An ASID is entry `a.entryIndex` of pool `a.poolSlot`. -/
theorem asidPoolEntry_self (a : SeLe4n.ASID) :
    Architecture.asidPoolEntry a.poolSlot a.entryIndex = a := by
  have h : a.poolSlot * asidPoolSize + a.entryIndex = a.val := by
    rw [SeLe4n.ASID.poolSlot_eq, SeLe4n.ASID.entryIndex_eq]
    exact Nat.div_add_mod' a.val asidPoolSize
  have hLt : a.val < 65536 := a.word.toNat_lt
  apply SeLe4n.ASID.ext
  rw [Architecture.asidPoolEntry_eq, h, SeLe4n.ASID.val_ofNat hLt]

/-- **No address space is read differently**: the pool's delete erases a pool,
which no root lookup reads. -/
theorem deleteAsidPoolAt_getVSpaceRoot? {ec : Concurrency.CoreId} {id : SeLe4n.ObjId}
    {slot : Nat} {st : SystemState} {p : AsidPool} (hP : st.asidPoolAt? id = some p)
    (hInv : st.objects.invExt) (oid : SeLe4n.ObjId) :
    (deleteAsidPoolAt ec id slot st).getVSpaceRoot? oid = st.getVSpaceRoot? oid := by
  unfold SystemState.getVSpaceRoot?
  rw [deleteAsidPoolAt_objects]
  by_cases h : id = oid
  · subst h
    rw [ObjectStore.getElem?_erase_self _ _ hInv]
    unfold SystemState.asidPoolAt? at hP
    split at hP
    · next hO => rw [hO]
    · cases hP
  · rw [ObjectStore.getElem?_erase_ne _ _ _ (fun hb => h (eq_of_beq hb)) hInv]

/-- **Slot `k`'s binding array after the pool's delete**: none at the pool's
own slot while the table named the pool there, and as before everywhere else
(only that slot can read the pool, `asidPoolView`). -/
theorem deleteAsidPoolAt_asidPoolView {ec : Concurrency.CoreId} {id : SeLe4n.ObjId}
    {st : SystemState} {p : AsidPool} (hP : st.asidPoolAt? id = some p)
    (hInv : st.objects.invExt) (k : Nat) :
    (deleteAsidPoolAt ec id p.slot st).asidPoolView k =
      if k = p.slot ∧ st.asidPools.poolWord p.slot = asidEntryWord id then none
      else st.asidPoolView k := by
  have hO : ∀ oid, (deleteAsidPoolAt ec id p.slot st).asidPoolAt? oid =
      if oid = id then none else st.asidPoolAt? oid := by
    intro oid
    unfold SystemState.asidPoolAt?
    rw [deleteAsidPoolAt_objects]
    by_cases h : oid = id
    · subst h; rw [ObjectStore.getElem?_erase_self _ _ hInv, ite_eq_left rfl]
    · rw [ObjectStore.getElem?_erase_ne _ _ _ (fun hb => h (eq_of_beq hb).symm) hInv, ite_eq_right h]
  unfold SystemState.asidPoolView
  rw [deleteAsidPoolAt_asidPools]
  by_cases hH : st.asidPools.poolWord p.slot = asidEntryWord id
  · rw [ite_eq_left (beq_iff_eq.mpr hH), AsidPoolTable.poolAt?_clearSlot]
    by_cases hk : k = p.slot
    · subst hk; rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hH⟩]
    · rw [ite_eq_right (Ne.symm hk), ite_eq_right (fun h => hk h.1)]
      cases hK : st.asidPools.poolAt? k with
      | none => rfl
      | some oid =>
        dsimp only
        rw [hO]
        by_cases ho : oid = id
        · subst ho; rw [ite_eq_left rfl, hP]; dsimp only; rw [ite_eq_right (Ne.symm hk)]
        · rw [ite_eq_right ho]
  · rw [ite_eq_right (fun hb => hH (beq_iff_eq.mp hb)), ite_eq_right (fun h => hH h.2)]
    cases hK : st.asidPools.poolAt? k with
    | none => rfl
    | some oid =>
      dsimp only
      rw [hO]
      by_cases ho : oid = id
      · subst ho
        rw [ite_eq_left rfl, hP]; dsimp only
        by_cases hk : p.slot = k
        · subst hk
          exfalso; apply hH
          unfold AsidPoolTable.poolAt? at hK
          exact ((asidEntryRoot?_eq_some_iff).mp hK).2
        · rw [ite_eq_right hk]
      · rw [ite_eq_right ho]

/-- **The pool's delete binds no ASID anew.** -/
theorem deleteAsidPoolAt_asidLookup_sub {ec : Concurrency.CoreId} {id : SeLe4n.ObjId}
    {st : SystemState} {p : AsidPool} (hP : st.asidPoolAt? id = some p)
    (hInv : st.objects.invExt) (a : SeLe4n.ASID) (o : SeLe4n.ObjId)
    (h : (deleteAsidPoolAt ec id p.slot st).asidLookup a = some o) :
    st.asidLookup a = some o := by
  unfold SystemState.asidLookup at h ⊢
  rw [deleteAsidPoolAt_asidPoolView hP hInv] at h
  by_cases hI : a = SeLe4n.ASID.invalid
  · rw [ite_eq_left hI] at h; cases h
  rw [ite_eq_right hI] at h ⊢
  by_cases hC : a.poolSlot = p.slot ∧ st.asidPools.poolWord p.slot = asidEntryWord id
  · rw [ite_eq_left hC] at h; cases h
  · rw [ite_eq_right hC] at h; exact h

/-- **Every ASID resolves as before the pool's delete**, except one of the
pool's own slot while the table named the pool there, which resolves to
nothing. -/
theorem deleteAsidPoolAt_resolveAsidRoot {ec : Concurrency.CoreId} {id : SeLe4n.ObjId}
    {st : SystemState} {p : AsidPool} (hP : st.asidPoolAt? id = some p)
    (hInv : st.objects.invExt) (a : SeLe4n.ASID) :
    Architecture.resolveAsidRoot (deleteAsidPoolAt ec id p.slot st) a =
      if a.poolSlot = p.slot ∧ st.asidPools.poolWord p.slot = asidEntryWord id then none
      else Architecture.resolveAsidRoot st a := by
  unfold Architecture.resolveAsidRoot SystemState.asidLookup
  rw [deleteAsidPoolAt_asidPoolView hP hInv]
  by_cases hI : a = SeLe4n.ASID.invalid
  · simp [hI]
  simp only [hI, ↓reduceIte]
  by_cases hC : a.poolSlot = p.slot ∧ st.asidPools.poolWord p.slot = asidEntryWord id
  · rw [ite_eq_left hC, ite_eq_left hC]
  · rw [ite_eq_right hC, ite_eq_right hC]
    cases st.asidPoolView a.poolSlot with
    | none => rfl
    | some e =>
      dsimp only
      cases e.root? a with
      | none => rfl
      | some oid => dsimp only; rw [deleteAsidPoolAt_getVSpaceRoot? hP hInv]

/-- **An ASID that resolved through the pool's own slot is bound by one of its
entries**: the entry's word is not empty. -/
theorem asidPoolEntryWordAt_ne_zero_of_resolve {st : SystemState} {id : SeLe4n.ObjId}
    {p : AsidPool} (hP : st.asidPoolAt? id = some p) {a : SeLe4n.ASID}
    {rid : SeLe4n.ObjId} {r : VSpaceRoot}
    (hS : a.poolSlot = p.slot) (hH : st.asidPools.poolWord p.slot = asidEntryWord id)
    (hR : Architecture.resolveAsidRoot st a = some (rid, r)) :
    asidPoolEntryWordAt st id a.entryIndex ≠ 0 := by
  obtain ⟨hL, -⟩ := Architecture.resolveAsidRoot_some_implies_obj st a rid r hR
  have hI := Architecture.resolveAsidRoot_some_ne_invalid hR
  rw [SystemState.asidLookup_eq_entryWord] at hL
  intro h0
  have hW : st.asidEntryWordAt a = 0 := by
    unfold SystemState.asidEntryWordAt
    rw [ite_eq_right hI, hS]
    unfold AsidPoolTable.poolAt?
    rw [hH]
    unfold asidEntryRoot?
    by_cases hz : asidEntryWord id = 0
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz]
      dsimp only
      rw [show (⟨asidEntryWord id⟩ : SeLe4n.ObjId) = id from rfl, hP]
      dsimp only
      rw [ite_eq_left rfl]
      unfold asidPoolEntryWordAt at h0
      rw [hP] at h0
      dsimp only at h0
      rw [dite_eq_left a.entryIndex_lt] at h0
      exact h0
  rw [hW] at hL
  cases hL

end SeLe4n.Kernel
