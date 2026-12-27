-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.Lifecycle.Operations.RetypeWindowAdmission
import SeLe4n.Kernel.Lifecycle.Operations.UntypedReset

/-!
# The retype's reset, as steps a proof can follow

WS-UC UC8.  A retype through an untyped capability with no derivation child
first resets the untyped (`untypedRetypeReset`, seL4's `resetUntypedCap`).
Its writes are of two kinds, and a proof about the retype follows them one at
a time (`RetypeResetSteps`):

* a chunk's bytes cleared, the model's memory and one ledger entry
  (`untypedResetClear`), which writes no object;
* the capability's free index lowered (`setCapFreeIndex`), at a slot that holds
  a capability naming an untyped and has no derivation child.

An invariant kept by both is kept by the reset (`RetypeResetSteps.preserves`).
The window's carves then start from the state the reset leaves, from the same
checks the window made before it (`RetypeResetSteps.frame`), so an admitted
retype whose reset finished is a reset and a window's carves
(`untypedRetypeInvoke_steps`).
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The writes of a retype's reset through `src`**, from one state to
another: chunks cleared (`clear`) and the capability's free index lowered
(`lower`), at a slot holding a capability that names an untyped and has no
derivation child, so lowering its index leaves no derived capability
behind it. -/
inductive RetypeResetSteps (src : CSpaceAddr) : SystemState → SystemState → Prop
  | done (st : SystemState) : RetypeResetSteps src st st
  | clear {st st' : SystemState} (ut : UntypedObject) (fi : UInt64)
      (rest : RetypeResetSteps src (untypedResetClear ut fi st) st') : RetypeResetSteps src st st'
  | lower {st st' : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat)
      (hO : st.objects[src.cnode]? = some (.cnode cn)) (hL : cn.lookup src.slot = some cap)
      (hT : cap.target = .object utId) (hU : st.objects[utId]? = some (.untyped ut))
      (hNC : hasCdtChildren st src = false)
      (rest : RetypeResetSteps src (setCapFreeIndex st src idx) st') : RetypeResetSteps src st st'

/-- The two kinds of reset write a step must keep `P` across. -/
structure RetypeResetKeeps (src : CSpaceAddr) (P : SystemState → Prop) : Prop where
  clear : ∀ {s : SystemState} (ut : UntypedObject) (fi : UInt64), P s → P (untypedResetClear ut fi s)
  lower : ∀ {s : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat),
      s.objects[src.cnode]? = some (.cnode cn) → cn.lookup src.slot = some cap →
      cap.target = .object utId → s.objects[utId]? = some (.untyped ut) →
      hasCdtChildren s src = false → P s → P (setCapFreeIndex s src idx)

/-- **An invariant both kinds of reset write keep, the reset keeps.** -/
theorem RetypeResetSteps.preserves {src : CSpaceAddr} {P : SystemState → Prop}
    (K : RetypeResetKeeps src P) {st st' : SystemState} (h : RetypeResetSteps src st st')
    (hP : P st) : P st' := by
  induction h with
  | done _ => exact hP
  | clear ut fi _ ih => exact ih (K.clear ut fi hP)
  | lower cn cap utId ut idx hO hL hT hU hNC _ ih => exact ih (K.lower cn cap utId ut idx hO hL hT hU hNC hP)

/-- **What both kinds of reset write do, the reset does**: a relation that is
reflexive and transitive and holds across each write from a state satisfying
`P`, which both keep, holds across the reset. -/
theorem RetypeResetSteps.rel {src : CSpaceAddr} {P : SystemState → Prop}
    {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (K : RetypeResetKeeps src P)
    (hClear : ∀ {s : SystemState} (ut : UntypedObject) (fi : UInt64), P s →
      R s (untypedResetClear ut fi s))
    (hLower : ∀ {s : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat),
      s.objects[src.cnode]? = some (.cnode cn) → cn.lookup src.slot = some cap →
      cap.target = .object utId → s.objects[utId]? = some (.untyped ut) →
      hasCdtChildren s src = false → P s → R s (setCapFreeIndex s src idx))
    {st st' : SystemState} (h : RetypeResetSteps src st st') (hP : P st) : R st st' := by
  induction h with
  | done s => exact hRefl s
  | clear ut fi _ ih => exact hTrans (hClear ut fi hP) (ih (K.clear ut fi hP))
  | lower cn cap utId ut idx hO hL hT hU hNC _ ih =>
    exact hTrans (hLower cn cap utId ut idx hO hL hT hU hNC hP)
      (ih (K.lower cn cap utId ut idx hO hL hT hU hNC hP))

-- ============================================================================
-- What each write keeps
-- ============================================================================

/-- A free-index write keeps every slot's derivation links. -/
theorem CNode.setFreeIndex_linkNodeWord (cn : CNode) (slot : SeLe4n.Slot) (idx : Nat)
    (s : SeLe4n.Slot) (f : LinkField) :
    (cn.setFreeIndex slot idx).linkNodeWord s f = cn.linkNodeWord s f := by
  rw [← CNode.setFreeIndexCells_eq]; rfl

/-- **A free-index write leaves whether a slot has a derivation child.** -/
theorem hasCdtChildren_setCapFreeIndex {st : SystemState} {a : CSpaceAddr} {idx : Nat}
    (hInv : st.objects.invExt) (r : CSpaceAddr) :
    hasCdtChildren (setCapFreeIndex st a idx) r = hasCdtChildren st r := by
  unfold hasCdtChildren SystemState.linkHasChild
  rw [SystemState.slotLinkNodeWord_def, SystemState.slotLinkNodeWord_def]
  cases hO : st.objects[a.cnode]? with
  | none => unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO]
  | some o =>
    cases o with
    | cnode cn =>
      by_cases hr : r.cnode = a.cnode
      · rw [hr, setCapFreeIndex_objects_self hInv hO, hO]
        simp only [KernelObject.linkNodeWord, CNode.setFreeIndex_linkNodeWord]
      · rw [setCapFreeIndex_objects_ne hInv hr]
    | _ => all_goals (unfold setCapFreeIndex SystemState.storeCNodeWith; rw [hO])

/-- A chunk's clearing writes no object, no tree and no pool. -/
@[simp] theorem untypedResetClear_cdt (ut : UntypedObject) (fi : UInt64) (st : SystemState) :
    (untypedResetClear ut fi st).cdt = st.cdt := rfl

@[simp] theorem untypedResetClear_idPools (ut : UntypedObject) (fi : UInt64) (st : SystemState) :
    (untypedResetClear ut fi st).idPools = st.idPools := rfl

@[simp] theorem untypedResetClear_hasCdtChildren (ut : UntypedObject) (fi : UInt64)
    (st : SystemState) (r : CSpaceAddr) :
    hasCdtChildren (untypedResetClear ut fi st) r = hasCdtChildren st r := rfl

-- ============================================================================
-- The reset is its steps
-- ============================================================================

/-- **The reset loop is reset steps**, from a slot holding a capability that
names the untyped `ut` (at `utId`) and has no derivation child. -/
theorem untypedResetLoop_steps (src : CSpaceAddr) (ut : UntypedObject) (utId : SeLe4n.ObjId)
    (cap : Capability) (hT : cap.target = .object utId) :
    ∀ (units fi : UInt64) (st : SystemState) (cn : CNode), st.objects.invExt →
      st.objects[src.cnode]? = some (.cnode cn) →
      cn.lookup src.slot = some (cap.withFreeIndexWord fi) →
      st.objects[utId]? = some (.untyped ut) → hasCdtChildren st src = false →
      RetypeResetSteps src st (untypedResetLoop src ut units fi st) := by
  intro units fi st
  induction units, fi, st using untypedResetLoop.induct src ut with
  | case1 units st => intro _ _ _ _ _ _; rw [untypedResetLoop]; exact .done _
  | case2 units fi st hz hP =>
    intro _ _ _ _ _ _
    rw [untypedResetLoop]; simp only [hz, ↓reduceDIte, hP, ↓reduceIte]; exact .done _
  | case3 units fi st hz hP ih =>
    intro cn hInv hO hL hU hNC
    rw [untypedResetLoop]
    simp only [hz, ↓reduceDIte, hP, Bool.false_eq_true, ↓reduceIte]
    have hInv1 : (untypedResetClear ut fi st).objects.invExt := hInv
    have hNeU : utId ≠ src.cnode := by intro h; rw [h, hO] at hU; cases hU
    refine .clear ut fi (.lower cn (cap.withFreeIndexWord fi) utId ut
      (untypedResetOffset ut fi).toNat hO hL (by rw [Capability.withFreeIndexWord_target, hT])
      hU hNC ?_)
    rw [← untypedResetChunk_eq]
    refine ih (cn.setFreeIndex src.slot (untypedResetOffset ut fi).toNat) ?_ ?_ ?_ ?_ ?_
    · rw [untypedResetChunk_eq]; exact setCapFreeIndex_preserves_objects_invExt hInv1
    · rw [untypedResetChunk_eq]; exact setCapFreeIndex_objects_self hInv1 hO
    · rw [CNode.setFreeIndex_of_lookup hL, CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
        (CNode.slotAddressable_of_lookup _ _ _ hL)]
      simp [Capability.withFreeIndex, Capability.withFreeIndexWord]
    · rw [untypedResetChunk_eq, setCapFreeIndex_objects_ne hInv1 hNeU]; exact hU
    · rw [untypedResetChunk_eq, hasCdtChildren_setCapFreeIndex hInv1]; exact hNC

/-- **The retype's reset is reset steps.** -/
theorem untypedRetypeReset_steps (src : CSpaceAddr) (st : SystemState)
    (hInv : st.objects.invExt) : RetypeResetSteps src st (untypedRetypeReset src st) := by
  unfold untypedRetypeReset
  cases hL : SystemState.lookupSlotCap st src with
  | none => exact .done _
  | some cap =>
    dsimp only
    cases hT : cap.target with
    | object utId =>
      dsimp only
      cases hU : st.getUntyped? utId with
      | none => exact .done _
      | some ut =>
        dsimp only
        obtain ⟨cn, hO, hLk⟩ := SystemState.lookupSlotCap_cnode hL
        have hUo := (SystemState.getUntyped?_eq_some_iff st utId ut).mp hU
        by_cases hC : hasCdtChildren st src = true
        · rw [ite_eq_left hC]; exact .done _
        rw [ite_eq_right hC]
        have hNC : hasCdtChildren st src = false := by simpa using hC
        by_cases h0 : cap.freeIndexWord = 0
        · rw [ite_eq_left h0]; exact .done _
        rw [ite_eq_right h0]
        by_cases hD : ut.isDevice = true
        · rw [ite_eq_left hD, setCapFreeIndexWord_eq]
          exact .lower cn cap utId ut _ hO hLk hT hUo hNC (.done _)
        · rw [ite_eq_right hD]
          exact untypedResetLoop_steps src ut utId cap hT 0 cap.freeIndexWord st cn hInv hO
            (by rw [show cap.withFreeIndexWord cap.freeIndexWord = cap from rfl]; exact hLk) hUo hNC
    | _ => exact .done _

-- ============================================================================
-- The window's carves start from the state the reset leaves
-- ============================================================================

/-- **What the window's first carve reads survives a reset write**: a chunk's
clearing writes no object, and a free-index write through a slot with no
derivation child leaves the carve's index at `0`, every slot and id still
empty, and the tables as they were. -/
theorem RetypeWindowFrame.of_resetSteps {st : SystemState} {src dst : CSpaceAddr}
    {ids : Nat → SeLe4n.ObjId} {U : SeLe4n.ObjId} {req : CarveRequest} {count : Nat}
    {ut0 : UntypedObject} {a0 : Nat} {s s' : SystemState} (h : RetypeResetSteps src s s') :
    ∀ {cap : Capability}, RetypeWindowFrame st src dst ids U req count ut0 a0 0 s cap →
      ∃ cap', RetypeWindowFrame st src dst ids U req count ut0 a0 0 s' cap' := by
  induction h with
  | done _ => intro cap F; exact ⟨cap, F⟩
  | clear ut fi _ ih =>
    intro cap F
    exact ih (cap := cap)
      { lookup := F.lookup, target := F.target, untyped := F.untyped, reset := F.reset,
        index := F.index, slots := F.slots, fresh := F.fresh, dstNz := F.dstNz,
        grow := ⟨F.grow.objInv, F.grow.objSize, F.grow.objCap, F.grow.heap, F.grow.width⟩ }
  | @lower s1 _ cn cap0 utId ut idx hO hL hT hU hNC _ ih =>
    intro cap F
    have hInv := F.grow.objInv
    have hCap : cap0 = cap := by
      have hL' := F.lookup
      unfold SystemState.lookupSlotCap SystemState.lookupCNode at hL'
      rw [hO] at hL'; simp only at hL'; rw [hL] at hL'; cases hL'; rfl
    subst hCap
    have hUo : s1.objects[U]? = some (.untyped ut0) :=
      (SystemState.getUntyped?_eq_some_iff s1 U ut0).mp F.untyped
    have hUS : U ≠ src.cnode := by intro e; rw [e, hO] at hUo; cases hUo
    have hNC' := hasCdtChildren_setCapFreeIndex (a := src) (idx := idx) hInv src
    have hPools : (setCapFreeIndex s1 src idx).idPools = s1.idPools :=
      storeCNodeWith_idPools _ _ _
    refine ih (cap := cap0.withFreeIndex idx)
      { lookup := ?_, target := ?_, untyped := ?_, reset := ?_, index := ?_, slots := ?_,
        fresh := ?_, dstNz := F.dstNz,
        grow := (F.grow.trans (storeCNodeWith_tablesGrow hInv src.cnode _)).mono (by omega) }
    · unfold SystemState.lookupSlotCap SystemState.lookupCNode
      rw [setCapFreeIndex_objects_self hInv hO]
      simp only
      rw [CNode.setFreeIndex_of_lookup hL, CNode.lookup_insert_eq _ _ _ (CNode.slotsUnique_holds _)
        (CNode.slotAddressable_of_lookup _ _ _ hL)]
    · rw [Capability.withFreeIndex_target]; exact F.target
    · rw [SystemState.getUntyped?_eq_some_iff, setCapFreeIndex_objects_ne hInv hUS]; exact hUo
    · unfold retypeResetAdmitted; rw [hNC', hPools]; exact F.reset
    · rw [retypeFreeIndex_eq_ite, hNC', hNC]
      have hI := F.index
      rw [retypeFreeIndex_eq_ite, hNC] at hI
      exact hI
    · intro m hm hmc; exact setCapFreeIndex_preserves_dstAdmitted hInv (F.slots m hm hmc)
    · intro m hm hmc
      have hF := F.fresh m hm hmc
      have hne : ids m ≠ src.cnode := by intro e; rw [e, hO] at hF; cases hF
      rw [setCapFreeIndex_objects_ne hInv hne]; exact hF

/-- **WS-UC UC8: the retype invocation** — seL4's `invokeUntyped_Retype`: every
refusal first (`untypedRetypeWindowRefusal`, which reads no byte the reset
writes), then the reset a capability with no derivation child owes
(`untypedRetypeReset`), then the window's carves from 0.  A reset that stopped
at a preemption point commits what it cleared and carves nothing
(`untypedResetPending`): the specification commits that state, and the
compiled arm answers the internal `preempted` with it, so the thread restarts
the call, which resumes the reset where it stopped (`untypedResetLoopIndex_lt`).
An admitted retype through a capability with a child, or whose untyped is
already reset, is the window (`untypedRetypeInvoke_of_not_pending`). -/
noncomputable def untypedRetypeInvoke (src dst : CSpaceAddr) (req : CarveRequest) (count : Nat) :
    Kernel Unit :=
  fun st =>
    match untypedRetypeWindowRefusal st src dst req count with
    | some e => .error e
    | none =>
      if untypedResetPending src (untypedRetypeReset src st) then
        .ok ((), untypedRetypeReset src st)
      else .ok ((), untypedRetypeWindowResult src dst req count (untypedRetypeReset src st))


/-- **A successful retype invocation is a refusal-free check**, then either a
reset that stopped (the state it leaves committed, nothing carved) or a reset
that finished and the window's carves from the state it leaves. -/
theorem untypedRetypeInvoke_ok {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    untypedRetypeWindowRefusal st src dst req count = none ∧
      ((untypedResetPending src (untypedRetypeReset src st) = true ∧
          st' = untypedRetypeReset src st) ∨
        (untypedResetPending src (untypedRetypeReset src st) = false ∧
          st' = untypedRetypeWindowResult src dst req count (untypedRetypeReset src st))) := by
  unfold untypedRetypeInvoke at h
  cases hR : untypedRetypeWindowRefusal st src dst req count with
  | some e => rw [hR] at h; cases h
  | none =>
    rw [hR] at h
    simp only at h
    refine ⟨rfl, ?_⟩
    cases hP : untypedResetPending src (untypedRetypeReset src st) <;>
      simp only [hP, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq,
        true_and] at h
    · exact .inr ⟨rfl, h.symm⟩
    · exact .inl ⟨rfl, h.symm⟩

/-- **An admitted retype whose untyped owes no reset is the window.** -/
theorem untypedRetypeInvoke_of_not_pending {src dst : CSpaceAddr} {req : CarveRequest}
    {count : Nat} {st : SystemState} (hNC : hasCdtChildren st src = true) :
    untypedRetypeInvoke src dst req count st = untypedRetypeWindow src dst req count st := by
  have hId : untypedRetypeReset src st = st := by
    unfold untypedRetypeReset
    split
    · split
      · split
        · rw [ite_eq_left hNC]
        · rfl
      · rfl
    · rfl
  have hP : untypedResetPending src st = false := by
    unfold untypedResetPending; split <;> simp [hNC]
  unfold untypedRetypeInvoke untypedRetypeWindow
  rw [hId, hP]
  rfl

/-- A reset leaves the id pools. -/
theorem RetypeResetSteps.idPools {src : CSpaceAddr} {st st' : SystemState}
    (h : RetypeResetSteps src st st') : st'.idPools = st.idPools :=
  h.preserves (P := fun s => s.idPools = st.idPools)
    ⟨fun _ _ hP => hP, fun _ _ _ _ _ _ _ _ _ _ hP => (storeCNodeWith_idPools _ _ _).trans hP⟩ rfl

/-- A reset keeps the object table well formed. -/
theorem RetypeResetSteps.objects_invExt {src : CSpaceAddr} {st st' : SystemState}
    (h : RetypeResetSteps src st st') (hInv : st.objects.invExt) : st'.objects.invExt :=
  h.preserves (P := fun s => s.objects.invExt)
    ⟨fun _ _ hP => hP, fun _ _ _ _ _ _ _ _ _ _ hP => setCapFreeIndex_preserves_objects_invExt hP⟩ hInv

/-- **What an admitted retype writes**: a reset through `src`, then, unless it
stopped, a window's carves at fresh ids and their draw. -/
def RetypeInvokeSteps (src : CSpaceAddr) (st st' : SystemState) : Prop :=
  ∃ mid, RetypeResetSteps src st mid ∧ (st' = mid ∨ RetypeWindowSteps mid st')

/-- **WS-UC UC8: a successful retype invocation is its reset's steps and,
where the reset finished, the window's carves**, on a store whose object table
is well formed and whose bookkeeping agrees: the window's checks, made before
the reset, hold of the state the reset leaves (`RetypeWindowFrame.of_resetSteps`). -/
theorem untypedRetypeInvoke_steps {src dst : CSpaceAddr} {req : CarveRequest} {count : Nat}
    {st st' : SystemState} (hInv : st.objects.invExt) (hB : st.bookkeepingAgrees)
    (h : untypedRetypeInvoke src dst req count st = .ok ((), st')) :
    RetypeInvokeSteps src st st' := by
  obtain ⟨hR, hP | hP⟩ := untypedRetypeInvoke_ok h
  · exact ⟨_, untypedRetypeReset_steps src st hInv, .inl hP.2⟩
  · refine ⟨_, untypedRetypeReset_steps src st hInv, .inr ?_⟩
    rw [hP.2]
    have hS := untypedRetypeReset_steps src st hInv
    generalize untypedRetypeReset src st = mid at hS ⊢
    obtain ⟨U, ut0, cap, a0, -, C, F⟩ := untypedRetypeWindowRefusal_none_frame hInv hB hR
    obtain ⟨cap', F'⟩ := RetypeWindowFrame.of_resetSteps hS F
    have hPools := hS.idPools
    have hWU : windowUntypedId mid src = U := by simp [windowUntypedId, F'.lookup, F'.target]
    have hW := untypedRetypeWindowWrites_eq_carves_of_frame C count 0 mid cap' (by omega) F'
    have hChain := untypedRetypeWindowCarves_chain_of_frame C count 0 mid cap' (by omega) F'
    unfold untypedRetypeWindowResult
    rw [hWU, hPools, hW]
    exact .mk hChain _

/-- **An invariant the reset's writes, every carve and the draw keep, an
admitted retype keeps.** -/
theorem RetypeInvokeSteps.preserves {src : CSpaceAddr} {P : SystemState → Prop}
    (K : RetypeResetKeeps src P)
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hDraw : ∀ {s : SystemState} (pools : IdPools), P s → P { s with idPools := pools })
    {st st' : SystemState} (h : RetypeInvokeSteps src st st') (hP : P st) : P st' := by
  obtain ⟨mid, hS, rfl | hW⟩ := h
  · exact hS.preserves K hP
  · exact hW.preserves hKeep hDraw (hS.preserves K hP)

/-- **What the reset's writes, every carve and the draw do, an admitted retype
does.** -/
theorem RetypeInvokeSteps.rel {src : CSpaceAddr} {P : SystemState → Prop}
    {R : SystemState → SystemState → Prop}
    (hRefl : ∀ s, R s s) (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (K : RetypeResetKeeps src P)
    (hClear : ∀ {s : SystemState} (ut : UntypedObject) (fi : UInt64), P s →
      R s (untypedResetClear ut fi s))
    (hLower : ∀ {s : SystemState} (cn : CNode) (cap : Capability) (utId : SeLe4n.ObjId)
      (ut : UntypedObject) (idx : Nat),
      s.objects[src.cnode]? = some (.cnode cn) → cn.lookup src.slot = some cap →
      cap.target = .object utId → s.objects[utId]? = some (.untyped ut) →
      hasCdtChildren s src = false → P s → R s (setCapFreeIndex s src idx))
    (hKeep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → P s1)
    (hStep : ∀ {src dst childId req s s1}, P s → carveIdFresh s childId →
      untypedRetypeObject src childId dst req s = .ok ((), s1) → R s s1)
    (hDraw : ∀ {s : SystemState} (pools : IdPools), P s → R s { s with idPools := pools })
    {st st' : SystemState} (h : RetypeInvokeSteps src st st') (hP : P st) : R st st' := by
  obtain ⟨mid, hS, rfl | hW⟩ := h
  · exact hS.rel hRefl hTrans K hClear hLower hP
  · exact hTrans (hS.rel hRefl hTrans K hClear hLower hP)
      (hW.rel hRefl hTrans hKeep hStep hDraw (hS.preserves K hP))

end SeLe4n.Kernel
