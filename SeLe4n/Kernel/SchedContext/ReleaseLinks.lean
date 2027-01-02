-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Model.State
import SeLe4n.Kernel.SchedContext.ReleaseChain
import SeLe4n.Kernel.SchedContext.Budget
import SeLe4n.Kernel.SchedContext.Invariant.BindingLabels

/-!
# The release queue's links in the scheduling contexts (WS-ZA ZA6.3)

As in seL4-MCS, whose release queue links through the threads, a queued
scheduling context's release-queue links live in the context
(`SchedContext.releaseNextCode`, `releasePrevCode`) beside the core whose queue holds it
(`SchedContext.releaseCoreCode`) and the time it is released
(`SchedContext.releaseAt`), and each core keeps only the head and the count
(`SchedulerState.releaseHeadOnCore`, `releaseCountOnCore`).  The scheduler also
carries each core's queue as a whole (`SchedulerState.replenishQueueOnCore`), as
ghost state, the value every scheduler statement reads;
`SystemState.releaseQueueRefined` is the invariant that the two agree.

The kernel reads and writes the queue through the contexts alone: an insert
walks to its sorted place and splices the context in, a removal reads both
neighbours off the context and splices it out in constant time, and the drain detaches the due prefix and moves
the head.  Each writes the ghost queue with the edit the abstract queue makes,
so every statement over the queue reads as before.
-/

namespace SeLe4n.Kernel

/-- A context taken off its release queue: marked on no core.  Its successor
code is kept: every reader masks it by the core code
(`SchedContext.releaseLinkOn`), and the drain walks the detached prefix along
it. -/
@[inline] def SchedContext.leaveRelease (sc : SchedContext) : SchedContext :=
  { sc with releaseCoreCode := noReleaseCoreWord }

/-- A context placed on core `c`'s release queue between codes `p` and `n`,
released at `t`. -/
@[inline] def SchedContext.joinRelease (c : Concurrency.CoreId) (n p : UInt32) (t : UInt64)
    (sc : SchedContext) : SchedContext :=
  { sc with releaseCoreCode := coreWord c, releaseNextCode := n, releasePrevCode := p,
            releaseAt := t }

/-- A queued context's successor replaced. -/
@[inline] def SchedContext.withReleaseNext (n : UInt32) (sc : SchedContext) : SchedContext :=
  { sc with releaseNextCode := n }

/-- A queued context's predecessor replaced. -/
@[inline] def SchedContext.withReleasePrev (p : UInt32) (sc : SchedContext) : SchedContext :=
  { sc with releasePrevCode := p }

/-- The release link a context holds on core `c`: its successor's code, its
release time and its predecessor's code while it is on `c`'s queue. -/
noncomputable def SchedContext.releaseLinkOn (sc : SchedContext) (c : Concurrency.CoreId) :
    Option (UInt32 × UInt64 × UInt32) :=
  if sc.releaseCoreCode = coreWord c then
    some (sc.releaseNextCode, sc.releaseAt, sc.releasePrevCode) else none

/-- WS-ZA ZA6.4: an operation that writes the refills alone (`refillsErased`)
leaves the context's release link. -/
theorem SchedContext.releaseLinkOn_of_refillsErased {sc x : SchedContext}
    (h : x.refillsErased = sc.refillsErased) (c : Concurrency.CoreId) :
    x.releaseLinkOn c = sc.releaseLinkOn c := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ :=
    SchedContext.fields_of_refillsErased h
  unfold SchedContext.releaseLinkOn; rw [h1, h2, h3, h4]

end SeLe4n.Kernel

namespace SeLe4n.Model.SystemState

open SeLe4n.Kernel
open SeLe4n.Kernel.ReleaseChain
open SeLe4n.Kernel.Concurrency (CoreId)

/-- WS-ZA ZA6.3: rewrite context `s` through `g` **in its slot**
(`ObjectStore.mapValueAt`): one cell is rewritten and no other moves, so the frame holds
on every object table.  The release queue's link writes go through it; a key
holding no context is left as it is. -/
@[inline] def mapSchedContextInPlace (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) : SystemState :=
  { st with objects := st.objects.mapValueAt s.toObjId (mapSchedContextObject g) }

theorem objects_mapSchedContextInPlace (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (x : SeLe4n.ObjId) :
    (st.mapSchedContextInPlace s g).objects[x]? =
      if s.toObjId == x then (st.objects[x]?).map (mapSchedContextObject g)
      else st.objects[x]? := by
  simp only [mapSchedContextInPlace]
  exact ObjectStore.getElem?_mapValueAt _ _ _ _

@[simp] theorem mapSchedContextInPlace_scheduler (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) : (st.mapSchedContextInPlace s g).scheduler = st.scheduler := rfl

@[simp] theorem mapSchedContextInPlace_machine (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) : (st.mapSchedContextInPlace s g).machine = st.machine := rfl

theorem mapSchedContextInPlace_getSchedContext?_self (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) :
    (st.mapSchedContextInPlace s g).getSchedContext? s = (st.getSchedContext? s).map g := by
  unfold getSchedContext?
  rw [objects_mapSchedContextInPlace, ite_eq_left (beq_self_eq_true _)]
  cases st.objects[s.toObjId]? with
  | none => rfl
  | some o => cases o <;> rfl

theorem mapSchedContextInPlace_getSchedContext?_ne (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) {y : SeLe4n.SchedContextId} (hy : y ≠ s) :
    (st.mapSchedContextInPlace s g).getSchedContext? y = st.getSchedContext? y := by
  unfold getSchedContext?
  rw [objects_mapSchedContextInPlace, ite_eq_right (by
    simpa using fun e => hy (SeLe4n.SchedContextId.toObjId_injective _ _ e).symm)]

/-- The in-place context write leaves every non-context object where it is. -/
theorem mapSchedContextInPlace_getElem?_of_not_sc (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (x : SeLe4n.ObjId)
    (h : ∀ sc, st.objects[x]? ≠ some (.schedContext sc)) :
    (st.mapSchedContextInPlace s g).objects[x]? = st.objects[x]? := by
  rw [objects_mapSchedContextInPlace]
  by_cases hk : (s.toObjId == x) = true
  · rw [ite_eq_left hk]
    cases e : st.objects[x]? with
    | none => rfl
    | some o =>
      cases o with
      | schedContext sc => exact absurd e (h sc)
      | _ => rfl
  · rw [ite_eq_right hk]

theorem mapSchedContextInPlace_getTcb? (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (t : SeLe4n.ThreadId) :
    (st.mapSchedContextInPlace s g).getTcb? t = st.getTcb? t := by
  unfold getTcb?
  rw [objects_mapSchedContextInPlace]
  by_cases hk : (s.toObjId == t.toObjId) = true
  · rw [ite_eq_left hk]
    cases st.objects[t.toObjId]? with
    | none => rfl
    | some o => cases o <;> rfl
  · rw [ite_eq_right hk]

theorem mapSchedContextInPlace_objects_invExt (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (hInv : st.objects.invExt) :
    (st.mapSchedContextInPlace s g).objects.invExt :=
  ObjectStore.invExt_mapValueAt _ _ _ hInv

/-! ## Writes to the release fields alone -/

/-- A context with its release-queue fields cleared: what every reader other
than the release queue's sees. -/
noncomputable def _root_.SeLe4n.Kernel.SchedContext.withoutRelease (sc : SchedContext) : SchedContext :=
  { sc with releaseNextCode := 0, releaseCoreCode := noReleaseCoreWord, releaseAt := 0,
            releasePrevCode := 0 }

/-- An object with a context's release-queue fields cleared. -/
noncomputable def _root_.SeLe4n.Model.KernelObject.withoutRelease : KernelObject → KernelObject
  | .schedContext sc => .schedContext sc.withoutRelease
  | o => o

@[simp] theorem _root_.SeLe4n.Kernel.SchedContext.withoutRelease_leaveRelease (sc : SchedContext) :
    sc.leaveRelease.withoutRelease = sc.withoutRelease := rfl
@[simp] theorem _root_.SeLe4n.Kernel.SchedContext.withoutRelease_joinRelease (sc : SchedContext)
    (c : CoreId) (n p : UInt32) (t : UInt64) : (sc.joinRelease c n p t).withoutRelease = sc.withoutRelease := rfl
@[simp] theorem _root_.SeLe4n.Kernel.SchedContext.withoutRelease_withReleasePrev (sc : SchedContext)
    (p : UInt32) : (sc.withReleasePrev p).withoutRelease = sc.withoutRelease := rfl
@[simp] theorem _root_.SeLe4n.Kernel.SchedContext.withoutRelease_withReleaseNext (sc : SchedContext)
    (n : UInt32) : (sc.withReleaseNext n).withoutRelease = sc.withoutRelease := rfl

/-- The release fields hold no refill: a context reads the same refills with
them cleared. -/
@[simp] theorem _root_.SeLe4n.Kernel.SchedContext.replenishments_withoutRelease (sc : SchedContext) :
    sc.withoutRelease.replenishments = sc.replenishments := rfl

/-- Two contexts agreeing off their release-queue fields read the same through
every reading of the rest. -/
theorem _root_.SeLe4n.Kernel.SchedContext.proj_eq_of_withoutRelease_eq {α : Sort _}
    {sc sc' : SchedContext} (f : SchedContext → α) (h : sc'.withoutRelease = sc.withoutRelease)
    (hf : ∀ u : SchedContext, f u.withoutRelease = f u := by intro; rfl) : f sc' = f sc := by
  rw [← hf sc', h, hf]

/-- Two lookups agreeing off the release-queue fields: a context one finds, the
other finds agreeing off those fields. -/
theorem _root_.SeLe4n.Kernel.SchedContext.map_withoutRelease_some {a b : Option SchedContext}
    {sc : SchedContext} (h : a.map SchedContext.withoutRelease = b.map SchedContext.withoutRelease)
    (hb : b = some sc) : ∃ sc', a = some sc' ∧ sc'.withoutRelease = sc.withoutRelease := by
  subst hb
  cases a with
  | none => cases h
  | some sc' => exact ⟨sc', rfl, Option.some.inj h⟩

/-- WS-ZA ZA6.3: `st'` holds `st`'s objects up to the contexts' release-queue
fields: the frame every release-queue edit keeps. -/
def objectsAgreeOffReleaseLinks (st' st : SystemState) : Prop :=
  ∀ x : SeLe4n.ObjId,
    (st'.objects[x]?).map KernelObject.withoutRelease = (st.objects[x]?).map KernelObject.withoutRelease

namespace objectsAgreeOffReleaseLinks

theorem refl (st : SystemState) : objectsAgreeOffReleaseLinks st st := fun _ => rfl

/-- **The release-link agreement keeps every slot's binding words** (WS-SX
SX15.1): the sibling of the relation, which reads the objects up to a context's
release-queue fields, its thread word not among them. -/
theorem objBindingWords {st st' : SystemState} (h : objectsAgreeOffReleaseLinks st' st)
    (x : SeLe4n.ObjId) :
    _root_.SeLe4n.Kernel.objBindingWords st'.objects[x]? =
      _root_.SeLe4n.Kernel.objBindingWords st.objects[x]? :=
  _root_.SeLe4n.Kernel.objBindingWords_eq_of_map (g := KernelObject.withoutRelease)
    (fun o => by cases o <;> rfl) (h x)

theorem trans {a b d : SystemState} (h₁ : objectsAgreeOffReleaseLinks a b)
    (h₂ : objectsAgreeOffReleaseLinks b d) : objectsAgreeOffReleaseLinks a d :=
  fun x => (h₁ x).trans (h₂ x)

theorem of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects) :
    objectsAgreeOffReleaseLinks st' st := fun x => by rw [h]

/-- The relation reads the object stores alone. -/
theorem congr {a a' b : SystemState} (ha : a'.objects = a.objects)
    (h : objectsAgreeOffReleaseLinks a b) : objectsAgreeOffReleaseLinks a' b :=
  fun x => by rw [ha]; exact h x

theorem withScheduler {st st' : SystemState} (h : objectsAgreeOffReleaseLinks st' st)
    (sch : SchedulerState) : objectsAgreeOffReleaseLinks { st' with scheduler := sch } st := h

theorem symm {st st' : SystemState} (h : objectsAgreeOffReleaseLinks st' st) :
    objectsAgreeOffReleaseLinks st st' := fun x => (h x).symm

/-- One object written at the same key into two agreeing stores. -/
theorem insert {a b : SystemState} (h : objectsAgreeOffReleaseLinks a b)
    (ha : a.objects.invExt) (hb : b.objects.invExt) (k : SeLe4n.ObjId) (v : KernelObject) :
    objectsAgreeOffReleaseLinks { a with objects := a.objects.insert k v }
      { b with objects := b.objects.insert k v } := fun x => by
  show ((a.objects.insert k v)[x]?).map _ = ((b.objects.insert k v)[x]?).map _
  rw [ObjectStore.getElem?_insert _ _ _ ha, ObjectStore.getElem?_insert _ _ _ hb]
  split
  · rfl
  · exact h x

/-- A TCB rewritten through `f` in two agreeing stores. -/
theorem updateTcb {a b : SystemState} (h : objectsAgreeOffReleaseLinks a b)
    (ha : a.objects.invExt) (hb : b.objects.invExt) (tid : SeLe4n.ThreadId) (f : TCB → TCB) :
    objectsAgreeOffReleaseLinks (a.updateTcb tid f) (b.updateTcb tid f) := by
  have hGet : a.getTcb? tid = b.getTcb? tid := by
    unfold SystemState.getTcb?
    have hx := h tid.toObjId
    cases e : b.objects[tid.toObjId]? with
    | none =>
      rw [e] at hx
      cases e' : a.objects[tid.toObjId]? with
      | none => rfl
      | some _ => rw [e'] at hx; cases hx
    | some o =>
      rw [e] at hx
      cases e' : a.objects[tid.toObjId]? with
      | none => rw [e'] at hx; cases hx
      | some o' =>
        rw [e'] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        cases o <;> cases o' <;> simp_all [KernelObject.withoutRelease]
  cases hA : a.getTcb? tid with
  | none =>
    rw [SystemState.updateTcb_eq_self_of_none hA, SystemState.updateTcb_eq_self_of_none (hGet ▸ hA)]
    exact h
  | some t =>
    rw [SystemState.updateTcb_eq_of_some hA, SystemState.updateTcb_eq_of_some (hGet ▸ hA)]
    exact h.insert ha hb _ _

/-- An in-place context write that changes only the release fields. -/
theorem mapSchedContextInPlace (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (hg : ∀ sc, (g sc).withoutRelease = sc.withoutRelease) :
    objectsAgreeOffReleaseLinks (st.mapSchedContextInPlace s g) st := by
  intro x
  rw [objects_mapSchedContextInPlace]
  split
  · cases st.objects[x]? with
    | none => rfl
    | some o =>
      cases o <;> simp only [Option.map_some, mapSchedContextObject, KernelObject.withoutRelease, hg]
  · rfl

variable {st st' : SystemState} (h : objectsAgreeOffReleaseLinks st' st)
include h

/-- A non-context object is the same object in both stores. -/
theorem get_of_not_sc {x : SeLe4n.ObjId} {o : KernelObject} (hNot : ∀ sc, o ≠ .schedContext sc)
    (hx : st.objects[x]? = some o) : st'.objects[x]? = some o := by
  have hx' := h x
  rw [hx] at hx'
  cases e : st'.objects[x]? with
  | none => rw [e] at hx'; cases hx'
  | some o' =>
    rw [e] at hx'
    simp only [Option.map_some, Option.some.injEq] at hx'
    cases o with
    | schedContext sc => exact absurd rfl (hNot sc)
    | _ => cases o' <;> first | (simp only [KernelObject.withoutRelease] at hx'; rw [hx']) | cases hx'

theorem getTcb? (t : SeLe4n.ThreadId) : st'.getTcb? t = st.getTcb? t := by
  unfold SystemState.getTcb?
  have hx := h t.toObjId
  cases e : st.objects[t.toObjId]? with
  | none =>
    rw [e] at hx
    cases e' : st'.objects[t.toObjId]? with
    | none => rfl
    | some _ => rw [e'] at hx; cases hx
  | some o =>
    cases o with
    | tcb tc => rw [h.get_of_not_sc (fun _ e => KernelObject.noConfusion e) e]
    | schedContext sc =>
      rw [e] at hx
      cases e' : st'.objects[t.toObjId]? with
      | none => simp [e'] at hx
      | some o' => rw [e'] at hx; cases o' <;> first | rfl | cases hx
    | _ => rw [h.get_of_not_sc (fun _ e => KernelObject.noConfusion e) e]

theorem getSchedContext? (s : SeLe4n.SchedContextId) :
    (st'.getSchedContext? s).map SchedContext.withoutRelease =
      (st.getSchedContext? s).map SchedContext.withoutRelease := by
  unfold SystemState.getSchedContext?
  have hx := h s.toObjId
  cases e : st.objects[s.toObjId]? with
  | none =>
    rw [e] at hx
    cases e' : st'.objects[s.toObjId]? with
    | none => rfl
    | some _ => rw [e'] at hx; cases hx
  | some o =>
    rw [e] at hx
    cases e' : st'.objects[s.toObjId]? with
    | none => rw [e'] at hx; cases hx
    | some o' =>
      rw [e'] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o <;> cases o' <;> simp_all [KernelObject.withoutRelease]

/-- No release field is a back-link, so every slot keeps its back-links. -/
theorem tableBackLinks (k : SeLe4n.ObjId) :
    (st'.objects[k]?).map KernelObject.tableBackLinks =
      (st.objects[k]?).map KernelObject.tableBackLinks := by
  have e : ∀ o : KernelObject, o.withoutRelease.tableBackLinks = o.tableBackLinks := by
    intro o; cases o <;> rfl
  have hx := congrArg (Option.map KernelObject.tableBackLinks) (h k)
  simpa only [Option.map_map, Function.comp_def, e] using hx

/-- Every reading of a context off its release-queue fields is the same. -/
theorem getSchedContext?_map {α : Type _} (f : SchedContext → α)
    (hf : ∀ sc, f sc.withoutRelease = f sc := by intro; rfl) (s : SeLe4n.SchedContextId) :
    (st'.getSchedContext? s).map f = (st.getSchedContext? s).map f := by
  have e := congrArg (Option.map f) (h.getSchedContext? s)
  simpa only [Option.map_map, Function.comp_def, hf] using e

/-- A context resolving in `st'` resolves in `st` agreeing off its release-queue
fields. -/
theorem getSchedContext?_some' {s : SeLe4n.SchedContextId} {sc' : SchedContext}
    (hs : st'.getSchedContext? s = some sc') :
    ∃ sc, st.getSchedContext? s = some sc ∧ sc'.withoutRelease = sc.withoutRelease := by
  have e := h.getSchedContext? s
  rw [hs] at e
  cases e' : st.getSchedContext? s with
  | none => rw [e'] at e; cases e
  | some sc => rw [e'] at e; exact ⟨sc, rfl, Option.some.inj e⟩

/-- ...and from `st` to `st'`. -/
theorem getSchedContext?_some {s : SeLe4n.SchedContextId} {sc : SchedContext}
    (hs : st.getSchedContext? s = some sc) :
    ∃ sc', st'.getSchedContext? s = some sc' ∧ sc'.withoutRelease = sc.withoutRelease := by
  have e := h.getSchedContext? s
  rw [hs] at e
  cases e' : st'.getSchedContext? s with
  | none => rw [e'] at e; cases e
  | some sc' => rw [e'] at e; exact ⟨sc', rfl, Option.some.inj e⟩

theorem getSchedContext?_isSome (s : SeLe4n.SchedContextId) :
    (st'.getSchedContext? s).isSome = (st.getSchedContext? s).isSome := by
  have := congrArg Option.isSome (h.getSchedContext? s)
  simpa using this

/-- Each slot reads the same in both stores, or holds a context in both that
agree off the release fields. -/
theorem pointwise (x : SeLe4n.ObjId) :
    st'.objects[x]? = st.objects[x]? ∨
      ∃ sc sc' : SchedContext, st.objects[x]? = some (.schedContext sc) ∧
        st'.objects[x]? = some (.schedContext sc') ∧ sc'.withoutRelease = sc.withoutRelease := by
  have hx := h x
  cases e : st.objects[x]? with
  | none =>
    rw [e] at hx
    cases e' : st'.objects[x]? with
    | none => exact Or.inl rfl
    | some _ => rw [e'] at hx; cases hx
  | some o =>
    cases o with
    | schedContext sc =>
      rw [e] at hx
      cases e' : st'.objects[x]? with
      | none => rw [e'] at hx; cases hx
      | some o' =>
        rw [e'] at hx
        simp only [Option.map_some, Option.some.injEq] at hx
        cases o' <;> simp only [KernelObject.withoutRelease, reduceCtorEq] at hx
        rename_i sc'
        exact Or.inr ⟨sc, sc', rfl, rfl, KernelObject.schedContext.inj hx⟩
    | _ => exact Or.inl (h.get_of_not_sc (fun _ e => KernelObject.noConfusion e) e)

theorem replenishments (s : SeLe4n.SchedContextId) :
    (st'.getSchedContext? s).map SchedContext.replenishments =
      (st.getSchedContext? s).map SchedContext.replenishments := by
  have := congrArg (Option.map SchedContext.replenishments) (h.getSchedContext? s)
  simpa [Option.map_map, Function.comp_def] using this

end objectsAgreeOffReleaseLinks

/-! ## Reading the queue through the contexts -/

/-- WS-ZA ZA6.3: context `s`'s release link on core `c`, read from the context:
its successor's code, release time and predecessor's code while it is on `c`'s
queue, none when it is on another core's, on none, or is no context. -/
noncomputable def releaseLinkOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    Option (UInt32 × UInt64 × UInt32) :=
  match st.getSchedContext? s with
  | some sc => sc.releaseLinkOn c
  | none => none

/-- `s`'s successor code on core `c`'s queue (`0` off it), read as one field. -/
@[inline] def releaseNextOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : UInt32 :=
  match st.getSchedContext? s with
  | some sc => if sc.releaseCoreCode = coreWord c then sc.releaseNextCode else 0
  | none => 0

/-- `s`'s release time on core `c`'s queue (`0` off it), read as one field. -/
@[inline] def releaseAtOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : UInt64 :=
  match st.getSchedContext? s with
  | some sc => if sc.releaseCoreCode = coreWord c then sc.releaseAt else 0
  | none => 0

/-- `s`'s predecessor code on core `c`'s queue as its link holds it (`0` off
it), read as one field.  The head's is not meaningful: `releasePredOn` reads
the head word first. -/
@[inline] def releasePrevOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : UInt32 :=
  match st.getSchedContext? s with
  | some sc => if sc.releaseCoreCode = coreWord c then sc.releasePrevCode else 0
  | none => 0

/-- Is `s` on core `c`'s release queue?  Read from the context alone. -/
@[inline] def releaseQueuedOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : Bool :=
  match st.getSchedContext? s with
  | some sc => sc.releaseCoreCode == coreWord c
  | none => false

theorem releaseNextOn_eq (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    st.releaseNextOn c s = match st.releaseLinkOn c s with | some (n, _) => n | none => 0 := by
  unfold releaseNextOn releaseLinkOn SchedContext.releaseLinkOn
  cases st.getSchedContext? s with
  | none => rfl
  | some sc => by_cases h : sc.releaseCoreCode = coreWord c <;> simp [h]

theorem releaseAtOn_eq (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    st.releaseAtOn c s = match st.releaseLinkOn c s with | some (_, t, _) => t | none => 0 := by
  unfold releaseAtOn releaseLinkOn SchedContext.releaseLinkOn
  cases st.getSchedContext? s with
  | none => rfl
  | some sc => by_cases h : sc.releaseCoreCode = coreWord c <;> simp [h]

theorem releasePrevOn_eq (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    st.releasePrevOn c s = match st.releaseLinkOn c s with | some (_, _, p) => p | none => 0 := by
  unfold releasePrevOn releaseLinkOn SchedContext.releaseLinkOn
  cases st.getSchedContext? s with
  | none => rfl
  | some sc => by_cases h : sc.releaseCoreCode = coreWord c <;> simp [h]

theorem releaseQueuedOn_eq (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    st.releaseQueuedOn c s = (st.releaseLinkOn c s).isSome := by
  unfold releaseQueuedOn releaseLinkOn SchedContext.releaseLinkOn
  cases st.getSchedContext? s with
  | none => rfl
  | some sc => by_cases h : sc.releaseCoreCode = coreWord c <;> simp [h]

theorem releaseLinkOn_of_getSchedContext? {st st' : SystemState} {s : SeLe4n.SchedContextId}
    (h : st'.getSchedContext? s = st.getSchedContext? s) (c : CoreId) :
    st'.releaseLinkOn c s = st.releaseLinkOn c s := by
  unfold releaseLinkOn; rw [h]

/-- Two states hold the same release links: every context's link on every core
reads alike. -/
def ReleaseLinksAgree (st' st : SystemState) : Prop :=
  ∀ c s, st'.releaseLinkOn c s = st.releaseLinkOn c s

namespace ReleaseLinksAgree

theorem refl (st : SystemState) : ReleaseLinksAgree st st := fun _ _ => rfl

theorem trans {a b d : SystemState} (h₁ : ReleaseLinksAgree a b) (h₂ : ReleaseLinksAgree b d) :
    ReleaseLinksAgree a d := fun c s => (h₁ c s).trans (h₂ c s)

theorem of_getSchedContext? {st st' : SystemState}
    (h : ∀ s, st'.getSchedContext? s = st.getSchedContext? s) : ReleaseLinksAgree st' st :=
  fun c s => releaseLinkOn_of_getSchedContext? (h s) c

theorem of_objects_eq {st st' : SystemState} (h : st'.objects = st.objects) :
    ReleaseLinksAgree st' st :=
  of_getSchedContext? fun s => by unfold getSchedContext?; rw [h]

theorem nextOn {st st' : SystemState} (h : ReleaseLinksAgree st' st) (c : CoreId) :
    st'.releaseNextOn c = st.releaseNextOn c :=
  funext fun s => by rw [releaseNextOn_eq, releaseNextOn_eq, h c s]

theorem atOn {st st' : SystemState} (h : ReleaseLinksAgree st' st) (c : CoreId) :
    st'.releaseAtOn c = st.releaseAtOn c :=
  funext fun s => by rw [releaseAtOn_eq, releaseAtOn_eq, h c s]

theorem prevOn {st st' : SystemState} (h : ReleaseLinksAgree st' st) (c : CoreId) :
    st'.releasePrevOn c = st.releasePrevOn c :=
  funext fun s => by rw [releasePrevOn_eq, releasePrevOn_eq, h c s]

theorem queuedOn {st st' : SystemState} (h : ReleaseLinksAgree st' st) (c : CoreId) :
    st'.releaseQueuedOn c = st.releaseQueuedOn c :=
  funext fun s => by rw [releaseQueuedOn_eq, releaseQueuedOn_eq, h c s]

end ReleaseLinksAgree

/-- A context write that keeps the release fields keeps every release link. -/
theorem ReleaseLinksAgree.mapSchedContextInPlace (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext)
    (hg : ∀ sc, (g sc).releaseCoreCode = sc.releaseCoreCode ∧
      (g sc).releaseNextCode = sc.releaseNextCode ∧ (g sc).releaseAt = sc.releaseAt ∧
      (g sc).releasePrevCode = sc.releasePrevCode) :
    ReleaseLinksAgree (st.mapSchedContextInPlace s g) st := by
  intro c y
  by_cases hy : y = s
  · subst hy
    unfold releaseLinkOn
    rw [mapSchedContextInPlace_getSchedContext?_self]
    cases st.getSchedContext? y with
    | none => rfl
    | some sc =>
      obtain ⟨h1, h2, h3, h4⟩ := hg sc
      simp only [Option.map_some, SchedContext.releaseLinkOn, h1, h2, h3, h4]
  · exact releaseLinkOn_of_getSchedContext? (mapSchedContextInPlace_getSchedContext?_ne _ _ _ hy) c

/-- An object's release link on core `c`: a context's, none for any other
object or an empty slot. -/
noncomputable def objReleaseLinkOn : Option KernelObject → CoreId → Option (UInt32 × UInt64 × UInt32)
  | some (.schedContext sc), c => sc.releaseLinkOn c
  | _, _ => none

theorem releaseLinkOn_eq_obj (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    st.releaseLinkOn c s = objReleaseLinkOn st.objects[s.toObjId]? c := by
  unfold releaseLinkOn getSchedContext?
  rcases st.objects[s.toObjId]? with _ | o
  · rfl
  · cases o <;> rfl

/-- Two stores whose every slot gives the same release links hold the same
release links. -/
theorem ReleaseLinksAgree.of_objReleaseLinkOn {st st' : SystemState}
    (h : ∀ (k : SeLe4n.ObjId) c, objReleaseLinkOn st'.objects[k]? c = objReleaseLinkOn st.objects[k]? c) :
    ReleaseLinksAgree st' st := fun c s => by
  rw [releaseLinkOn_eq_obj, releaseLinkOn_eq_obj]; exact h _ c

/-- Two stores agreeing up to a rewrite that keeps every object's release links
hold the same release links. -/
theorem ReleaseLinksAgree.of_map {st st' : SystemState} (g : KernelObject → KernelObject)
    (hg : ∀ o c, objReleaseLinkOn (some (g o)) c = objReleaseLinkOn (some o) c)
    (h : ∀ k : SeLe4n.ObjId, (st'.objects[k]?).map g = (st.objects[k]?).map g) :
    ReleaseLinksAgree st' st :=
  .of_objReleaseLinkOn fun k c => by
    have e := h k
    revert e
    cases st'.objects[k]? <;> cases st.objects[k]? <;> intro e
    · rfl
    · cases e
    · cases e
    · rename_i a b
      simp only [Option.map_some, Option.some.injEq] at e
      rw [← hg a c, e, hg b c]

/-- An insert whose object gives its slot's release links holds the release
links. -/
theorem ReleaseLinksAgree.insert {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hO : st'.objects = st.objects.insert k o)
    (h : ∀ c, objReleaseLinkOn (some o) c = objReleaseLinkOn st.objects[k]? c) :
    ReleaseLinksAgree st' st :=
  .of_objReleaseLinkOn fun x c => by
    rw [hO]
    by_cases hx : x = k
    · subst hx
      have e : (st.objects.insert x o)[x]? = some o :=
        ObjectStore.getElem?_insert_self st.objects x o hInv
      rw [e]; exact h c
    · have e : (st.objects.insert k o)[x]? = st.objects[x]? :=
        ObjectStore.getElem?_insert_ne st.objects o hx hInv
      rw [e]

/-! ## The agreement -/

/-- The contexts core `c`'s abstract release queue holds, in order. -/
noncomputable abbrev releaseIds (st : SystemState) (c : CoreId) : List SeLe4n.SchedContextId :=
  (st.scheduler.replenishQueueOnCore c).entries.map Prod.fst

/-- WS-ZA ZA6.3: core `c`'s release queue and the contexts agree — reading
from the core's head along the contexts' links gives the abstract queue's
contexts in order, each once; a context is on the queue exactly when its link
names core `c`; each link holds its entry's release time; the core's count is
the queue's length; and every context after the first names the one before it. -/
-- A conjunction, not a structure, so a step that keeps the objects and the
-- scheduler (a record update of another field) keeps it definitionally, as the
-- run-queue agreement is kept; the parts are read by name below.
def releaseQueueRefinedOnCore (st : SystemState) (c : CoreId) : Prop :=
  Chain (st.releaseNextOn c) (st.scheduler.releaseHeadOnCore c) (st.releaseIds c) ∧
  (st.releaseIds c).Nodup ∧
  (∀ s, st.releaseQueuedOn c s = true ↔ s ∈ st.releaseIds c) ∧
  (∀ e ∈ (st.scheduler.replenishQueueOnCore c).entries, st.releaseAtOn c e.1 = e.2) ∧
  st.scheduler.releaseCountOnCore c = (st.scheduler.replenishQueueOnCore c).entries.length ∧
  (∀ s ∈ st.releaseIds c, s.val ≠ 0) ∧
  Back (st.releasePrevOn c) (st.releaseIds c)

namespace releaseQueueRefinedOnCore

variable {st : SystemState} {c : CoreId}

/-- Reading from the head along the links meets the queue's contexts in order. -/
theorem chain (h : st.releaseQueueRefinedOnCore c) :
    Chain (st.releaseNextOn c) (st.scheduler.releaseHeadOnCore c) (st.releaseIds c) := h.1
/-- Each context is on the queue once. -/
theorem nodup (h : st.releaseQueueRefinedOnCore c) : (st.releaseIds c).Nodup := h.2.1
/-- A context is on the queue exactly when its link names the core. -/
theorem queued (h : st.releaseQueueRefinedOnCore c) :
    ∀ s, st.releaseQueuedOn c s = true ↔ s ∈ st.releaseIds c := h.2.2.1
/-- Each link holds its entry's release time. -/
theorem at_eq (h : st.releaseQueueRefinedOnCore c) :
    ∀ e ∈ (st.scheduler.replenishQueueOnCore c).entries, st.releaseAtOn c e.1 = e.2 := h.2.2.2.1
/-- The core's count is the queue's length. -/
theorem count (h : st.releaseQueueRefinedOnCore c) :
    st.scheduler.releaseCountOnCore c = (st.scheduler.replenishQueueOnCore c).entries.length :=
  h.2.2.2.2.1
/-- No queued context is the reserved id `0`, the link word for none. -/
theorem ne_zero (h : st.releaseQueueRefinedOnCore c) : ∀ s ∈ st.releaseIds c, s.val ≠ 0 :=
  h.2.2.2.2.2.1
/-- Every queued context after the first names the one before it. -/
theorem back (h : st.releaseQueueRefinedOnCore c) : Back (st.releasePrevOn c) (st.releaseIds c) :=
  h.2.2.2.2.2.2

end releaseQueueRefinedOnCore

/-- WS-ZA ZA6.3: every core's release queue agrees with the contexts. -/
def releaseQueueRefined (st : SystemState) : Prop := ∀ c, st.releaseQueueRefinedOnCore c

/-- A transition that leaves every release link, every queue, every head and
every count as they were keeps the agreement. -/
theorem releaseQueueRefined_of_frame {st st' : SystemState} (hL : ReleaseLinksAgree st' st)
    (hQ : st'.scheduler.replenishQueue = st.scheduler.replenishQueue)
    (hH : st'.scheduler.releaseHeadCode = st.scheduler.releaseHeadCode)
    (hC : st'.scheduler.releaseCount = st.scheduler.releaseCount)
    (h : st.releaseQueueRefined) : st'.releaseQueueRefined := by
  intro c
  have hc := h c
  have hRq : st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
    unfold SchedulerState.replenishQueueOnCore; rw [hQ]
  have hHd : st'.scheduler.releaseHeadOnCore c = st.scheduler.releaseHeadOnCore c := by
    unfold SchedulerState.releaseHeadOnCore; rw [hH]
  have hCt : st'.scheduler.releaseCountOnCore c = st.scheduler.releaseCountOnCore c := by
    unfold SchedulerState.releaseCountOnCore; rw [hC]
  have hIds : st'.releaseIds c = st.releaseIds c := by unfold releaseIds; rw [hRq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL.nextOn c, hHd, hIds]; exact hc.chain
  · rw [hIds]; exact hc.nodup
  · intro s; rw [hL.queuedOn c, hIds]; exact hc.queued s
  · intro e he; rw [hL.atOn c]; rw [hRq] at he; exact hc.at_eq e he
  · rw [hCt, hRq]; exact hc.count
  · rw [hIds]; exact hc.ne_zero
  · rw [hL.prevOn c, hIds]; exact hc.back

/-- **Empty release queues agree with contexts linked into none**: every core's
abstract queue empty, its head and count `0`, and no context linked on it. -/
theorem releaseQueueRefined_of_empty {st : SystemState}
    (hQ : ∀ c, (st.scheduler.replenishQueueOnCore c).entries = [])
    (hH : ∀ c, st.scheduler.releaseHeadOnCore c = 0)
    (hC : ∀ c, st.scheduler.releaseCountOnCore c = 0)
    (hL : ∀ c s, st.releaseQueuedOn c s = false) : st.releaseQueueRefined := by
  intro c
  have hIds : st.releaseIds c = [] := by unfold releaseIds; rw [hQ c]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hIds, hH c]; exact rfl
  · rw [hIds]; exact List.nodup_nil
  · intro s; rw [hIds, hL c s]; simp
  · intro e he; rw [hQ c] at he; cases he
  · rw [hC c, hQ c]; rfl
  · rw [hIds]; intro s hs; cases hs
  · rw [hIds]; trivial

/-- The empty state's release queues agree with its (absent) contexts. -/
theorem default_releaseQueueRefined : (default : SystemState).releaseQueueRefined :=
  releaseQueueRefined_of_empty
    (fun c => by
      show ((default : SchedulerState).replenishQueueOnCore c).entries = []
      rw [(default_state_perCoreInitialized c).2.2.1]; rfl)
    (fun c => SeLe4n.WordVec32.get_zero _ (SeLe4n.WordVec.fits_of_le SeLe4n.Kernel.Concurrency.numCores_le_wordVec) c)
    (fun c => congrArg UInt64.toNat
      (SeLe4n.WordVec.get_zero _ (SeLe4n.WordVec.fits_of_le SeLe4n.Kernel.Concurrency.numCores_le_wordVec) c))
    (fun c s => by
      have h : (default : SystemState).objects[s.toObjId]? = none :=
        SystemState.default_objects_getElem? _
      unfold releaseQueuedOn getSchedContext?; rw [h])

/-- ...in particular one that writes neither the objects nor the scheduler. -/
theorem releaseQueueRefined_of_objects_scheduler_eq {st st' : SystemState}
    (hO : st'.objects = st.objects) (hS : st'.scheduler = st.scheduler)
    (h : st.releaseQueueRefined) : st'.releaseQueueRefined :=
  releaseQueueRefined_of_frame (.of_objects_eq hO) (congrArg SchedulerState.replenishQueue hS)
    (congrArg SchedulerState.releaseHeadCode hS) (congrArg SchedulerState.releaseCount hS) h

/-- A context write that keeps the release fields keeps the agreement. -/
theorem releaseQueueRefined_mapSchedContextInPlace {st : SystemState} (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext)
    (hg : ∀ sc, (g sc).releaseCoreCode = sc.releaseCoreCode ∧
      (g sc).releaseNextCode = sc.releaseNextCode ∧ (g sc).releaseAt = sc.releaseAt ∧
      (g sc).releasePrevCode = sc.releasePrevCode)
    (h : st.releaseQueueRefined) : (st.mapSchedContextInPlace s g).releaseQueueRefined :=
  releaseQueueRefined_of_frame (.mapSchedContextInPlace st s g hg) rfl rfl rfl h

/-! ## Walks along a core's links

Each walk reads the contexts directly, with no link function built, and is
the corresponding `ReleaseChain` walk over `releaseNextOn` / `releaseAtOn`. -/

/-- The contexts read from code `h` along core `c`'s links, at most `f` of them. -/
noncomputable def releaseWalk (st : SystemState) (c : CoreId) : Nat → UInt32 → List SeLe4n.SchedContextId
  | 0, _ => []
  | f + 1, h => if h = 0 then [] else decode h :: releaseWalk st c f (st.releaseNextOn c (decode h))

/-- The code of the member of core `c`'s queue after which a context released
at `t` goes (`p` for the head). -/
noncomputable def releasePredBefore (st : SystemState) (c : CoreId) (t : UInt64) : Nat → UInt32 → UInt32 → UInt32
  | 0, p, _ => p
  | f + 1, p, h =>
    if h = 0 then p
    else if t < st.releaseAtOn c (decode h) then p
    else releasePredBefore st c t f h (st.releaseNextOn c (decode h))

theorem releasePredBefore_eq (st : SystemState) (c : CoreId) (t : UInt64) :
    ∀ f p h, st.releasePredBefore c t f p h =
      predBefore (st.releaseNextOn c) (st.releaseAtOn c) t f p h
  | 0, _, _ => rfl
  | f + 1, p, h => by
    simp only [releasePredBefore, predBefore, releasePredBefore_eq st c t f]

/-- `releasePredBefore` with its bound on a word (`releasePredBeforeW_eq`): what
compiled code runs, so a turn subtracts no number. -/
def releasePredBeforeW (st : SystemState) (c : CoreId) (t : UInt64) (fuel : UInt64) (p : UInt32) (h : UInt32) : UInt32 :=
  if _hf : fuel = 0 then p
  else if h = 0 then p
  else if t < st.releaseAtOn c (decode h) then p
  else releasePredBeforeW st c t (fuel - 1) h (st.releaseNextOn c (decode h))
  termination_by fuel.toNat
  decreasing_by
    have : fuel.toNat ≠ 0 := fun e => _hf (UInt64.toNat_inj.mp e)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp only [UInt64.reduceToNat]
    omega

theorem releasePredBeforeW_eq (st : SystemState) (c : CoreId) (t : UInt64) :
    ∀ (fuel : UInt64) (p : UInt32) (h : UInt32), st.releasePredBeforeW c t fuel p h =
      st.releasePredBefore c t fuel.toNat p h := by
  intro fuel
  induction hm : fuel.toNat generalizing fuel with
  | zero =>
    intro p h
    have : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hm)
    subst this
    rw [releasePredBeforeW]; rfl
  | succ m ih =>
    intro p h
    have hne : fuel ≠ 0 := fun e => by subst e; simp at hm
    have hf1 : (fuel - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp only [UInt64.reduceToNat]; omega
    rw [releasePredBeforeW, dite_eq_right hne]
    simp only [releasePredBefore]
    split
    · rfl
    · split
      · rfl
      · exact ih _ hf1 _ _

/-- The walk bounded by core `c`'s count word is the walk bounded by its count. -/
theorem releasePredBeforeW_count (st : SystemState) (c : CoreId) (t : UInt64) (p : UInt32) (h : UInt32) :
    st.releasePredBeforeW c t (st.scheduler.releaseCountWordOnCore c) p h =
      st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) p h :=
  releasePredBeforeW_eq st c t _ p h

/-- A list of distinct nonzero context ids is shorter than the word range:
what keeps a release queue's count inside its word. -/
theorem nodup_nonzero_length_le (l : List SeLe4n.SchedContextId) (hnd : l.Nodup)
    (hz : ∀ x ∈ l, x.val ≠ 0) : l.length ≤ 2 ^ 64 - 1 := by
  have hinj : Function.Injective SeLe4n.SchedContextId.val := fun a b e => by
    rw [← SeLe4n.SchedContextId.ofNat_val a, e, SeLe4n.SchedContextId.ofNat_val]
  have h1 : (l.map SeLe4n.SchedContextId.val).Nodup :=
    List.Pairwise.map _ (fun a b hab e => hab (hinj e)) hnd
  have h2 : l.map SeLe4n.SchedContextId.val ⊆ List.range' 1 (2 ^ 64 - 1) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    have := hz x hx
    have hlt : x.val < 2 ^ 64 := UInt64.toNat_lt x.word64
    simp only [List.mem_range'_1]; omega
  simpa using h1.length_le_of_subset h2

/-- Raising core `c`'s count word by one is raising its count by one. -/
theorem releaseCountWord_succ (st : SystemState) (sch : SchedulerState) (c : CoreId) :
    sch.setReleaseCountWordOnCore c (st.scheduler.releaseCountWordOnCore c + 1) =
      sch.setReleaseCountOnCore c (st.scheduler.releaseCountOnCore c + 1) :=
  (SchedulerState.setReleaseCountOnCore_succ sch c _).symm

/-- Lowering core `c`'s count word by one (stopping at zero) is lowering its
count by one. -/
theorem releaseCountWord_pred (st : SystemState) (sch : SchedulerState) (c : CoreId) :
    sch.setReleaseCountWordOnCore c
        (if st.scheduler.releaseCountWordOnCore c = 0 then 0
          else st.scheduler.releaseCountWordOnCore c - 1) =
      sch.setReleaseCountOnCore c (st.scheduler.releaseCountOnCore c - 1) :=
  (SchedulerState.setReleaseCountOnCore_pred sch c _).symm

/-- The code of `s`'s predecessor on core `c`'s queue, `0` when `s` is the
head: the head word says so, and any other member's link names it. -/
@[inline] def releasePredOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : UInt32 :=
  if st.scheduler.releaseHeadOnCore c = code s then 0 else st.releasePrevOn c s

/-! ## The edits -/

/-- The context code `n` names, if any, given the predecessor `p`. -/
noncomputable def releaseSetPrev (st : SystemState) (n p : UInt32) : SystemState :=
  if n = 0 then st else st.mapSchedContextInPlace (decode n) (SchedContext.withReleasePrev p)

/-- WS-ZA ZA6.3: unlink `s` from core `c`'s release queue through the links:
its predecessor (or the head) takes over its successor, its successor takes
over its predecessor, it is marked on no core, and the count drops.  A context not on `c`'s queue is left as it is. -/
noncomputable def releaseUnlinkOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : SystemState :=
  if st.releaseQueuedOn c s then
    let count := st.scheduler.releaseCountOnCore c
    let p := st.releasePredOn c s
    let n := st.releaseNextOn c s
    let st1 := (st.releaseSetPrev n p).mapSchedContextInPlace s SchedContext.leaveRelease
    let st2 := if p = 0 then { st1 with scheduler := st1.scheduler.setReleaseHeadOnCore c n }
      else st1.mapSchedContextInPlace (decode p) (SchedContext.withReleaseNext n)
    { st2 with scheduler := st2.scheduler.setReleaseCountOnCore c (count - 1) }
  else st

/-- `releaseSetPrev`'s object write: the context code `n` names, if any, given
the predecessor `p`, in its slot. -/
@[noinline] def releaseSetPrevObjects (objs : SeLe4n.Model.ObjectStore) (n p : UInt32) :
    SeLe4n.Model.ObjectStore :=
  if n = 0 then objs
  else objs.mapValueAt (decode n).toObjId (mapSchedContextObject (SchedContext.withReleasePrev p))

/-- WS-ZA ZA6.3: `releaseUnlinkOn`'s object writes, handed the predecessor `p`
and the successor `n`: each neighbour (when `s` has one) linked to the other,
and `s` marked on no queue, each context in its slot. -/
@[noinline] def releaseUnlinkObjects (objs : SeLe4n.Model.ObjectStore)
    (s : SeLe4n.SchedContextId) (p n : UInt32) : SeLe4n.Model.ObjectStore :=
  let o := (releaseSetPrevObjects objs n p).mapValueAt s.toObjId
    (mapSchedContextObject SchedContext.leaveRelease)
  if p = 0 then o
  else o.mapValueAt (decode p).toObjId (mapSchedContextObject (SchedContext.withReleaseNext n))

/-- WS-ZA ZA6.3: `releaseUnlinkOn`'s scheduler writes: the head takes over `n`
when `s` was the head (`p = 0`), and the count drops. -/
@[noinline] def releaseUnlinkScheduler (sch : SchedulerState) (c : CoreId) (count : UInt64) (p n : UInt32) :
    SchedulerState :=
  (if p = 0 then sch.setReleaseHeadOnCore c n else sch).setReleaseCountWordOnCore c
    (if count = 0 then 0 else count - 1)

/-- WS-ZA ZA6.3: `releaseUnlinkOn`'s writes, handed the count, the predecessor
`p` and the successor `n` it read: one record update whose fields are calls
(`releaseUnlinkObjects`, `releaseUnlinkScheduler`), so every read is taken
before the state is written and the update reuses the state's cell. -/
@[noinline] def releaseUnlinkWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (count : UInt64) (p n : UInt32) : SystemState :=
  { st with objects := releaseUnlinkObjects st.objects s p n
            scheduler := releaseUnlinkScheduler st.scheduler c count p n }

/-- WS-ZA ZA6.3: the compiled `releaseUnlinkOn`: the links read, then written by
one call (`releaseUnlinkWrite`).  Compiled as written, the specification took
the state's fields apart before its last read of the state, so its write built
a new state.  Proven equal (`releaseUnlinkOn_eq_impl`). -/
def releaseUnlinkOnImpl (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    SystemState :=
  if st.releaseQueuedOn c s then
    let count := st.scheduler.releaseCountWordOnCore c
    st.releaseUnlinkWrite c s count
      (st.releasePredOn c s) (st.releaseNextOn c s)
  else st

@[csimp] theorem releaseUnlinkOn_eq_impl : @releaseUnlinkOn = @releaseUnlinkOnImpl := by
  funext st c s
  unfold releaseUnlinkOn releaseUnlinkOnImpl releaseUnlinkWrite releaseUnlinkObjects
    releaseUnlinkScheduler releaseSetPrevObjects releaseSetPrev mapSchedContextInPlace
  simp only [releaseCountWord_pred]
  split
  · split <;> split <;> rfl
  · rfl

/-- WS-ZA ZA6.3: drop `s`, which is on core `c`'s release queue, from it — the
links unlinked (`releaseUnlinkOn`) and the abstract queue's removal written. -/
def releaseRemoveQueued (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    SystemState :=
  let st' := st.releaseUnlinkOn c s
  { st' with
    scheduler := st'.scheduler.setReplenishQueueOnCore c
      ((st.scheduler.replenishQueueOnCore c).remove s) }

/-- WS-ZA ZA6.3: drop `s` from core `c`'s release queue when it is on it
(`releaseRemoveQueued`), and leave the state as it is when it is not: seL4-MCS's
`tcbReleaseRemove`, which reads `tcbInReleaseQueue` before it writes anything.
The test is the context's own link, so a context on no queue costs one read. -/
def releaseRemoveOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : SystemState :=
  if st.releaseQueuedOn c s then st.releaseRemoveQueued c s else st

/-- The removal of a queued context is `releaseRemoveQueued`. -/
theorem releaseRemoveOn_of_queued {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    (hq : st.releaseQueuedOn c s = true) : st.releaseRemoveOn c s = st.releaseRemoveQueued c s := by
  unfold releaseRemoveOn; rw [ite_eq_left hq]

/-- The removal of a context on no queue of `c` changes nothing. -/
theorem releaseRemoveOn_of_not_queued {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    (hq : st.releaseQueuedOn c s = false) : st.releaseRemoveOn c s = st := by
  unfold releaseRemoveOn; rw [ite_eq_right (by simp [hq])]

/-- WS-ZA ZA6.3: link `s`, released at `t`, into core `c`'s release queue at
its sorted place — after every member released no later than `t`, as
`ReplenishQueue.insertSorted` places the entry — and count it. -/
noncomputable def releaseLinkIn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    SystemState :=
  let head := st.scheduler.releaseHeadOnCore c
  let count := st.scheduler.releaseCountOnCore c
  let p := st.releasePredBefore c t count 0 head
  let n := if p = 0 then head else st.releaseNextOn c (decode p)
  let st1 := (st.releaseSetPrev n (code s)).mapSchedContextInPlace s
    (SchedContext.joinRelease c n p t)
  let st2 := if p = 0 then { st1 with scheduler := st1.scheduler.setReleaseHeadOnCore c (code s) }
    else st1.mapSchedContextInPlace (decode p) (SchedContext.withReleaseNext (code s))
  { st2 with scheduler := st2.scheduler.setReleaseCountOnCore c (count + 1) }

/-- WS-ZA ZA6.3: `releaseLinkIn`'s object writes, handed the predecessor `p` and
the successor `n`: `s` linked between them at `t` on core `c`, and each
neighbour (when it has one) linked to `s`, each context in its slot. -/
@[noinline] def releaseLinkObjects (objs : SeLe4n.Model.ObjectStore) (c : CoreId)
    (s : SeLe4n.SchedContextId) (t : UInt64) (p n : UInt32) : SeLe4n.Model.ObjectStore :=
  let o := (releaseSetPrevObjects objs n (code s)).mapValueAt s.toObjId
    (mapSchedContextObject (SchedContext.joinRelease c n p t))
  if p = 0 then o
  else o.mapValueAt (decode p).toObjId (mapSchedContextObject (SchedContext.withReleaseNext (code s)))

/-- WS-ZA ZA6.3: `releaseLinkIn`'s scheduler writes: `s` is the head when it has
no predecessor (`p = 0`), and the count rises. -/
@[noinline] def releaseLinkScheduler (sch : SchedulerState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (count : UInt64) (p : UInt32) : SchedulerState :=
  (if p = 0 then sch.setReleaseHeadOnCore c (code s) else sch).setReleaseCountWordOnCore c (count + 1)

/-- WS-ZA ZA6.3: `releaseLinkIn`'s writes, handed the count, the predecessor `p`
and the successor `n` it read: one record update whose fields are calls, as
`releaseUnlinkWrite` is. -/
@[noinline] def releaseLinkWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) (count : UInt64) (p n : UInt32) : SystemState :=
  { st with objects := releaseLinkObjects st.objects c s t p n
            scheduler := releaseLinkScheduler st.scheduler c s count p }

/-- WS-ZA ZA6.3: the compiled `releaseLinkIn`: the place read, then written by one
call (`releaseLinkWrite`).  Proven equal (`releaseLinkIn_eq_impl`). -/
def releaseLinkInImpl (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    SystemState :=
  let head := st.scheduler.releaseHeadOnCore c
  let count := st.scheduler.releaseCountWordOnCore c
  let p := st.releasePredBeforeW c t count 0 head
  st.releaseLinkWrite c s t count p (if p = 0 then head else st.releaseNextOn c (decode p))

@[csimp] theorem releaseLinkIn_eq_impl : @releaseLinkIn = @releaseLinkInImpl := by
  funext st c s t
  unfold releaseLinkIn releaseLinkInImpl releaseLinkWrite releaseLinkObjects releaseLinkScheduler
    releaseSetPrevObjects releaseSetPrev mapSchedContextInPlace
  dsimp only
  simp only [releasePredBeforeW_count, releaseCountWord_succ]
  split <;> split <;> rfl

/-- Does context `s`'s link name a core?  Read from the context alone. -/
@[inline] def releaseQueuedAnywhere (st : SystemState) (s : SeLe4n.SchedContextId) : Bool :=
  match st.getSchedContext? s with
  | some sc => decide (sc.releaseCoreCode < noReleaseCoreWord)
  | none => false

/-- The insert of a context on no queue: linked in and the abstract queue's
insert written. -/
def releaseInsertFresh (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    SystemState :=
  let st' := st.releaseLinkIn c s t
  { st' with
    scheduler := st'.scheduler.setReplenishQueueOnCore c
      ((st.scheduler.replenishQueueOnCore c).insert s t) }

/-- WS-ZA ZA6.3: queue context `s`'s release at `t` on core `c` — linked in at
its sorted place and the abstract queue's insert written.  A context already
on a release queue, or no context, is left as it is: every caller queues a
context that is on none (seL4's `tcbReleaseEnqueue` asserts the same).  The
reserved id `0` is the link word for none, so it is never queued. -/
def releaseInsertOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    SystemState :=
  if st.releaseQueuedAnywhere s || (st.getSchedContext? s).isNone || s.word == 0 then st
  else st.releaseInsertFresh c s t

/-! ## What the edits write -/

@[simp] theorem _root_.SeLe4n.Kernel.SchedContext.releaseLinkOn_leaveRelease (sc : SchedContext)
    (c : CoreId) : sc.leaveRelease.releaseLinkOn c = none := by
  simp [SchedContext.leaveRelease, SchedContext.releaseLinkOn]

theorem _root_.SeLe4n.Kernel.SchedContext.releaseLinkOn_withReleaseNext (sc : SchedContext)
    (n : UInt32) (c : CoreId) :
    (sc.withReleaseNext n).releaseLinkOn c = (sc.releaseLinkOn c).map fun l => (n, l.2) := by
  unfold SchedContext.withReleaseNext SchedContext.releaseLinkOn
  by_cases h : sc.releaseCoreCode = coreWord c <;> simp [h]

theorem _root_.SeLe4n.Kernel.SchedContext.releaseLinkOn_joinRelease (sc : SchedContext)
    (c c' : CoreId) (n p : UInt32) (t : UInt64) :
    (sc.joinRelease c n p t).releaseLinkOn c' = if c' = c then some (n, t, p) else none := by
  unfold SchedContext.joinRelease SchedContext.releaseLinkOn
  by_cases h : c' = c
  · subst h; simp
  · have : ¬ (coreWord c = coreWord c') := fun e => h (coreWord_inj.mp e).symm
    simp [h, this]

theorem _root_.SeLe4n.Kernel.SchedContext.releaseLinkOn_withReleasePrev (sc : SchedContext)
    (p : UInt32) (c : CoreId) :
    (sc.withReleasePrev p).releaseLinkOn c = (sc.releaseLinkOn c).map fun l => (l.1, l.2.1, p) := by
  unfold SchedContext.withReleasePrev SchedContext.releaseLinkOn
  by_cases h : sc.releaseCoreCode = coreWord c <;> simp [h]

theorem releaseLinkOn_mapSchedContextInPlace_self (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (c : CoreId) :
    (st.mapSchedContextInPlace s g).releaseLinkOn c s =
      (st.getSchedContext? s).bind fun sc => (g sc).releaseLinkOn c := by
  unfold releaseLinkOn
  rw [mapSchedContextInPlace_getSchedContext?_self]
  cases st.getSchedContext? s <;> rfl

theorem releaseLinkOn_mapSchedContextInPlace_ne (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) (c : CoreId) {y : SeLe4n.SchedContextId} (hy : y ≠ s) :
    (st.mapSchedContextInPlace s g).releaseLinkOn c y = st.releaseLinkOn c y :=
  releaseLinkOn_of_getSchedContext? (mapSchedContextInPlace_getSchedContext?_ne _ _ _ hy) c

@[simp] theorem releaseLinkOn_withScheduler (st : SystemState) (sch : SchedulerState) (c : CoreId)
    (s : SeLe4n.SchedContextId) :
    ({ st with scheduler := sch } : SystemState).releaseLinkOn c s = st.releaseLinkOn c s := rfl

@[simp] theorem releaseNextOn_withScheduler (st : SystemState) (sch : SchedulerState) (c : CoreId)
    (s : SeLe4n.SchedContextId) :
    ({ st with scheduler := sch } : SystemState).releaseNextOn c s = st.releaseNextOn c s := rfl

@[simp] theorem releaseAtOn_withScheduler (st : SystemState) (sch : SchedulerState) (c : CoreId)
    (s : SeLe4n.SchedContextId) :
    ({ st with scheduler := sch } : SystemState).releaseAtOn c s = st.releaseAtOn c s := rfl

@[simp] theorem releaseQueuedOn_withScheduler (st : SystemState) (sch : SchedulerState) (c : CoreId)
    (s : SeLe4n.SchedContextId) :
    ({ st with scheduler := sch } : SystemState).releaseQueuedOn c s = st.releaseQueuedOn c s := rfl

/-! ### What the previous-link write leaves -/

/-- The write names one context's predecessor and leaves every other link. -/
theorem releaseLinkOn_releaseSetPrev (st : SystemState) (n p : UInt32) (c : CoreId)
    (y : SeLe4n.SchedContextId) :
    (st.releaseSetPrev n p).releaseLinkOn c y =
      if n ≠ 0 ∧ y = decode n then (st.releaseLinkOn c y).map fun l => (l.1, l.2.1, p)
      else st.releaseLinkOn c y := by
  unfold releaseSetPrev
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn]
    by_cases hy : y = decode n
    · subst hy
      rw [ite_eq_left ⟨hn, rfl⟩, releaseLinkOn_mapSchedContextInPlace_self]
      unfold releaseLinkOn
      cases st.getSchedContext? (decode n) with
      | none => rfl
      | some sc => simp [SchedContext.releaseLinkOn_withReleasePrev]
    · rw [ite_eq_right (fun e => hy e.2), releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hy]

theorem releaseNextOn_releaseSetPrev (st : SystemState) (n p : UInt32) (c : CoreId)
    (y : SeLe4n.SchedContextId) :
    (st.releaseSetPrev n p).releaseNextOn c y = st.releaseNextOn c y := by
  rw [releaseNextOn_eq, releaseNextOn_eq, releaseLinkOn_releaseSetPrev]
  by_cases e : n ≠ 0 ∧ y = decode n
  · rw [ite_eq_left e]; rcases st.releaseLinkOn c y with _ | ⟨a, b, d⟩ <;> rfl
  · rw [ite_eq_right e]

theorem releaseAtOn_releaseSetPrev (st : SystemState) (n p : UInt32) (c : CoreId)
    (y : SeLe4n.SchedContextId) :
    (st.releaseSetPrev n p).releaseAtOn c y = st.releaseAtOn c y := by
  rw [releaseAtOn_eq, releaseAtOn_eq, releaseLinkOn_releaseSetPrev]
  by_cases e : n ≠ 0 ∧ y = decode n
  · rw [ite_eq_left e]; rcases st.releaseLinkOn c y with _ | ⟨a, b, d⟩ <;> rfl
  · rw [ite_eq_right e]

theorem releaseLinkOn_isSome_releaseSetPrev (st : SystemState) (n p : UInt32) (c : CoreId)
    (y : SeLe4n.SchedContextId) :
    ((st.releaseSetPrev n p).releaseLinkOn c y).isSome = (st.releaseLinkOn c y).isSome := by
  rw [releaseLinkOn_releaseSetPrev]
  split
  · exact Option.isSome_map
  · rfl

theorem releasePrevOn_releaseSetPrev_ne (st : SystemState) (n p : UInt32) (c : CoreId)
    {y : SeLe4n.SchedContextId} (h : ¬(n ≠ 0 ∧ y = decode n)) :
    (st.releaseSetPrev n p).releasePrevOn c y = st.releasePrevOn c y := by
  rw [releasePrevOn_eq, releasePrevOn_eq, releaseLinkOn_releaseSetPrev, ite_eq_right h]

theorem releasePrevOn_releaseSetPrev_self (st : SystemState) (n p : UInt32) (c : CoreId)
    {y : SeLe4n.SchedContextId} (h : n ≠ 0 ∧ y = decode n)
    (hy : (st.releaseLinkOn c y).isSome) :
    (st.releaseSetPrev n p).releasePrevOn c y = p := by
  rw [releasePrevOn_eq, releaseLinkOn_releaseSetPrev, ite_eq_left h]
  cases e : st.releaseLinkOn c y with
  | none => rw [e] at hy; cases hy
  | some l => rfl

theorem releaseSetPrev_getSchedContext?_isSome (st : SystemState) (n p : UInt32)
    (y : SeLe4n.SchedContextId) :
    ((st.releaseSetPrev n p).getSchedContext? y).isSome = (st.getSchedContext? y).isSome := by
  unfold releaseSetPrev
  split
  · rfl
  · by_cases hy : y = decode n
    · subst hy; rw [mapSchedContextInPlace_getSchedContext?_self]; exact Option.isSome_map
    · rw [mapSchedContextInPlace_getSchedContext?_ne _ _ _ hy]

/-- `firstCode 0 B` names `B`'s first member, when there is one. -/
theorem firstCode_ne_zero_and_iff {B : List SeLe4n.SchedContextId} (h0 : ∀ x ∈ B, x.val ≠ 0)
    (y : SeLe4n.SchedContextId) :
    (firstCode 0 B ≠ 0 ∧ y = decode (firstCode 0 B)) ↔ B.head? = some y := by
  cases B with
  | nil => simp
  | cons b t =>
    simp only [firstCode_cons, ne_eq, code_ne_zero (h0 b (List.mem_cons_self ..)),
      not_false_eq_true, true_and, decode_code, List.head?_cons, Option.some.injEq]
    exact eq_comm

/-- The link function a core's links read as. -/
noncomputable def nextOfLinks (L : SeLe4n.SchedContextId → Option (UInt32 × UInt64 × UInt32)) (x : SeLe4n.SchedContextId) : UInt32 :=
  match L x with | some (n, _) => n | none => 0

theorem releaseNextOn_eq_nextOfLinks (st : SystemState) (c : CoreId) :
    st.releaseNextOn c = nextOfLinks (st.releaseLinkOn c) :=
  funext fun s => releaseNextOn_eq st c s

/-- A per-core frame: core `c`'s links, queue, head and count as they were keep
core `c`'s agreement. -/
theorem releaseQueueRefinedOnCore_of_frame {st st' : SystemState} {c : CoreId}
    (hL : ∀ s, st'.releaseLinkOn c s = st.releaseLinkOn c s)
    (hQ : (st'.scheduler.replenishQueueOnCore c).entries = (st.scheduler.replenishQueueOnCore c).entries)
    (hH : st'.scheduler.releaseHeadOnCore c = st.scheduler.releaseHeadOnCore c)
    (hC : st'.scheduler.releaseCountOnCore c = st.scheduler.releaseCountOnCore c)
    (h : st.releaseQueueRefinedOnCore c) : st'.releaseQueueRefinedOnCore c := by
  have hN : st'.releaseNextOn c = st.releaseNextOn c := funext fun s => by
    rw [releaseNextOn_eq, releaseNextOn_eq, hL s]
  have hA : st'.releaseAtOn c = st.releaseAtOn c := funext fun s => by
    rw [releaseAtOn_eq, releaseAtOn_eq, hL s]
  have hP : st'.releasePrevOn c = st.releasePrevOn c := funext fun s => by
    rw [releasePrevOn_eq, releasePrevOn_eq, hL s]
  have hQd : st'.releaseQueuedOn c = st.releaseQueuedOn c := funext fun s => by
    rw [releaseQueuedOn_eq, releaseQueuedOn_eq, hL s]
  have hIds : st'.releaseIds c = st.releaseIds c := by unfold releaseIds; rw [hQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN, hH, hIds]; exact h.chain
  · rw [hIds]; exact h.nodup
  · intro s; rw [hQd, hIds]; exact h.queued s
  · intro e he; rw [hA]; rw [hQ] at he; exact h.at_eq e he
  · rw [hC, hQ]; exact h.count
  · rw [hIds]; exact h.ne_zero
  · rw [hP, hIds]; exact h.back

theorem releaseLinkOn_ne_core {st : SystemState} {c c' : CoreId} (hne : c' ≠ c)
    {x : SeLe4n.SchedContextId} (hq : (st.releaseLinkOn c x).isSome) : st.releaseLinkOn c' x = none := by
  unfold releaseLinkOn at hq ⊢
  cases h : st.getSchedContext? x with
  | none => rfl
  | some sc =>
    rw [h] at hq
    unfold SchedContext.releaseLinkOn at hq ⊢
    by_cases hc : sc.releaseCoreCode = coreWord c
    · have : ¬ sc.releaseCoreCode = coreWord c' := fun e => hne (coreWord_inj.mp (e.symm.trans hc))
      simp [this]
    · simp [hc] at hq

/-- Unlinking writes `s`'s link away and its predecessor's successor over the
links the previous-link write left. -/
theorem releaseLinkOn_releaseUnlinkOn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (hq : st.releaseQueuedOn c s = true) (c' : CoreId) (y : SeLe4n.SchedContextId) :
    (st.releaseUnlinkOn c s).releaseLinkOn c' y =
      let p := st.releasePredOn c s
      let st0 := st.releaseSetPrev (st.releaseNextOn c s) p
      if y = s then none
      else if p ≠ 0 ∧ y = decode p then
        (st0.releaseLinkOn c' y).map fun l => (st.releaseNextOn c s, l.2)
      else st0.releaseLinkOn c' y := by
  unfold releaseUnlinkOn
  rw [ite_eq_left hq]
  dsimp only
  rw [releaseLinkOn_withScheduler]
  generalize st.releasePredOn c s = p
  generalize st.releaseNextOn c s = n
  generalize st.releaseSetPrev n p = st0
  have hS : ∀ c'', (st0.mapSchedContextInPlace s SchedContext.leaveRelease).releaseLinkOn c'' s = none := by
    intro c''
    rw [releaseLinkOn_mapSchedContextInPlace_self]
    cases st0.getSchedContext? s <;> simp
  by_cases hp : p = 0
  · simp only [hp, ite_true, releaseLinkOn_withScheduler, ne_eq, not_true_eq_false, false_and,
      ite_false]
    by_cases hy : y = s
    · subst hy; simp [hS]
    · simp [hy, releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hy]
  · simp only [hp, ite_false, ne_eq, not_false_eq_true, true_and]
    by_cases hy : y = s
    · subst hy
      by_cases hd : y = decode p
      · rw [← hd, releaseLinkOn_mapSchedContextInPlace_self, mapSchedContextInPlace_getSchedContext?_self]
        cases st0.getSchedContext? y <;> simp [SchedContext.releaseLinkOn_withReleaseNext]
      · rw [releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hd, hS]; simp
    · by_cases hd : y = decode p
      · subst hd
        rw [releaseLinkOn_mapSchedContextInPlace_self]
        rw [mapSchedContextInPlace_getSchedContext?_ne _ _ _ hy]
        simp only [hy, ite_false, ite_true]
        unfold releaseLinkOn
        cases st0.getSchedContext? (decode p) with
        | none => rfl
        | some sc => simp [SchedContext.releaseLinkOn_withReleaseNext]
      · rw [releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hd,
          releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hy]
        simp [hy, hd]

theorem releaseUnlinkOn_scheduler (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    (st.releaseUnlinkOn c s).scheduler =
      if st.releaseQueuedOn c s then
        (if st.releasePredOn c s = 0 then
          st.scheduler.setReleaseHeadOnCore c (st.releaseNextOn c s)
        else st.scheduler).setReleaseCountOnCore c (st.scheduler.releaseCountOnCore c - 1)
      else st.scheduler := by
  unfold releaseUnlinkOn releaseSetPrev
  split
  · dsimp only; split <;> split <;> rfl
  · rfl

/-- Unlinking writes only the objects and the scheduler. -/
theorem releaseUnlinkOn_eta (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    st.releaseUnlinkOn c s = { st with
      objects := (st.releaseUnlinkOn c s).objects
      scheduler := (st.releaseUnlinkOn c s).scheduler } := by
  unfold releaseUnlinkOn releaseSetPrev
  split
  · dsimp only; split <;> split <;> rfl
  · rfl

theorem releaseUnlinkOn_replenishQueue (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    (st.releaseUnlinkOn c s).scheduler.replenishQueue = st.scheduler.replenishQueue := by
  rw [releaseUnlinkOn_scheduler]; split
  · split <;> rfl
  · rfl

/-! ### List facts the edits rest on -/

/-- A context named in an entry list splits it at that entry. -/
theorem entries_split_of_mem {es : List (SeLe4n.SchedContextId × UInt64)} {s : SeLe4n.SchedContextId}
    (h : s ∈ es.map Prod.fst) :
    ∃ Ae t Be, es = Ae ++ (s, t) :: Be := by
  obtain ⟨⟨s', t⟩, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨Ae, Be, rfl⟩ := List.append_of_mem he
  exact ⟨Ae, t, Be, rfl⟩

/-- Removing a context from a duplicate-free entry list drops its one entry. -/
theorem filter_ne_of_split {Ae Be : List (SeLe4n.SchedContextId × UInt64)} {s : SeLe4n.SchedContextId}
    {t : UInt64} (hnd : ((Ae ++ (s, t) :: Be).map Prod.fst).Nodup) :
    (Ae ++ (s, t) :: Be).filter (fun (id, _) => !(id == s)) = Ae ++ Be := by
  rw [List.map_append, List.map_cons, List.nodup_append] at hnd
  obtain ⟨_, hndB, hdis⟩ := hnd
  have hA : ∀ e ∈ Ae, e.1 ≠ s := fun e he h =>
    hdis e.1 (List.mem_map.mpr ⟨e, he, rfl⟩) s (List.mem_cons_self ..) h
  have hB : ∀ e ∈ Be, e.1 ≠ s := fun e he h =>
    (List.nodup_cons.mp hndB).1 (List.mem_map.mpr ⟨e, he, h⟩)
  rw [List.filter_append, List.filter_cons]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [List.filter_eq_self.mpr (fun e he => by simpa using hA e he),
    List.filter_eq_self.mpr (fun e he => by simpa using hB e he)]

/-- Removing a context a list does not name leaves its entries as they are. -/
theorem filter_ne_of_not_mem {es : List (SeLe4n.SchedContextId × UInt64)} {s : SeLe4n.SchedContextId}
    (h : s ∉ es.map Prod.fst) : es.filter (fun (id, _) => !(id == s)) = es :=
  List.filter_eq_self.mpr fun e he => by
    have : e.1 ≠ s := fun h' => h (List.mem_map.mpr ⟨e, he, h'⟩)
    simpa using this

/-! ### Removal keeps the agreement -/

theorem releaseLinkOn_isSome_iff_queued (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    (st.releaseLinkOn c s).isSome = true ↔ st.releaseQueuedOn c s = true := by
  rw [releaseQueuedOn_eq]

theorem nextOfLinks_map_some {L : SeLe4n.SchedContextId → Option (UInt32 × UInt64 × UInt32)} {z : SeLe4n.SchedContextId}
    {n : UInt32} (h : (L z).isSome) :
    (match (L z).map (fun l => (n, l.2)) with | some (m, _) => m | none => 0) = n := by
  cases e : L z with
  | none => rw [e] at h; cases h
  | some l => rfl

/-- `lastCode 0 A` names `A`'s last member, when there is one. -/
theorem lastCode_ne_zero_and_iff {A : List SeLe4n.SchedContextId} (h0 : ∀ x ∈ A, x.val ≠ 0)
    (y : SeLe4n.SchedContextId) :
    (lastCode 0 A ≠ 0 ∧ y = decode (lastCode 0 A)) ↔ A.getLast? = some y := by
  rw [lastCode_eq_getLast?]
  cases hl : A.getLast? with
  | none => simp
  | some z =>
    have hz := code_ne_zero (h0 z (List.mem_of_getLast? hl))
    simp only [ne_eq, hz, not_false_eq_true, true_and, decode_code, Option.some.injEq]
    exact eq_comm

/-- The queued case of removal: the unlink is `chain_unlink` at `s`'s place. -/
theorem releaseRemoveOn_refined_of_queued {st : SystemState} (h : st.releaseQueueRefined)
    (c : CoreId) (s : SeLe4n.SchedContextId) (hq : st.releaseQueuedOn c s = true) (c' : CoreId) :
    (st.releaseRemoveOn c s).releaseQueueRefinedOnCore c' := by
  rw [releaseRemoveOn_of_queued hq]
  have hc := h c
  obtain ⟨Ae, t, Be, hes⟩ := entries_split_of_mem ((hc.queued s).mp hq)
  have hIds : st.releaseIds c = Ae.map Prod.fst ++ s :: Be.map Prod.fst := by
    simp only [releaseIds, hes, List.map_append, List.map_cons]
  generalize hA : Ae.map Prod.fst = A at hIds
  generalize hB : Be.map Prod.fst = B at hIds
  have hnd : (A ++ s :: B).Nodup := hIds ▸ hc.nodup
  have hsA : s ∉ A := fun m => (List.nodup_append.mp hnd).2.2 s m s (List.mem_cons_self ..) rfl
  have hsB : s ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hchain : Chain (st.releaseNextOn c) (st.scheduler.releaseHeadOnCore c) (A ++ s :: B) :=
    hIds ▸ hc.chain
  have hZ : ∀ x ∈ A ++ s :: B, x.val ≠ 0 := hIds ▸ hc.ne_zero
  have hZA : ∀ x ∈ A, x.val ≠ 0 := fun x hx => hZ x (List.mem_append_left _ hx)
  have hback : Back (st.releasePrevOn c) (A ++ s :: B) := hIds ▸ hc.back
  have hZB : ∀ x ∈ B, x.val ≠ 0 := fun x hx =>
    hZ x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  have hp : st.releasePredOn c s = lastCode 0 A := by
    unfold releasePredOn
    rw [hchain.head_eq]
    cases A with
    | nil => exact ite_eq_left rfl
    | cons x r =>
      rw [ite_eq_right (fun e => hsA (by rw [← code_inj e]; exact List.mem_cons_self ..))]
      exact hback.prev_eq (List.cons_ne_nil _ _)
  have hn : st.releaseNextOn c s = firstCode 0 B := hchain.next_eq
  generalize hst0 : st.releaseSetPrev (firstCode 0 B) (lastCode 0 A) = st0
  have hN0 : ∀ y, st0.releaseNextOn c y = st.releaseNextOn c y := fun y => by
    rw [← hst0]; exact releaseNextOn_releaseSetPrev ..
  have hA0 : ∀ y, st0.releaseAtOn c y = st.releaseAtOn c y := fun y => by
    rw [← hst0]; exact releaseAtOn_releaseSetPrev ..
  have hI0 : ∀ c'' y, (st0.releaseLinkOn c'' y).isSome = (st.releaseLinkOn c'' y).isSome :=
    fun c'' y => by rw [← hst0]; exact releaseLinkOn_isSome_releaseSetPrev ..
  -- what the unlink wrote, link by link
  have hLk : ∀ c'' y, (st.releaseRemoveQueued c s).releaseLinkOn c'' y =
      if y = s then none
      else if A.getLast? = some y then
        (st0.releaseLinkOn c'' y).map fun l => (st.releaseNextOn c s, l.2)
      else st0.releaseLinkOn c'' y := fun c'' y => by
    have e := releaseLinkOn_releaseUnlinkOn st c s hq c'' y
    rw [hp] at e
    simp only at e
    rw [show st.releaseSetPrev (st.releaseNextOn c s) (lastCode 0 A) = st0 by rw [hn, hst0]] at e
    show (st.releaseUnlinkOn c s).releaseLinkOn c'' y = _
    rw [e]
    by_cases hy : y = s
    · simp [hy]
    · rw [ite_eq_right hy, ite_eq_right hy]
      by_cases hl : A.getLast? = some y
      · rw [ite_eq_left ((lastCode_ne_zero_and_iff hZA y).mpr hl), ite_eq_left hl]
      · rw [ite_eq_right (fun e => hl ((lastCode_ne_zero_and_iff hZA y).mp e)), ite_eq_right hl]
  have hMemQ : ∀ y ∈ A ++ s :: B, (st.releaseLinkOn c y).isSome = true := fun y hy => by
    rw [releaseLinkOn_isSome_iff_queued, hc.queued, hIds]; exact hy
  have hLastMem : ∀ z, A.getLast? = some z → z ∈ A := fun z hz => List.mem_of_getLast? hz
  -- the scheduler the removal leaves
  have hSch : (st.releaseRemoveQueued c s).scheduler = (st.releaseUnlinkOn c s).scheduler.setReplenishQueueOnCore c
      ((st.scheduler.replenishQueueOnCore c).remove s) := rfl
  have hUs := releaseUnlinkOn_scheduler st c s
  rw [ite_eq_left hq, hp] at hUs
  have hHd : ∀ d, (st.releaseRemoveQueued c s).scheduler.releaseHeadOnCore d =
      if d = c ∧ lastCode 0 A = 0 then st.releaseNextOn c s else st.scheduler.releaseHeadOnCore d := by
    intro d
    rw [hSch, SchedulerState.setReplenishQueueOnCore_releaseHeadOnCore, hUs,
      SchedulerState.setReleaseCountOnCore_releaseHeadOnCore']
    by_cases h0 : lastCode 0 A = 0
    · rw [ite_eq_left h0]
      by_cases hd : d = c
      · subst hd; simp [h0]
      · rw [SchedulerState.setReleaseHeadOnCore_releaseHeadOnCore_ne _ _ _ _ (Ne.symm hd)]; simp [hd]
    · rw [ite_eq_right h0]; simp [h0]
  have hCt : ∀ d, (st.releaseRemoveQueued c s).scheduler.releaseCountOnCore d =
      if d = c then st.scheduler.releaseCountOnCore c - 1 else st.scheduler.releaseCountOnCore d := by
    intro d
    rw [hSch, SchedulerState.setReplenishQueueOnCore_releaseCountOnCore, hUs]
    by_cases hd : d = c
    · subst hd; have := st.scheduler.releaseCountOnCore_lt d; simp; omega
    · rw [ite_eq_right hd, SchedulerState.setReleaseCountOnCore_releaseCountOnCore_ne _ _ _ _ (Ne.symm hd)]
      split <;> simp
  rcases Decidable.em (c' = c) with rfl | hne
  · have hndE : ((Ae ++ (s, t) :: Be).map Prod.fst).Nodup := by
      have := hc.nodup; simp only [releaseIds, hes] at this; exact this
    have hQ' : ((st.releaseRemoveQueued c' s).scheduler.replenishQueueOnCore c').entries = Ae ++ Be := by
      rw [hSch, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_self]
      show List.filter _ _ = _
      rw [hes]; exact filter_ne_of_split hndE
    have hIds' : (st.releaseRemoveQueued c' s).releaseIds c' = A ++ B := by
      unfold releaseIds; rw [hQ', List.map_append, hA, hB]
    have hne_s : ∀ z ∈ A ++ B, z ≠ s := fun z hz e => by
      subst e; simp only [List.mem_append] at hz
      exact hz.elim hsA hsB
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hIds']
      have hU := chain_unlink (nx' := (st.releaseRemoveQueued c' s).releaseNextOn c') hchain hnd
        (fun z hz hzl => by
          rw [← hN0 z, releaseNextOn_eq, releaseNextOn_eq, hLk, ite_eq_right (hne_s z hz), ite_eq_right hzl])
        (fun z hz => by
          have hzs : z ≠ s := fun e => hsA (e ▸ hLastMem z hz)
          rw [releaseNextOn_eq, hLk, ite_eq_right hzs, ite_eq_left hz,
            nextOfLinks_map_some (by
              rw [hI0]; exact hMemQ z (List.mem_append_left _ (hLastMem z hz)))]
          exact hchain.next_eq)
      have hH : (st.releaseRemoveQueued c' s).scheduler.releaseHeadOnCore c' =
          firstCode (firstCode 0 B) A := by
        rw [hHd]
        by_cases h0 : lastCode 0 A = 0
        · rw [ite_eq_left ⟨rfl, h0⟩]
          obtain rfl := (lastCode_zero_eq_zero_iff hZA).mp h0
          exact hchain.next_eq
        · rw [ite_eq_right (fun e => h0 e.2), hchain.head_eq]
          have hAne : A ≠ [] := fun e => h0 ((lastCode_zero_eq_zero_iff hZA).mpr e)
          cases A with
          | nil => exact absurd rfl hAne
          | cons x r => rfl
      rw [hH]; exact hU
    · rw [hIds']
      exact hnd.sublist (List.Sublist.append_left (List.sublist_cons_self s B) A)
    · intro y
      rw [releaseQueuedOn_eq, hLk, hIds']
      by_cases hy : y = s
      · subst hy; simp only [ite_true, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro m; exact hne_s _ m rfl
      · rw [ite_eq_right hy]
        have hiff : (st0.releaseLinkOn c' y).isSome = true ↔ y ∈ A ++ B := by
          rw [hI0, releaseLinkOn_isSome_iff_queued, hc.queued, hIds]; simp [hy]
        split
        · rw [Option.isSome_map]; exact hiff
        · exact hiff
    · intro e he
      rw [hQ'] at he
      have he1 : e.1 ∈ A ++ B := by
        rw [← hA, ← hB, ← List.map_append]; exact List.mem_map_of_mem he
      have heo : e ∈ (st.scheduler.replenishQueueOnCore c').entries := by
        rw [hes]; simp only [List.mem_append, List.mem_cons] at he ⊢
        exact he.elim Or.inl (fun h => Or.inr (Or.inr h))
      have hold := hc.at_eq e heo
      rw [← hA0] at hold
      rw [releaseAtOn_eq] at hold ⊢
      rw [hLk, ite_eq_right (hne_s _ he1)]
      by_cases hl : A.getLast? = some e.1
      · rw [ite_eq_left hl]
        rcases hL : st0.releaseLinkOn c' e.1 with _ | ⟨n, a, b⟩ <;> rw [hL] at hold <;> simpa using hold
      · rw [ite_eq_right hl]; exact hold
    · rw [hCt, ite_eq_left rfl, hQ', hc.count, hes]; simp
    · rw [hIds']; intro z hz
      simp only [List.mem_append] at hz
      rcases hz with hz | hz
      · exact hZ z (List.mem_append_left _ hz)
      · exact hZ z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    · rw [hIds']
      have hP : ∀ z ∈ A ++ B, (st.releaseRemoveQueued c' s).releasePrevOn c' z = st0.releasePrevOn c' z :=
        fun z hz => by
          rw [releasePrevOn_eq, releasePrevOn_eq, hLk, ite_eq_right (hne_s z hz)]
          by_cases e : A.getLast? = some z
          · rw [ite_eq_left e]; rcases st0.releaseLinkOn c' z with _ | ⟨a, b, d⟩ <;> rfl
          · rw [ite_eq_right e]
      refine hback.unlink (hnd.sublist (List.Sublist.append_left (List.sublist_cons_self s B) A))
        (fun z hz hzh => ?_) (fun z hz => ?_)
      · rw [hP z hz, ← hst0]
        exact releasePrevOn_releaseSetPrev_ne _ _ _ _
          (fun e => hzh ((firstCode_ne_zero_and_iff hZB z).mp e))
      · have hzB := List.mem_append_right A (List.mem_of_head? hz)
        rw [hP z hzB, ← hst0]
        exact releasePrevOn_releaseSetPrev_self _ _ _ _ ((firstCode_ne_zero_and_iff hZB z).mpr hz)
          (hMemQ z (by simp only [List.mem_append, List.mem_cons] at hzB ⊢
                       exact hzB.elim Or.inl (fun h => Or.inr (Or.inr h))))
  · have hX : ∀ y, st0.releaseLinkOn c' y = st.releaseLinkOn c' y := fun y => by
      rw [← hst0, releaseLinkOn_releaseSetPrev]
      split
      · rename_i h0
        have hyB := List.mem_of_head? ((firstCode_ne_zero_and_iff hZB y).mp h0)
        rw [releaseLinkOn_ne_core hne
          (hMemQ y (List.mem_append_right _ (List.mem_cons_of_mem _ hyB)))]; rfl
      · rfl
    have hLc : ∀ y, (st.releaseRemoveQueued c s).releaseLinkOn c' y = st.releaseLinkOn c' y := by
      intro y
      rw [hLk, hX]
      by_cases hy : y = s
      · subst hy; rw [ite_eq_left rfl]
        exact (releaseLinkOn_ne_core hne (hMemQ y (by simp))).symm
      · rw [ite_eq_right hy]
        split
        · rename_i hl
          rw [releaseLinkOn_ne_core hne (hMemQ y (List.mem_append_left _ (hLastMem y hl)))]; rfl
        · rfl
    refine releaseQueueRefinedOnCore_of_frame hLc ?_ ?_ ?_ (h c')
    · rw [hSch, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_ne _ _ _ _ (Ne.symm hne)]
      unfold SchedulerState.replenishQueueOnCore; rw [releaseUnlinkOn_replenishQueue]
    · rw [hHd]; simp [hne]
    · rw [hCt]; simp [hne]

/-- **Removing a context keeps every core's agreement.** -/
theorem releaseRemoveOn_refined {st : SystemState} (h : st.releaseQueueRefined) (c : CoreId)
    (s : SeLe4n.SchedContextId) : (st.releaseRemoveOn c s).releaseQueueRefined := by
  intro c'
  cases hq : st.releaseQueuedOn c s with
  | true => exact releaseRemoveOn_refined_of_queued h c s hq c'
  | false => rw [releaseRemoveOn_of_not_queued hq]; exact h c'

/-! ### Insertion keeps the agreement -/

/-- An entry list whose members' release times the links hold reads the same
prefix through the links as through the entries. -/
theorem map_fst_takeWhile {es : List (SeLe4n.SchedContextId × UInt64)} {tm : SeLe4n.SchedContextId → UInt64}
    (h : ∀ e ∈ es, tm e.1 = e.2) (q : UInt64 → Bool) :
    (es.map Prod.fst).takeWhile (fun x => q (tm x)) = (es.takeWhile fun e => q e.2).map Prod.fst := by
  induction es with
  | nil => rfl
  | cons e r ih =>
    have he := h e (List.mem_cons_self ..)
    simp only [List.map_cons, List.takeWhile_cons, he]
    split
    · rw [List.map_cons, ih fun e' m => h e' (List.mem_cons_of_mem _ m)]
    · rfl

/-- `insertSorted` places the entry after the prefix released no later than it. -/
theorem insertSorted_eq_split (es : List (SeLe4n.SchedContextId × UInt64)) (s : SeLe4n.SchedContextId)
    (t : UInt64) : ReplenishQueue.insertSorted es s t =
      es.takeWhile (fun e => !decide (t < e.2)) ++ (s, t) :: es.dropWhile (fun e => !decide (t < e.2)) := by
  induction es with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨id, tm⟩ := e
    unfold ReplenishQueue.insertSorted
    by_cases ht : t < tm
    · simp [ht]
    · simp [ht, ih]

/-- Linking in writes `s`'s link and its predecessor's successor over the links
the previous-link write left. -/
theorem releaseLinkOn_releaseLinkIn (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) {sc : SchedContext} (hsc : st.getSchedContext? s = some sc)
    (hps : st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) 0
        (st.scheduler.releaseHeadOnCore c) ≠ 0 →
      decode (st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) 0
        (st.scheduler.releaseHeadOnCore c)) ≠ s)
    (c'' : CoreId) (y : SeLe4n.SchedContextId) :
    (st.releaseLinkIn c s t).releaseLinkOn c'' y =
      let p := st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) 0
        (st.scheduler.releaseHeadOnCore c)
      let n := if p = 0 then st.scheduler.releaseHeadOnCore c else st.releaseNextOn c (decode p)
      let st0 := st.releaseSetPrev n (code s)
      if y = s then (if c'' = c then some (n, t, p) else none)
      else if p ≠ 0 ∧ y = decode p then
        (st0.releaseLinkOn c'' y).map fun l => (code s, l.2)
      else st0.releaseLinkOn c'' y := by
  unfold releaseLinkIn
  dsimp only
  rw [releaseLinkOn_withScheduler]
  generalize st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) 0
    (st.scheduler.releaseHeadOnCore c) = p at hps ⊢
  generalize (if p = 0 then st.scheduler.releaseHeadOnCore c else st.releaseNextOn c (decode p)) = n
  obtain ⟨sc0, hsc0⟩ := Option.isSome_iff_exists.mp
    ((releaseSetPrev_getSchedContext?_isSome st n (code s) s).trans (by rw [hsc]; rfl))
  generalize st.releaseSetPrev n (code s) = st0 at hsc0 ⊢
  have hS : (st0.mapSchedContextInPlace s (SchedContext.joinRelease c n p t)).releaseLinkOn c'' s =
      if c'' = c then some (n, t, p) else none := by
    rw [releaseLinkOn_mapSchedContextInPlace_self, hsc0]
    simp [SchedContext.releaseLinkOn_joinRelease]
  by_cases hp : p = 0
  · subst hp
    simp only [ite_true, releaseLinkOn_withScheduler, ne_eq, not_true_eq_false, false_and,
      ite_false]
    by_cases hy : y = s
    · subst hy; rw [hS, ite_eq_left rfl]
    · rw [ite_eq_right hy, releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hy]
  · have hds := hps hp
    simp only [hp, ite_false, ne_eq, not_false_eq_true, true_and]
    by_cases hy : y = s
    · subst hy
      rw [releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ (Ne.symm hds), hS, ite_eq_left rfl]
    · rw [ite_eq_right hy]
      by_cases hd : y = decode p
      · subst hd
        rw [ite_eq_left rfl, releaseLinkOn_mapSchedContextInPlace_self,
          mapSchedContextInPlace_getSchedContext?_ne _ _ _ hy]
        unfold releaseLinkOn
        cases st0.getSchedContext? (decode p) with
        | none => rfl
        | some sc => simp [SchedContext.releaseLinkOn_withReleaseNext]
      · rw [ite_eq_right hd, releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hd,
          releaseLinkOn_mapSchedContextInPlace_ne _ _ _ _ hy]

theorem releaseLinkIn_scheduler (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    (st.releaseLinkIn c s t).scheduler =
      (if st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) 0
          (st.scheduler.releaseHeadOnCore c) = 0 then
        st.scheduler.setReleaseHeadOnCore c (code s)
      else st.scheduler).setReleaseCountOnCore c (st.scheduler.releaseCountOnCore c + 1) := by
  unfold releaseLinkIn releaseSetPrev
  dsimp only; split <;> split <;> rfl

theorem releaseLinkIn_replenishQueue (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    (st.releaseLinkIn c s t).scheduler.replenishQueue = st.scheduler.replenishQueue := by
  rw [releaseLinkIn_scheduler]; split <;> rfl

/-- A context its own fields place on no core is on no core's queue. -/
theorem releaseLinkOn_of_not_queuedAnywhere {st : SystemState} {s : SeLe4n.SchedContextId}
    (h : st.releaseQueuedAnywhere s = false) (c : CoreId) : st.releaseLinkOn c s = none := by
  unfold releaseQueuedAnywhere at h
  unfold releaseLinkOn
  cases e : st.getSchedContext? s with
  | none => rfl
  | some sc =>
    rw [e] at h
    unfold SchedContext.releaseLinkOn
    have hc := c.isLt
    have : ¬ sc.releaseCoreCode = coreWord c := by
      intro hcc; simp only [hcc] at h; simp at h
    simp [this]

/-- The queued insert: `chain_insert` at the sorted place. -/
theorem releaseInsertOn_refined_of_fresh {st : SystemState} (h : st.releaseQueueRefined)
    (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) {sc : SchedContext}
    (hsc : st.getSchedContext? s = some sc) (hfree : st.releaseQueuedAnywhere s = false)
    (hs0 : s.val ≠ 0) (c' : CoreId) : (st.releaseInsertFresh c s t).releaseQueueRefinedOnCore c' := by
  have hc := h c
  have hNone := releaseLinkOn_of_not_queuedAnywhere hfree
  generalize hes : (st.scheduler.replenishQueueOnCore c).entries = es at hc
  have hIds0 : st.releaseIds c = es.map Prod.fst := by simp only [releaseIds, hes]
  have hsI : s ∉ st.releaseIds c := fun m => by
    have := (hc.queued s).mpr m
    rw [releaseQueuedOn_eq, hNone c] at this; cases this
  have hTD := List.takeWhile_append_dropWhile (p := fun e : SeLe4n.SchedContextId × UInt64 =>
    !decide (t < e.2)) (l := es)
  generalize hA : (es.takeWhile fun e => !decide (t < e.2)).map Prod.fst = A
  generalize hB : (es.dropWhile fun e => !decide (t < e.2)).map Prod.fst = B
  have hIds : st.releaseIds c = A ++ B := by
    rw [hIds0, ← hA, ← hB, ← List.map_append, hTD]
  have hnd : (A ++ B).Nodup := hIds ▸ hc.nodup
  have hsAB : s ∉ A ++ B := hIds ▸ hsI
  have hchain : Chain (st.releaseNextOn c) (st.scheduler.releaseHeadOnCore c) (A ++ B) :=
    hIds ▸ hc.chain
  have hZ : ∀ x ∈ A ++ B, x.val ≠ 0 := hIds ▸ hc.ne_zero
  have hZA : ∀ x ∈ A, x.val ≠ 0 := fun x hx => hZ x (List.mem_append_left _ hx)
  have hlen : (st.releaseIds c).length ≤ st.scheduler.releaseCountOnCore c := by
    rw [hc.count, hIds0, List.length_map, hes]; exact Nat.le_refl _
  have hAt : ∀ e ∈ es, st.releaseAtOn c e.1 = e.2 := fun e he => hc.at_eq e (hes ▸ he)
  have hp : st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) 0
      (st.scheduler.releaseHeadOnCore c) = lastCode 0 A := by
    rw [releasePredBefore_eq, hc.chain.predBefore_eq hc.ne_zero _ t hlen 0, hIds0, ← hA]
    exact congrArg (lastCode 0) (map_fst_takeWhile hAt fun v => !decide (t < v))
  have hMemQ : ∀ y ∈ A ++ B, (st.releaseLinkOn c y).isSome = true := fun y hy => by
    rw [releaseLinkOn_isSome_iff_queued, hc.queued, hIds]; exact hy
  have hps : lastCode 0 A ≠ 0 → decode (lastCode 0 A) ≠ s := fun h0 e => by
    have hy := (lastCode_ne_zero_and_iff hZA s).mp ⟨h0, e.symm⟩
    exact hsAB (List.mem_append_left _ (List.mem_of_getLast? hy))
  have hn : (if lastCode 0 A = 0 then st.scheduler.releaseHeadOnCore c
      else st.releaseNextOn c (decode (lastCode 0 A))) = firstCode 0 B := by
    by_cases h0 : lastCode 0 A = 0
    · rw [ite_eq_left h0, hchain.head_eq, (lastCode_zero_eq_zero_iff hZA).mp h0]; rfl
    · rw [ite_eq_right h0]
      have hz := (lastCode_ne_zero_and_iff hZA _).mp ⟨h0, rfl⟩
      generalize decode (lastCode 0 A) = z at hz ⊢
      obtain ⟨A', rfl⟩ := List.getLast?_eq_some_iff.mp hz
      rw [List.append_assoc, List.singleton_append] at hchain
      exact hchain.next_eq
  have hZB : ∀ x ∈ B, x.val ≠ 0 := fun x hx => hZ x (List.mem_append_right _ hx)
  generalize hst0 : st.releaseSetPrev (firstCode 0 B) (code s) = st0
  have hN0 : ∀ y, st0.releaseNextOn c y = st.releaseNextOn c y := fun y => by
    rw [← hst0]; exact releaseNextOn_releaseSetPrev ..
  have hA0 : ∀ y, st0.releaseAtOn c y = st.releaseAtOn c y := fun y => by
    rw [← hst0]; exact releaseAtOn_releaseSetPrev ..
  have hI0 : ∀ c'' y, (st0.releaseLinkOn c'' y).isSome = (st.releaseLinkOn c'' y).isSome :=
    fun c'' y => by rw [← hst0]; exact releaseLinkOn_isSome_releaseSetPrev ..
  have hLk : ∀ c'' y, (st.releaseLinkIn c s t).releaseLinkOn c'' y =
      if y = s then (if c'' = c then some (firstCode 0 B, t, lastCode 0 A) else none)
      else if A.getLast? = some y then
        (st0.releaseLinkOn c'' y).map fun l => (code s, l.2)
      else st0.releaseLinkOn c'' y := fun c'' y => by
    have e := releaseLinkOn_releaseLinkIn st c s t hsc (by rw [hp]; exact hps) c'' y
    rw [hp] at e
    rw [e]; dsimp only
    rw [hn, hst0]
    by_cases hy : y = s
    · simp [hy]
    · rw [ite_eq_right hy, ite_eq_right hy]
      by_cases hl : A.getLast? = some y
      · rw [ite_eq_left ((lastCode_ne_zero_and_iff hZA y).mpr hl), ite_eq_left hl]
      · rw [ite_eq_right (fun e => hl ((lastCode_ne_zero_and_iff hZA y).mp e)), ite_eq_right hl]
  have hLk' : ∀ c'' y, (st.releaseInsertFresh c s t).releaseLinkOn c'' y =
      (st.releaseLinkIn c s t).releaseLinkOn c'' y := fun _ _ => rfl
  have hSch : (st.releaseInsertFresh c s t).scheduler = (st.releaseLinkIn c s t).scheduler.setReplenishQueueOnCore c
      ((st.scheduler.replenishQueueOnCore c).insert s t) := rfl
  have hLs := releaseLinkIn_scheduler st c s t
  rw [hp] at hLs
  have hHd : ∀ d, (st.releaseInsertFresh c s t).scheduler.releaseHeadOnCore d =
      if d = c ∧ lastCode 0 A = 0 then code s else st.scheduler.releaseHeadOnCore d := by
    intro d
    rw [hSch, SchedulerState.setReplenishQueueOnCore_releaseHeadOnCore, hLs,
      SchedulerState.setReleaseCountOnCore_releaseHeadOnCore']
    by_cases h0 : lastCode 0 A = 0
    · rw [ite_eq_left h0]
      by_cases hd : d = c
      · subst hd; simp [h0]
      · rw [SchedulerState.setReleaseHeadOnCore_releaseHeadOnCore_ne _ _ _ _ (Ne.symm hd)]; simp [hd]
    · rw [ite_eq_right h0]; simp [h0]
  have hCt : ∀ d, (st.releaseInsertFresh c s t).scheduler.releaseCountOnCore d =
      if d = c then st.scheduler.releaseCountOnCore c + 1 else st.scheduler.releaseCountOnCore d := by
    intro d
    rw [hSch, SchedulerState.setReplenishQueueOnCore_releaseCountOnCore, hLs]
    by_cases hd : d = c
    · subst hd
      have hlenE : es.length = (A ++ B).length := by
        rw [← hIds, hIds0, List.length_map]
      have hb := nodup_nonzero_length_le (s :: (A ++ B)) (List.nodup_cons.mpr ⟨hsAB, hnd⟩)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hs0
          · exact hZ x hx)
      simp only [List.length_cons] at hb
      have hct : st.scheduler.releaseCountOnCore d = (A ++ B).length := by
        rw [hc.count, hes, hlenE]
      simp only [ite_true, SchedulerState.setReleaseCountOnCore_releaseCountOnCore_self, hct]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right hd, SchedulerState.setReleaseCountOnCore_releaseCountOnCore_ne _ _ _ _ (Ne.symm hd)]
      split <;> simp
  rcases Decidable.em (c' = c) with rfl | hne
  · have hQ' : ((st.releaseInsertFresh c' s t).scheduler.replenishQueueOnCore c').entries =
        es.takeWhile (fun e => !decide (t < e.2)) ++ (s, t) :: es.dropWhile (fun e => !decide (t < e.2)) := by
      rw [hSch, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_self]
      show ReplenishQueue.insertSorted _ _ _ = _
      rw [hes]; exact insertSorted_eq_split es s t
    have hIds' : (st.releaseInsertFresh c' s t).releaseIds c' = A ++ s :: B := by
      unfold releaseIds; rw [hQ', List.map_append, List.map_cons, hA, hB]
    have hne_s : ∀ z ∈ A ++ B, z ≠ s := fun z hz e => hsAB (e ▸ hz)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hIds']
      have hI := chain_insert (nx' := (st.releaseInsertFresh c' s t).releaseNextOn c') (y := s)
        hchain hnd
        (fun z hz hzl => by
          rw [← hN0 z, releaseNextOn_eq, releaseNextOn_eq, hLk', hLk, ite_eq_right (hne_s z hz), ite_eq_right hzl])
        (fun z hz => by
          have hzA := List.mem_of_getLast? hz
          rw [releaseNextOn_eq, hLk', hLk, ite_eq_right (hne_s z (List.mem_append_left _ hzA)), ite_eq_left hz,
            nextOfLinks_map_some (by rw [hI0]; exact hMemQ z (List.mem_append_left _ hzA))])
        (by rw [releaseNextOn_eq, hLk', hLk, ite_eq_left rfl, ite_eq_left rfl])
      have hH : (st.releaseInsertFresh c' s t).scheduler.releaseHeadOnCore c' =
          firstCode (code s) A := by
        rw [hHd]
        by_cases h0 : lastCode 0 A = 0
        · rw [ite_eq_left ⟨rfl, h0⟩, (lastCode_zero_eq_zero_iff hZA).mp h0]; rfl
        · rw [ite_eq_right (fun e => h0 e.2), hchain.head_eq]
          have hAne : A ≠ [] := fun e => h0 ((lastCode_zero_eq_zero_iff hZA).mpr e)
          cases A with
          | nil => exact absurd rfl hAne
          | cons x r => rfl
      rw [hH]; exact hI
    · rw [hIds']
      exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hsAB, hnd⟩)
    · intro y
      rw [releaseQueuedOn_eq, hLk', hLk, hIds']
      by_cases hy : y = s
      · subst hy; simp
      · rw [ite_eq_right hy]
        have hiff : (st0.releaseLinkOn c' y).isSome = true ↔ y ∈ A ++ s :: B := by
          rw [hI0, releaseLinkOn_isSome_iff_queued, hc.queued, hIds]; simp [hy]
        split
        · rw [Option.isSome_map]; exact hiff
        · exact hiff
    · intro e he
      rw [hQ'] at he
      rw [releaseAtOn_eq, hLk', hLk]
      by_cases hmem : e ∈ es
      · have he1 : e.1 ∈ A ++ B := by
          rw [← hIds, hIds0]; exact List.mem_map_of_mem hmem
        have hold := hAt e hmem
        rw [← hA0, releaseAtOn_eq] at hold
        rw [ite_eq_right (hne_s _ he1)]
        by_cases hl : A.getLast? = some e.1
        · rw [ite_eq_left hl]
          rcases hL : st0.releaseLinkOn c' e.1 with _ | ⟨n, a, b⟩ <;> rw [hL] at hold <;> simpa using hold
        · rw [ite_eq_right hl]; exact hold
      · have hst : e = (s, t) := by
          simp only [List.mem_append, List.mem_cons] at he
          rcases he with he | he | he
          · exact absurd ((List.takeWhile_sublist _).subset he) hmem
          · exact he
          · exact absurd ((List.dropWhile_sublist _).subset he) hmem
        subst hst; simp
    · rw [hCt, ite_eq_left rfl, hQ', hc.count, hes]
      have hl := congrArg List.length hTD
      simp only [List.length_append] at hl
      simp only [List.length_append, List.length_cons]; omega
    · rw [hIds']; intro z hz
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact hZ z (List.mem_append_left _ hz)
      · exact hs0
      · exact hZ z (List.mem_append_right _ hz)
    · rw [hIds']
      have hP : ∀ z ∈ A ++ B, (st.releaseInsertFresh c' s t).releasePrevOn c' z =
          st0.releasePrevOn c' z := fun z hz => by
        rw [releasePrevOn_eq, releasePrevOn_eq, hLk', hLk, ite_eq_right (hne_s z hz)]
        by_cases e : A.getLast? = some z
        · rw [ite_eq_left e]; rcases st0.releaseLinkOn c' z with _ | ⟨a, b, d⟩ <;> rfl
        · rw [ite_eq_right e]
      have hback : Back (st.releasePrevOn c') (A ++ B) := hIds ▸ hc.back
      refine hback.insert hnd (fun z hz hzh => ?_) (fun z hz => ?_) ?_
      · rw [hP z hz, ← hst0]
        exact releasePrevOn_releaseSetPrev_ne _ _ _ _
          (fun e => hzh ((firstCode_ne_zero_and_iff hZB z).mp e))
      · have hzB := List.mem_append_right A (List.mem_of_head? hz)
        rw [hP z hzB, ← hst0]
        exact releasePrevOn_releaseSetPrev_self _ _ _ _ ((firstCode_ne_zero_and_iff hZB z).mpr hz)
          (hMemQ z hzB)
      · rw [releasePrevOn_eq, hLk', hLk, ite_eq_left rfl, ite_eq_left rfl]
  · have hX : ∀ y, st0.releaseLinkOn c' y = st.releaseLinkOn c' y := fun y => by
      rw [← hst0, releaseLinkOn_releaseSetPrev]
      split
      · rename_i h0
        have hyB := List.mem_of_head? ((firstCode_ne_zero_and_iff hZB y).mp h0)
        rw [releaseLinkOn_ne_core hne (hMemQ y (List.mem_append_right _ hyB))]; rfl
      · rfl
    have hLc : ∀ y, (st.releaseInsertFresh c s t).releaseLinkOn c' y = st.releaseLinkOn c' y := by
      intro y
      rw [hLk', hLk, hX]
      by_cases hy : y = s
      · subst hy; rw [ite_eq_left rfl, ite_eq_right hne, hNone]
      · rw [ite_eq_right hy]
        split
        · rename_i hl
          rw [releaseLinkOn_ne_core hne (hMemQ y (List.mem_append_left _ (List.mem_of_getLast? hl)))]; rfl
        · rfl
    refine releaseQueueRefinedOnCore_of_frame hLc ?_ ?_ ?_ (h c')
    · rw [hSch, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_ne _ _ _ _ (Ne.symm hne)]
      unfold SchedulerState.replenishQueueOnCore; rw [releaseLinkIn_replenishQueue]
    · rw [hHd]; simp [hne]
    · rw [hCt]; simp [hne]

/-- **Queueing a context keeps every core's agreement.** -/
theorem releaseInsertOn_refined {st : SystemState} (h : st.releaseQueueRefined) (c : CoreId)
    (s : SeLe4n.SchedContextId) (t : UInt64) : (st.releaseInsertOn c s t).releaseQueueRefined := by
  unfold releaseInsertOn
  split
  · exact h
  · rename_i hg
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isNone_iff_eq_none,
      beq_iff_eq] at hg
    obtain ⟨⟨hfree, hsc⟩, hs0⟩ := hg
    obtain ⟨sc, hsc⟩ := Option.ne_none_iff_exists'.mp hsc
    exact releaseInsertOn_refined_of_fresh h c s t hsc hfree
      (fun e => hs0 ((SeLe4n.SchedContextId.val_eq_zero_iff s).1 e))

/-! ## The queue's entries read along the links -/

/-- WS-ZA ZA6.3: core `c`'s release queue as entries, read along the links:
each context with the release time its link holds.  Builds a list, so it is
for test readers (the suites), not a kernel entry. -/
noncomputable def releaseEntriesOn (st : SystemState) (c : CoreId) : List (SeLe4n.SchedContextId × UInt64) :=
  (st.releaseWalk c (st.scheduler.releaseCountOnCore c) (st.scheduler.releaseHeadOnCore c)).map
    fun s => (s, st.releaseAtOn c s)

/-! ## The edits write the release fields alone -/

theorem releaseSetPrev_agree (st : SystemState) (n p : UInt32) :
    objectsAgreeOffReleaseLinks (st.releaseSetPrev n p) st := by
  unfold releaseSetPrev
  split
  · exact .refl _
  · exact .mapSchedContextInPlace st _ _ fun _ => rfl

theorem releaseUnlinkOn_agree (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    objectsAgreeOffReleaseLinks (st.releaseUnlinkOn c s) st := by
  have h1 := (objectsAgreeOffReleaseLinks.mapSchedContextInPlace
    (st.releaseSetPrev (st.releaseNextOn c s) (st.releasePredOn c s)) s SchedContext.leaveRelease
    fun _ => rfl).trans (releaseSetPrev_agree st _ _)
  unfold releaseUnlinkOn
  by_cases hq : st.releaseQueuedOn c s = true
  · rw [ite_eq_left hq]
    by_cases hp : st.releasePredOn c s = 0
    · exact objectsAgreeOffReleaseLinks.congr (by simp only [hp, ite_true]) h1
    · exact objectsAgreeOffReleaseLinks.congr (by simp only [hp, ite_false])
        ((objectsAgreeOffReleaseLinks.mapSchedContextInPlace _
          (decode (st.releasePredOn c s))
          (SchedContext.withReleaseNext (st.releaseNextOn c s)) fun _ => rfl).trans h1)
  · rw [ite_eq_right hq]; exact .refl _

theorem releaseRemoveOn_agree (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    objectsAgreeOffReleaseLinks (st.releaseRemoveOn c s) st := by
  unfold releaseRemoveOn
  split
  · exact objectsAgreeOffReleaseLinks.congr rfl (releaseUnlinkOn_agree st c s)
  · exact .refl _

theorem releaseLinkIn_agree (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    objectsAgreeOffReleaseLinks (st.releaseLinkIn c s t) st := by
  unfold releaseLinkIn
  dsimp only
  generalize st.releasePredBefore c t (st.scheduler.releaseCountOnCore c) 0
    (st.scheduler.releaseHeadOnCore c) = p
  generalize (if p = 0 then st.scheduler.releaseHeadOnCore c else st.releaseNextOn c (decode p)) = n
  have h1 := (objectsAgreeOffReleaseLinks.mapSchedContextInPlace (st.releaseSetPrev n (code s)) s
    (SchedContext.joinRelease c n p t) fun _ => rfl).trans (releaseSetPrev_agree st _ _)
  by_cases hp : p = 0
  · exact objectsAgreeOffReleaseLinks.congr (by simp only [hp, ite_true]) h1
  · exact objectsAgreeOffReleaseLinks.congr (by simp only [hp, ite_false])
      ((objectsAgreeOffReleaseLinks.mapSchedContextInPlace _ (decode p)
        (SchedContext.withReleaseNext (code s)) fun _ => rfl).trans h1)

theorem releaseInsertOn_agree (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) (t : UInt64) :
    objectsAgreeOffReleaseLinks (st.releaseInsertOn c s t) st := by
  unfold releaseInsertOn
  split
  · exact .refl _
  · exact objectsAgreeOffReleaseLinks.congr rfl (releaseLinkIn_agree st c s t)

/-! ## Removing a context from whichever queue holds it -/

/-- The core whose release queue a context's link names, read from the
context alone. -/
@[inline] def _root_.SeLe4n.Kernel.SchedContext.releaseCore? (sc : SchedContext) : Option CoreId :=
  if h : sc.releaseCoreCode < noReleaseCoreWord then
    some ⟨sc.releaseCoreCode.toUInt32.toNat, by
      rw [UInt64.lt_iff_toNat_lt, noReleaseCoreWord_toNat] at h
      rw [UInt64.toNat_toUInt32]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h⟩
  else none

theorem _root_.SeLe4n.Kernel.SchedContext.releaseCore?_eq_some_iff (sc : SchedContext) (d : CoreId) :
    sc.releaseCore? = some d ↔ sc.releaseCoreCode = coreWord d := by
  unfold SchedContext.releaseCore?
  have hd : d.val < SeLe4n.Kernel.Concurrency.numCores := d.isLt
  have hWord := SeLe4n.Kernel.Concurrency.numCores_lt_word32
  rw [eq_coreWord_iff]
  constructor
  · intro e
    split at e
    · rename_i h
      rw [UInt64.lt_iff_toNat_lt] at h
      rw [noReleaseCoreWord_toNat] at h
      have := congrArg Fin.val (Option.some.inj e)
      simp only [UInt64.toNat_toUInt32] at this
      omega
    · cases e
  · intro e
    have h : sc.releaseCoreCode < noReleaseCoreWord := by
      rw [UInt64.lt_iff_toNat_lt, noReleaseCoreWord_toNat, e]; exact d.isLt
    rw [dite_eq_left h]
    congr 1; apply Fin.ext
    show sc.releaseCoreCode.toUInt32.toNat = d.val
    rw [UInt64.toNat_toUInt32]; omega

theorem _root_.SeLe4n.Kernel.SchedContext.releaseCore?_eq_none_iff (sc : SchedContext) :
    sc.releaseCore? = none ↔ ∀ d : CoreId, sc.releaseCoreCode ≠ coreWord d := by
  constructor
  · intro e d hd
    rw [(sc.releaseCore?_eq_some_iff d).mpr hd] at e; cases e
  · intro hn
    cases e : sc.releaseCore? with
    | none => rfl
    | some d => exact absurd ((sc.releaseCore?_eq_some_iff d).mp e) (hn d)


/-- A transition that leaves every release link, every head, every count and
every abstract queue's entries as they were keeps the agreement. -/
theorem releaseQueueRefined_of_entries {st st' : SystemState} (hL : ReleaseLinksAgree st' st)
    (hE : ∀ c, (st'.scheduler.replenishQueueOnCore c).entries = (st.scheduler.replenishQueueOnCore c).entries)
    (hH : st'.scheduler.releaseHeadCode = st.scheduler.releaseHeadCode)
    (hC : st'.scheduler.releaseCount = st.scheduler.releaseCount)
    (h : st.releaseQueueRefined) : st'.releaseQueueRefined := by
  intro c
  have hc := h c
  have hHd : st'.scheduler.releaseHeadOnCore c = st.scheduler.releaseHeadOnCore c := by
    unfold SchedulerState.releaseHeadOnCore; rw [hH]
  have hCt : st'.scheduler.releaseCountOnCore c = st.scheduler.releaseCountOnCore c := by
    unfold SchedulerState.releaseCountOnCore; rw [hC]
  have hIds : st'.releaseIds c = st.releaseIds c := by unfold releaseIds; rw [hE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL.nextOn c, hHd, hIds]; exact hc.chain
  · rw [hIds]; exact hc.nodup
  · intro s; rw [hL.queuedOn c, hIds]; exact hc.queued s
  · intro e he; rw [hL.atOn c]; rw [hE] at he; exact hc.at_eq e he
  · rw [hCt, hE]; exact hc.count
  · rw [hIds]; exact hc.ne_zero
  · rw [hL.prevOn c, hIds]; exact hc.back

/-- The core whose release queue context `s`'s own link names, if any.  Inline,
so its `some` meets the caller's match and is never built. -/
@[inline] def releaseCoreOf (st : SystemState) (s : SeLe4n.SchedContextId) : Option CoreId :=
  (st.getSchedContext? s).bind SchedContext.releaseCore?

/-- The core a context's link names is the core whose release link it holds. -/
theorem releaseCoreOf_eq_some_iff (st : SystemState) (s : SeLe4n.SchedContextId) (d : CoreId) :
    st.releaseCoreOf s = some d ↔ (st.releaseLinkOn d s).isSome := by
  unfold releaseCoreOf releaseLinkOn
  cases st.getSchedContext? s with
  | none => simp
  | some sc =>
    simp only [Option.bind_some, SchedContext.releaseLinkOn, sc.releaseCore?_eq_some_iff d]
    split <;> simp_all

/-- WS-ZA ZA6.33: a step that keeps every release link keeps the core each
context's link names — the purge's core is read off the links alone. -/
theorem releaseCoreOf_of_linksAgree {st st' : SystemState} (h : ReleaseLinksAgree st' st)
    (s : SeLe4n.SchedContextId) : st'.releaseCoreOf s = st.releaseCoreOf s := by
  apply Option.ext
  intro d
  rw [releaseCoreOf_eq_some_iff, releaseCoreOf_eq_some_iff, h d s]

/-- WS-ZA ZA6.3: take context `s` off the release queue its own link names —
exact, whichever core that is, with no core computed for it: the links and that
core's abstract queue, nothing on any other core.  A context on no queue, or no
context, is left as it is. -/
def releaseRemoveAnywhere (st : SystemState) (s : SeLe4n.SchedContextId) : SystemState :=
  match st.releaseCoreOf s with
  | some d => st.releaseRemoveOn d s
  | none => st

theorem releaseRemoveAnywhere_agree (st : SystemState) (s : SeLe4n.SchedContextId) :
    objectsAgreeOffReleaseLinks (st.releaseRemoveAnywhere s) st := by
  unfold releaseRemoveAnywhere
  split
  · exact releaseRemoveOn_agree _ _ _
  · exact .refl _

theorem releaseRemoveAnywhere_refined {st : SystemState} (h : st.releaseQueueRefined)
    (s : SeLe4n.SchedContextId) : (st.releaseRemoveAnywhere s).releaseQueueRefined := by
  unfold releaseRemoveAnywhere
  split
  · exact releaseRemoveOn_refined h _ _
  · exact h

/-- A context is on no queue exactly when it holds no link on any core. -/
theorem releaseQueuedAnywhere_eq_false_iff (st : SystemState) (s : SeLe4n.SchedContextId) :
    st.releaseQueuedAnywhere s = false ↔ ∀ c, st.releaseLinkOn c s = none := by
  unfold releaseQueuedAnywhere releaseLinkOn
  cases e : st.getSchedContext? s with
  | none => simp
  | some sc =>
    simp only
    unfold SchedContext.releaseLinkOn
    constructor
    · intro h c
      have hc := c.isLt
      have : ¬ sc.releaseCoreCode = coreWord c := by
        intro hcc; simp only [hcc] at h; simp at h
      simp [this]
    · intro h
      cases hb : decide (sc.releaseCoreCode < noReleaseCoreWord) with
      | false => rfl
      | true =>
        have hlt := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hb)
        rw [noReleaseCoreWord_toNat] at hlt
        have := h ⟨sc.releaseCoreCode.toNat, hlt⟩
        rw [ite_eq_left (eq_coreWord_iff.mpr rfl)] at this
        cases this

/-- The link a context's core code names is the one it is queued on. -/
theorem releaseQueuedOn_of_releaseCoreOf {st : SystemState} {s : SeLe4n.SchedContextId}
    {d : CoreId} (e : st.releaseCoreOf s = some d) : st.releaseQueuedOn d s = true := by
  rw [releaseQueuedOn_eq]
  unfold releaseLinkOn
  unfold releaseCoreOf at e
  cases e' : st.getSchedContext? s with
  | none => rw [e'] at e; cases e
  | some sc =>
    rw [e'] at e
    simp only [Option.bind_some] at e
    simp [SchedContext.releaseLinkOn, (sc.releaseCore?_eq_some_iff d).mp e]

/-- A context whose core code names no core holds no link. -/
theorem releaseLinkOn_of_releaseCoreOf_none {st : SystemState} {s : SeLe4n.SchedContextId}
    (e : st.releaseCoreOf s = none) (c : CoreId) : st.releaseLinkOn c s = none := by
  unfold releaseLinkOn
  unfold releaseCoreOf at e
  cases e' : st.getSchedContext? s with
  | none => rfl
  | some sc =>
    rw [e'] at e
    simp only [Option.bind_some] at e
    unfold SchedContext.releaseLinkOn
    simp only [ite_eq_right ((sc.releaseCore?_eq_none_iff).mp e c)]

/-- **After the removal the context is on no queue.** -/
theorem releaseRemoveAnywhere_not_queued (st : SystemState) (s : SeLe4n.SchedContextId) :
    (st.releaseRemoveAnywhere s).releaseQueuedAnywhere s = false := by
  rw [releaseQueuedAnywhere_eq_false_iff]
  intro c
  unfold releaseRemoveAnywhere
  cases e : st.releaseCoreOf s with
  | some d =>
    show (st.releaseRemoveOn d s).releaseLinkOn c s = none
    rw [releaseRemoveOn_of_queued (releaseQueuedOn_of_releaseCoreOf e)]
    show (st.releaseUnlinkOn d s).releaseLinkOn c s = none
    rw [releaseLinkOn_releaseUnlinkOn st d s (releaseQueuedOn_of_releaseCoreOf e)]; simp
  | none => exact releaseLinkOn_of_releaseCoreOf_none e c

/-! ## A context's place: its pending head refill -/

/-- WS-ZA ZA6.4: where a context goes on its release queue: the release time of
its first pending refill while its head is used up, as seL4-MCS keys the release
queue by the head refill's `rTime` of a context whose head is not yet ready
(`refill_ready`); none while its head holds budget or it holds no refill.  The
context's fields are read directly, so no refill list is built. -/
@[inline] def _root_.SeLe4n.Kernel.SchedContext.releaseKey? (sc : SchedContext) : Option UInt64 :=
  if sc.budgetRemaining.word = 0 ∧ sc.refillHeadPresent = true then some sc.refillHeadEligibleAt
  else none

/-- The place read as seL4-MCS states it: the first pending refill's release
time, while the head is used up. -/
theorem _root_.SeLe4n.Kernel.SchedContext.releaseKey?_eq_head (sc : SchedContext) :
    sc.releaseKey? =
      if sc.budgetRemaining.val = 0 then sc.replenishments.head?.map (·.eligibleAt) else none := by
  unfold SchedContext.releaseKey? SchedContext.replenishments
  by_cases hB : sc.budgetRemaining.val = 0 <;> cases hP : sc.refillHeadPresent <;>
    simp [Budget.word_eq_zero_iff, hB]

theorem _root_.SeLe4n.Kernel.SchedContext.releaseKey?_eq_some {sc : SchedContext} {t : UInt64} :
    sc.releaseKey? = some t ↔
      sc.budgetRemaining.val = 0 ∧ sc.refillHeadPresent = true ∧ sc.refillHeadEligibleAt = t := by
  unfold SchedContext.releaseKey?
  simp only [Budget.word_eq_zero_iff]
  split <;> simp_all

/-- **A released context's place is in the future**: after the release at `now`,
a used-up head's first pending refill is released after `now`
(`releaseReadyHead_pending_after`). -/
theorem _root_.SeLe4n.Kernel.SchedContext.releaseReadyHead_releaseKey_gt (sc : SchedContext)
    (now : UInt64) : ∀ t, (sc.releaseReadyHead now).releaseKey? = some t → t > now := by
  intro t ht
  obtain ⟨hB, hP, rfl⟩ := SchedContext.releaseKey?_eq_some.mp ht
  exact sc.releaseReadyHead_pending_after now hB hP

/-- **A charged context's place is in the future**: the charge ends in the
release at `now`. -/
theorem _root_.SeLe4n.Kernel.SchedContext.chargeBudget_releaseKey_gt (sc : SchedContext)
    (start usage now : UInt64) :
    ∀ t, (sc.chargeBudget start usage now).releaseKey? = some t → t > now :=
  SchedContext.releaseReadyHead_releaseKey_gt _ now


/-- WS-ZA ZA6.3: core `c`'s release queue as the abstract queue reads it holds
each context at its place: a queued context is held by the store and its
entry's time is its place (`releaseKey?`). -/
def releaseQueueKeyed (st : SystemState) : Prop :=
  ∀ c e, e ∈ (st.scheduler.replenishQueueOnCore c).entries →
    ∃ sc, st.getSchedContext? e.1 = some sc ∧ sc.releaseKey? = some e.2

/-- A context's place, read from the store. -/
noncomputable def releaseKeyOf (st : SystemState) (s : SeLe4n.SchedContextId) : Option UInt64 :=
  (st.getSchedContext? s).bind SchedContext.releaseKey?

theorem releaseKeyOf_eq_some {st : SystemState} {s : SeLe4n.SchedContextId} {t : UInt64} :
    st.releaseKeyOf s = some t ↔ ∃ sc, st.getSchedContext? s = some sc ∧ sc.releaseKey? = some t := by
  unfold releaseKeyOf
  cases st.getSchedContext? s <;> simp

/-- A write to the release fields alone keeps every context's place. -/
theorem objectsAgreeOffReleaseLinks.releaseKeyOf {st st' : SystemState}
    (h : objectsAgreeOffReleaseLinks st' st) (s : SeLe4n.SchedContextId) :
    st'.releaseKeyOf s = st.releaseKeyOf s := by
  have hr := h.getSchedContext?_map SchedContext.releaseKey? (fun _ => rfl) s
  unfold SystemState.releaseKeyOf
  cases e : st.getSchedContext? s <;> cases e' : st'.getSchedContext? s <;> rw [e, e'] at hr <;>
    simp_all

/-- **The keying survives any step whose entries are old entries or the one
new entry at its context's place**, and whose context writes are to the
release fields alone. -/
theorem releaseQueueKeyed_of {st st' : SystemState} (h : st.releaseQueueKeyed)
    (hA : objectsAgreeOffReleaseLinks st' st)
    (hE : ∀ c e, e ∈ (st'.scheduler.replenishQueueOnCore c).entries →
      e ∈ (st.scheduler.replenishQueueOnCore c).entries ∨ st'.releaseKeyOf e.1 = some e.2) :
    st'.releaseQueueKeyed := by
  intro c e he
  rw [← releaseKeyOf_eq_some]
  rcases hE c e he with hm | hk
  · rw [hA.releaseKeyOf]; exact releaseKeyOf_eq_some.mpr (h c e hm)
  · exact hk

/-! ## What the edits write to the abstract queue -/

/-- Core `c`'s abstract queue with `s`'s entry dropped when `s`'s link names
`c`: what the removal writes there. -/
noncomputable def releaseDropped (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    SeLe4n.Kernel.ReplenishQueue :=
  if st.releaseQueuedOn c s then (st.scheduler.replenishQueueOnCore c).remove s
  else st.scheduler.replenishQueueOnCore c

theorem releaseRemoveQueued_replenishQueueOnCore (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (c' : CoreId) :
    (st.releaseRemoveQueued c s).scheduler.replenishQueueOnCore c' =
      if c' = c then (st.scheduler.replenishQueueOnCore c).remove s
      else st.scheduler.replenishQueueOnCore c' := by
  show ((st.releaseUnlinkOn c s).scheduler.setReplenishQueueOnCore c _).replenishQueueOnCore c' = _
  by_cases h : c' = c
  · subst h; rw [ite_eq_left rfl, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_self]
  · rw [ite_eq_right h, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_ne _ _ _ _ (Ne.symm h)]
    unfold SchedulerState.replenishQueueOnCore; rw [releaseUnlinkOn_replenishQueue]

theorem releaseRemoveOn_replenishQueueOnCore (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (c' : CoreId) :
    (st.releaseRemoveOn c s).scheduler.replenishQueueOnCore c' =
      if c' = c then st.releaseDropped c s
      else st.scheduler.replenishQueueOnCore c' := by
  unfold releaseDropped
  cases hq : st.releaseQueuedOn c s with
  | true => rw [releaseRemoveOn_of_queued hq, releaseRemoveQueued_replenishQueueOnCore]; simp
  | false =>
    rw [releaseRemoveOn_of_not_queued hq]
    by_cases h : c' = c
    · subst h; simp
    · rw [ite_eq_right h]

/-- The dropped queue's entries are the old queue's, less `s`'s. -/
theorem releaseDropped_entries_subset (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    {e : SeLe4n.SchedContextId × UInt64} (he : e ∈ (st.releaseDropped c s).entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c).entries := by
  unfold releaseDropped at he
  split at he
  · exact (List.mem_filter.mp he).1
  · exact he

/-- Every other context's entry stays on the dropped queue. -/
theorem releaseDropped_mem_of_ne (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    {e : SeLe4n.SchedContextId × UInt64} (he : e ∈ (st.scheduler.replenishQueueOnCore c).entries)
    (hne : e.1 ≠ s) : e ∈ (st.releaseDropped c s).entries := by
  unfold releaseDropped
  split
  · simp only [ReplenishQueue.remove]
    exact List.mem_filter.mpr ⟨he, by simp [hne]⟩
  · exact he

/-- The dropped queue of a queued context is the queue with its entries removed. -/
theorem releaseDropped_of_queued {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    (hq : st.releaseQueuedOn c s = true) :
    st.releaseDropped c s = (st.scheduler.replenishQueueOnCore c).remove s := by
  unfold releaseDropped; rw [ite_eq_left hq]

/-- Dropping keeps a queue sorted. -/
theorem releaseDropped_sorted (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (h : SeLe4n.Kernel.replenishQueueSorted (st.scheduler.replenishQueueOnCore c)) :
    SeLe4n.Kernel.replenishQueueSorted (st.releaseDropped c s) := by
  unfold releaseDropped
  split
  · exact SeLe4n.Kernel.remove_preserves_sorted h
  · exact h

/-- Dropping keeps a queue's count equal to its length. -/
theorem releaseDropped_sizeConsistent (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (h : SeLe4n.Kernel.replenishQueueSizeConsistent (st.scheduler.replenishQueueOnCore c)) :
    SeLe4n.Kernel.replenishQueueSizeConsistent (st.releaseDropped c s) := by
  unfold releaseDropped
  split
  · exact SeLe4n.Kernel.remove_sizeConsistent
  · exact h

/-- On an agreeing core the dropped queue is the queue with `s`'s entries
filtered out, whether `s` was on it or not. -/
theorem releaseDropped_entries_of_refined {st : SystemState} {c : CoreId}
    (h : st.releaseQueueRefinedOnCore c) (s : SeLe4n.SchedContextId) :
    (st.releaseDropped c s).entries = ((st.scheduler.replenishQueueOnCore c).remove s).entries := by
  unfold releaseDropped
  split
  · rfl
  · rename_i hq
    exact (filter_ne_of_not_mem fun hm => hq ((h.queued s).mpr hm)).symm

theorem releaseInsertFresh_replenishQueueOnCore (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (t : UInt64) (c' : CoreId) :
    (st.releaseInsertFresh c s t).scheduler.replenishQueueOnCore c' =
      if c' = c then (st.scheduler.replenishQueueOnCore c).insert s t
      else st.scheduler.replenishQueueOnCore c' := by
  show ((st.releaseLinkIn c s t).scheduler.setReplenishQueueOnCore c _).replenishQueueOnCore c' = _
  by_cases h : c' = c
  · subst h; rw [ite_eq_left rfl, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_self]
  · rw [ite_eq_right h, SchedulerState.setReplenishQueueOnCore_replenishQueueOnCore_ne _ _ _ _ (Ne.symm h)]
    unfold SchedulerState.replenishQueueOnCore; rw [releaseLinkIn_replenishQueue]

/-- A context queued on core `c` names `c` by its own core code. -/
theorem releaseCoreOf_of_queuedOn {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    (hq : st.releaseQueuedOn c s = true) : st.releaseCoreOf s = some c := by
  unfold releaseQueuedOn at hq
  unfold releaseCoreOf
  cases e : st.getSchedContext? s with
  | none => rw [e] at hq; cases hq
  | some sc =>
    rw [e] at hq
    simp only [Option.bind_some]
    exact (sc.releaseCore?_eq_some_iff c).mpr (by simpa using hq)

/-- A context update that keeps the core code keeps every context's link core. -/
theorem releaseCoreOf_updateSchedContext (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) (hInv : st.objects.invExt)
    (hf : ∀ sc, (f sc).releaseCoreCode = sc.releaseCoreCode) (s : SeLe4n.SchedContextId) :
    (st.updateSchedContext scId f).releaseCoreOf s = st.releaseCoreOf s := by
  unfold releaseCoreOf
  by_cases hs : s = scId
  · subst hs
    rw [updateSchedContext_getSchedContext?_self _ _ _ hInv]
    cases st.getSchedContext? s with
    | none => rfl
    | some sc => simp only [Option.map_some, Option.bind_some, SchedContext.releaseCore?, hf]
  · rw [updateSchedContext_getSchedContext?_ne _ _ _ hInv _
      (fun h => hs (SeLe4n.SchedContextId.toObjId_injective _ _ h).symm)]

/-- A context rewrite that keeps the core code keeps every context's link core. -/
theorem releaseCoreOf_rewriteObject_schedContext (st : SystemState) (scId : SeLe4n.SchedContextId)
    (sc sc' : SchedContext) (hsc : st.getSchedContext? scId = some sc)
    {h : st.rewriteAdmissible scId.toObjId (.schedContext sc')} (hInv : st.objects.invExt)
    (hf : sc'.releaseCoreCode = sc.releaseCoreCode) (s : SeLe4n.SchedContextId) :
    (st.rewriteObject scId.toObjId (.schedContext sc') h).releaseCoreOf s = st.releaseCoreOf s := by
  unfold releaseCoreOf
  by_cases hs : s = scId
  · subst hs
    have e : (st.rewriteObject s.toObjId (.schedContext sc') h).getSchedContext? s = some sc' := by
      unfold getSchedContext?; rw [rewriteObject_objects_self _ _ _ _ hInv]
    rw [e, hsc]
    simp only [Option.bind_some, SchedContext.releaseCore?, hf]
  · rw [rewriteObject_getSchedContext?_ne _ _ _ _ hInv _
      (fun h => hs (SeLe4n.SchedContextId.toObjId_injective _ _ h).symm)]

/-- …and so does the same write spelled as a bare insert. -/
theorem releaseCoreOf_insert_schedContext (st : SystemState) (scId : SeLe4n.SchedContextId)
    (sc sc' : SchedContext) (hsc : st.getSchedContext? scId = some sc) (hInv : st.objects.invExt)
    (hf : sc'.releaseCoreCode = sc.releaseCoreCode) (s : SeLe4n.SchedContextId) :
    ({ st with objects := st.objects.insert scId.toObjId (.schedContext sc') } : SystemState).releaseCoreOf s =
      st.releaseCoreOf s :=
  releaseCoreOf_rewriteObject_schedContext st scId sc sc' hsc
    (h := rewriteAdmissible_schedContext hsc sc') hInv hf s

/-- A thread write moves no context's release link. -/
theorem releaseCoreOf_updateTcb (st : SystemState) (tid : SeLe4n.ThreadId) (f : TCB → TCB)
    (hInv : st.objects.invExt) (s : SeLe4n.SchedContextId) :
    (st.updateTcb tid f).releaseCoreOf s = st.releaseCoreOf s := by
  unfold releaseCoreOf; rw [updateTcb_getSchedContext? _ _ _ hInv]

/-- The release-link-keeping context rewrite, over a stage holding the
pre-state's objects (a scheduler-only update of it). -/
theorem releaseCoreOf_rewrite_of_objects (S0 st : SystemState) (hO : S0.objects = st.objects)
    (x : SeLe4n.ObjId) (k : SeLe4n.SchedContextId) (hk : k.toObjId = x) (sc sc' : SchedContext)
    (hSc : st.getSchedContext? k = some sc) (hInv : st.objects.invExt)
    (hf : sc'.releaseCoreCode = sc.releaseCoreCode) (h : S0.rewriteAdmissible x (.schedContext sc'))
    (s : SeLe4n.SchedContextId) :
    (S0.rewriteObject x (.schedContext sc') h).releaseCoreOf s = st.releaseCoreOf s := by
  subst hk
  have hSc0 : S0.getSchedContext? k = some sc := by
    unfold getSchedContext? at *; rw [hO]; exact hSc
  rw [releaseCoreOf_rewriteObject_schedContext S0 k sc sc' hSc0 (by rw [hO]; exact hInv) hf s]
  unfold releaseCoreOf getSchedContext?; rw [hO]

/-- **The removal writes the abstract queue of the core the context's own link
names, and no other.** -/
theorem releaseRemoveAnywhere_replenishQueueOnCore (st : SystemState) (s : SeLe4n.SchedContextId)
    (c : CoreId) :
    (st.releaseRemoveAnywhere s).scheduler.replenishQueueOnCore c =
      if st.releaseCoreOf s = some c then (st.scheduler.replenishQueueOnCore c).remove s
      else st.scheduler.replenishQueueOnCore c := by
  cases e : st.releaseCoreOf s with
  | none =>
    rw [show st.releaseRemoveAnywhere s = st by unfold releaseRemoveAnywhere; rw [e]]; simp
  | some d =>
    rw [show st.releaseRemoveAnywhere s = st.releaseRemoveOn d s by unfold releaseRemoveAnywhere; rw [e]]
    simp only [Option.some.injEq]
    rw [releaseRemoveOn_of_queued (releaseQueuedOn_of_releaseCoreOf e),
      releaseRemoveQueued_replenishQueueOnCore]
    by_cases h : c = d
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The removal leaves every core its link does not name as it was. -/
theorem releaseRemoveAnywhere_replenishQueueOnCore_ne (st : SystemState)
    (s : SeLe4n.SchedContextId) (c : CoreId) (h : st.releaseCoreOf s ≠ some c) :
    (st.releaseRemoveAnywhere s).scheduler.replenishQueueOnCore c =
      st.scheduler.replenishQueueOnCore c := by
  rw [releaseRemoveAnywhere_replenishQueueOnCore, ite_eq_right h]

/-- The entries a removal keeps. -/
noncomputable abbrev dropEntriesOf (s : SeLe4n.SchedContextId) (es : List (SeLe4n.SchedContextId × UInt64)) :
    List (SeLe4n.SchedContextId × UInt64) :=
  es.filter (fun (id, _) => !(id == s))

/-- **Over agreeing queues the removal drops the context's entry from every
core's abstract queue**: the one its link names is filtered, and no other holds
one. -/
theorem releaseRemoveAnywhere_entries {st : SystemState} (h : st.releaseQueueRefined)
    (s : SeLe4n.SchedContextId) (c : CoreId) :
    ((st.releaseRemoveAnywhere s).scheduler.replenishQueueOnCore c).entries =
      dropEntriesOf s (st.scheduler.replenishQueueOnCore c).entries := by
  rw [releaseRemoveAnywhere_replenishQueueOnCore]
  split
  · rfl
  · rename_i hne
    exact (filter_ne_of_not_mem fun m =>
      hne (releaseCoreOf_of_queuedOn (((h c).queued s).mpr m))).symm

/-- A removal only ever drops entries. -/
theorem releaseRemoveAnywhere_entries_subset (st : SystemState) (s : SeLe4n.SchedContextId)
    (c' : CoreId) (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ ((st.releaseRemoveAnywhere s).scheduler.replenishQueueOnCore c').entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c').entries := by
  rw [releaseRemoveAnywhere_replenishQueueOnCore] at he
  split at he
  · exact (List.mem_filter.mp he).1
  · exact he

/-- An entry naming the removed context survives only on a core its link did
not name. -/
theorem releaseRemoveAnywhere_entries_self (st : SystemState) (s : SeLe4n.SchedContextId)
    (c : CoreId) (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ ((st.releaseRemoveAnywhere s).scheduler.replenishQueueOnCore c).entries)
    (hs : e.1 = s) : st.releaseCoreOf s ≠ some c := by
  intro hc
  rw [releaseRemoveAnywhere_replenishQueueOnCore, ite_eq_left hc] at he
  have := (List.mem_filter.mp he).2
  simp [hs] at this

/-- Removing a context's entries twice is removing them once. -/
theorem _root_.SeLe4n.Kernel.ReplenishQueue.remove_remove (rq : ReplenishQueue)
    (s : SeLe4n.SchedContextId) : (rq.remove s).remove s = rq.remove s := by
  simp only [ReplenishQueue.remove, List.filter_filter, Bool.and_self]

/-! ## Placing a context by its refills -/

/-- Is core `c` free to queue context `s`: its own link names `c`, or no core.
A context linked on another core's queue holds its one set of link fields there,
so it cannot also be linked on `c`'s. -/
@[inline] def releaseFreeFor (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : Bool :=
  match st.releaseCoreOf s with
  | some d => d == c
  | none => true

theorem releaseFreeFor_iff (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    st.releaseFreeFor c s = true ↔ ∀ d, st.releaseCoreOf s = some d → d = c := by
  unfold releaseFreeFor
  cases st.releaseCoreOf s with
  | none => simp
  | some d => simp

/-- WS-ZA ZA6.3: put context `s` where its refills say, on core `c`'s release
queue: off `c`'s queue, then linked in at its place (`releaseKey?`: its first
pending refill's release time while its head is used up) — or left off it when it
has none.  seL4-MCS's `postpone` and the release
queue's re-placement after `awaken` in one write.  It writes core `c`'s queue
alone, the one whose lock the caller holds; a context linked on another core's
queue is left as it is (`releaseFreeFor`), and no caller hands it one. -/
noncomputable def releasePlace (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : SystemState :=
  if st.releaseFreeFor c s then
    match st.releaseKeyOf s with
    | some t => (st.releaseRemoveOn c s).releaseInsertOn c s t
    | none => st.releaseRemoveOn c s
  else st

/-- WS-ZA ZA6.3: `releasePlace`'s writes for a context placed at `t`: a call, so the place is read off the context before the
context's links are written, and the context's cell is not held across them. -/
@[noinline] def releaseReplace (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) : SystemState :=
  (st.releaseRemoveOn c s).releaseInsertOn c s t

/-- WS-ZA ZA6.3: the compiled `releasePlace`.  The context is read once: its
link's core compared as a word and its place read from its refill fields
(`releaseKey?`), then the writes are one call.  A context with no place that
is on no queue is left as it is with no write, the link read above answering
`releaseRemoveOn`'s test.  The specification reads the core and the place as
options (`releaseCoreOf`, `releaseKeyOf`), each built when the store shares the
context's entry.  Proven equal (`releasePlace_eq_impl`). -/
def releasePlaceImpl (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) : SystemState :=
  match st.getSchedContext? s with
  | some sc =>
    if decide (noReleaseCoreWord ≤ sc.releaseCoreCode) || sc.releaseCoreCode == coreWord c then
      if sc.budgetRemaining.word == 0 && sc.refillHeadPresent then
        st.releaseReplace c s sc.refillHeadEligibleAt
      else if sc.releaseCoreCode == coreWord c then st.releaseRemoveQueued c s
      else st
    else st
  | none => st

theorem releaseCore?_beq_eq (sc : SchedContext) (c : CoreId) :
    (match sc.releaseCore? with | some d => d == c | none => true) =
      (decide (noReleaseCoreWord ≤ sc.releaseCoreCode) || sc.releaseCoreCode == coreWord c) := by
  have hc := c.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, eq_coreWord_iff,
    UInt64.le_iff_toNat_le, noReleaseCoreWord_toNat]
  cases e : sc.releaseCore? with
  | some d =>
    have hd := eq_coreWord_iff.mp ((sc.releaseCore?_eq_some_iff d).mp e)
    have hdl := d.isLt
    simp only [beq_iff_eq, Fin.ext_iff]
    omega
  | none =>
    have hn := (sc.releaseCore?_eq_none_iff).mp e
    simp only [true_iff]
    by_cases hl : Concurrency.numCores ≤ sc.releaseCoreCode.toNat
    · exact Or.inl hl
    · exact absurd (eq_coreWord_iff.mpr rfl) (hn ⟨sc.releaseCoreCode.toNat, by omega⟩)

@[csimp] theorem releasePlace_eq_impl : @releasePlace = @releasePlaceImpl := by
  funext st c s
  unfold releasePlace releasePlaceImpl releaseReplace releaseFreeFor releaseKeyOf releaseCoreOf
  unfold releaseRemoveOn releaseQueuedOn
  cases st.getSchedContext? s with
  | none => rfl
  | some sc =>
    simp only [Option.bind_some]
    rw [releaseCore?_beq_eq]
    unfold SchedContext.releaseKey?
    split
    · by_cases hB : sc.budgetRemaining.val = 0 <;> by_cases hP : sc.refillHeadPresent = true <;>
        simp [Budget.word_eq_zero_iff, hB, hP]
    · rfl

/-! ## The edits keep the object table's invariant -/

theorem releaseSetPrev_objects_invExt (st : SystemState) (n p : UInt32)
    (hInv : st.objects.invExt) : (st.releaseSetPrev n p).objects.invExt := by
  unfold releaseSetPrev
  split
  · exact hInv
  · exact mapSchedContextInPlace_objects_invExt _ _ _ hInv

theorem releaseUnlinkOn_objects_invExt (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : (st.releaseUnlinkOn c s).objects.invExt := by
  unfold releaseUnlinkOn
  split
  · dsimp only
    split
    · exact mapSchedContextInPlace_objects_invExt _ _ _ (releaseSetPrev_objects_invExt _ _ _ hInv)
    · exact mapSchedContextInPlace_objects_invExt _ _ _ (mapSchedContextInPlace_objects_invExt _ _ _ (releaseSetPrev_objects_invExt _ _ _ hInv))
  · exact hInv

theorem releaseRemoveOn_objects_invExt (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : (st.releaseRemoveOn c s).objects.invExt := by
  unfold releaseRemoveOn
  split
  · exact releaseUnlinkOn_objects_invExt st c s hInv
  · exact hInv

theorem releaseLinkIn_objects_invExt (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) (hInv : st.objects.invExt) : (st.releaseLinkIn c s t).objects.invExt := by
  unfold releaseLinkIn
  dsimp only
  split
  · exact mapSchedContextInPlace_objects_invExt _ _ _ (releaseSetPrev_objects_invExt _ _ _ hInv)
  · exact mapSchedContextInPlace_objects_invExt _ _ _ (mapSchedContextInPlace_objects_invExt _ _ _ (releaseSetPrev_objects_invExt _ _ _ hInv))

theorem releaseInsertOn_objects_invExt (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) (hInv : st.objects.invExt) : (st.releaseInsertOn c s t).objects.invExt := by
  unfold releaseInsertOn
  split
  · exact hInv
  · exact releaseLinkIn_objects_invExt st c s t hInv

theorem releaseRemoveAnywhere_objects_invExt (st : SystemState) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : (st.releaseRemoveAnywhere s).objects.invExt := by
  unfold releaseRemoveAnywhere
  split
  · exact releaseRemoveOn_objects_invExt _ _ _ hInv
  · exact hInv

theorem releasePlace_objects_invExt (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (hInv : st.objects.invExt) : (st.releasePlace c s).objects.invExt := by
  unfold releasePlace
  split
  · split
    · exact releaseInsertOn_objects_invExt _ _ _ _ (releaseRemoveOn_objects_invExt _ _ _ hInv)
    · exact releaseRemoveOn_objects_invExt _ _ _ hInv
  · exact hInv

/-! ## The edits write the objects and the release-queue slots alone -/

/-- `sch'` is `sch` with at most its release-queue slots (the abstract queues,
the heads and the counts) rewritten. -/
def _root_.SeLe4n.Model.SchedulerState.releaseOnly (sch' sch : SchedulerState) : Prop :=
  sch' = { sch with replenishQueue := sch'.replenishQueue, releaseHeadCode := sch'.releaseHeadCode,
                    releaseCount := sch'.releaseCount }


theorem _root_.SeLe4n.Model.SchedulerState.releaseOnly.refl (sch : SchedulerState) : sch.releaseOnly sch := rfl

theorem _root_.SeLe4n.Model.SchedulerState.releaseOnly.trans {a b d : SchedulerState} (h₂ : d.releaseOnly b) (h₁ : b.releaseOnly a) :
    d.releaseOnly a := by
  unfold SchedulerState.releaseOnly at *
  calc d = { b with replenishQueue := d.replenishQueue, releaseHeadCode := d.releaseHeadCode,
                    releaseCount := d.releaseCount } := h₂
    _ = _ := by rw [h₁]

theorem _root_.SeLe4n.Model.SchedulerState.releaseOnly.setReleaseHeadOnCore {a b : SchedulerState} (h : b.releaseOnly a) (c : CoreId) (v : UInt32) :
    (b.setReleaseHeadOnCore c v).releaseOnly a :=
  SchedulerState.releaseOnly.trans (b := b) rfl h

theorem _root_.SeLe4n.Model.SchedulerState.releaseOnly.setReleaseCountOnCore {a b : SchedulerState} (h : b.releaseOnly a) (c : CoreId) (v : Nat) :
    (b.setReleaseCountOnCore c v).releaseOnly a :=
  SchedulerState.releaseOnly.trans (b := b) rfl h

theorem _root_.SeLe4n.Model.SchedulerState.releaseOnly.setReplenishQueueOnCore {a b : SchedulerState} (h : b.releaseOnly a) (c : CoreId)
    (v : ReplenishQueue) : (b.setReplenishQueueOnCore c v).releaseOnly a :=
  SchedulerState.releaseOnly.trans (b := b) rfl h



/-- WS-ZA ZA6.3: `st'` is `st` with at most its objects and its release-queue
slots rewritten.  WS-UC UC3: and its object table no smaller. -/
structure releaseOnlyWrite (st' st : SystemState) : Prop where
  fields : st' = { st with objects := st'.objects, scheduler := st'.scheduler }
  sched : st'.scheduler.releaseOnly st.scheduler
  objectsCapacity : st.objects.capacity ≤ st'.objects.capacity
  /-- WS-SX SX53.2 part 8: and every ASID pool object reads as it did. -/
  asidPoolObjects : SystemState.poolsKeptFrom st' st

namespace releaseOnlyWrite

theorem refl (st : SystemState) : releaseOnlyWrite st st :=
  ⟨rfl, rfl, Nat.le_refl _, .refl st⟩

theorem trans {a b d : SystemState} (h₂ : releaseOnlyWrite d b) (h₁ : releaseOnlyWrite b a) :
    releaseOnlyWrite d a := by
  refine ⟨?_, SchedulerState.releaseOnly.trans h₂.2 h₁.2,
    Nat.le_trans h₁.objectsCapacity h₂.objectsCapacity,
    h₂.asidPoolObjects.trans h₁.asidPoolObjects⟩
  calc d = { b with objects := d.objects, scheduler := d.scheduler } := h₂.1
    _ = _ := by rw [h₁.1]

/-- WS-UC UC2: a release-only write moves no bookkeeping ghost. -/
theorem ghostsKept {st' st : SystemState} (h : releaseOnlyWrite st' st) : ghostsKept st' st :=
  ⟨by rw [h.1], by rw [h.1], by rw [h.1], h.objectsCapacity, ⟨by rw [h.1], by rw [h.1]⟩, by rw [h.1],
    h.asidPoolObjects⟩

/-- WS-ZA ZA6.4: a release-only write leaves every core's run queue, current
thread and domain state. -/
theorem runQueueOnCore {st' st : SystemState} (h : releaseOnlyWrite st' st) (c : CoreId) :
    st'.scheduler.runQueueOnCore c = st.scheduler.runQueueOnCore c := by rw [h.2]; rfl

theorem currentOnCore {st' st : SystemState} (h : releaseOnlyWrite st' st) (c : CoreId) :
    st'.scheduler.currentOnCore c = st.scheduler.currentOnCore c := by rw [h.2]; rfl

theorem activeDomainOnCore {st' st : SystemState} (h : releaseOnlyWrite st' st) (c : CoreId) :
    st'.scheduler.activeDomainOnCore c = st.scheduler.activeDomainOnCore c := by rw [h.2]; rfl

theorem domainTimeRemainingOnCore {st' st : SystemState} (h : releaseOnlyWrite st' st)
    (c : CoreId) :
    st'.scheduler.domainTimeRemainingOnCore c = st.scheduler.domainTimeRemainingOnCore c := by
  rw [h.2]; rfl

theorem domainScheduleIndexOnCore {st' st : SystemState} (h : releaseOnlyWrite st' st)
    (c : CoreId) :
    st'.scheduler.domainScheduleIndexOnCore c = st.scheduler.domainScheduleIndexOnCore c := by
  rw [h.2]; rfl

theorem mapSchedContextInPlace (st : SystemState) (s : SeLe4n.SchedContextId)
    (g : SchedContext → SchedContext) : releaseOnlyWrite (st.mapSchedContextInPlace s g) st :=
  ⟨rfl, rfl, Nat.le_of_eq (ObjectStore.mapValueAt_capacity _ _ _).symm, fun hI =>
    ⟨ObjectStore.invExt_mapValueAt _ _ _ hI, fun o => by
    unfold SystemState.asidPoolAt?
    rw [objects_mapSchedContextInPlace]
    by_cases hk : (s.toObjId == o) = true
    · rw [ite_eq_left hk]
      cases st.objects[o]? with
      | none => rfl
      | some x => cases x <;> rfl
    · rw [ite_eq_right hk]⟩⟩

theorem withScheduler {a b : SystemState} (h : releaseOnlyWrite b a) {sch : SchedulerState}
    (hs : sch.releaseOnly b.scheduler) : releaseOnlyWrite { b with scheduler := sch } a := by
  refine ⟨?_, SchedulerState.releaseOnly.trans hs h.2, h.objectsCapacity, h.asidPoolObjects⟩
  show { b with scheduler := sch } = _
  conv => lhs; rw [h.1]

theorem machine {a b : SystemState} (h : releaseOnlyWrite b a) : b.machine = a.machine := by
  rw [h.1]

/-- A store's no-retype check reads the same across a release-queue edit: it
reads only the object table, and an object's kind is kept with its fields. -/
theorem storeLeavesIndexAndTypes_eq {st' st : SystemState}
    (hA : objectsAgreeOffReleaseLinks st' st) (id : SeLe4n.ObjId) (ty : KernelObjectType) :
    storeLeavesIndexAndTypes st' id ty = storeLeavesIndexAndTypes st id ty := by
  have hx := hA id
  unfold storeLeavesIndexAndTypes storeKeepsKind
  cases e : st.objects[id]? with
  | none =>
    cases e' : st'.objects[id]? with
    | none => rfl
    | some _ => rw [e, e'] at hx; cases hx
  | some o =>
    cases e' : st'.objects[id]? with
    | none => rw [e, e'] at hx; cases hx
    | some o' =>
      rw [e, e'] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      cases o <;> cases o' <;> (first | rfl | simp_all [KernelObject.withoutRelease])


end releaseOnlyWrite

theorem releaseSetPrev_releaseOnlyWrite (st : SystemState) (n p : UInt32) :
    releaseOnlyWrite (st.releaseSetPrev n p) st := by
  unfold releaseSetPrev
  split
  · exact .refl _
  · exact releaseOnlyWrite.mapSchedContextInPlace _ _ _

theorem releaseUnlinkOn_releaseOnlyWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    releaseOnlyWrite (st.releaseUnlinkOn c s) st := by
  unfold releaseUnlinkOn
  split
  · dsimp only
    split
    · exact (((releaseOnlyWrite.mapSchedContextInPlace _ _ _).trans
        (releaseSetPrev_releaseOnlyWrite _ _ _)).withScheduler
        ((SchedulerState.releaseOnly.refl _).setReleaseHeadOnCore _ _)).withScheduler
        ((SchedulerState.releaseOnly.refl _).setReleaseCountOnCore _ _)
    · exact ((releaseOnlyWrite.mapSchedContextInPlace _ _ _).trans
        ((releaseOnlyWrite.mapSchedContextInPlace _ _ _).trans
          (releaseSetPrev_releaseOnlyWrite _ _ _))).withScheduler
        ((SchedulerState.releaseOnly.refl _).setReleaseCountOnCore _ _)
  · exact .refl _

theorem releaseRemoveOn_releaseOnlyWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    releaseOnlyWrite (st.releaseRemoveOn c s) st := by
  unfold releaseRemoveOn
  split
  · exact (releaseUnlinkOn_releaseOnlyWrite st c s).withScheduler
      ((SchedulerState.releaseOnly.refl _).setReplenishQueueOnCore _ _)
  · exact .refl _

theorem releaseLinkIn_releaseOnlyWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) : releaseOnlyWrite (st.releaseLinkIn c s t) st := by
  unfold releaseLinkIn
  dsimp only
  split
  · exact (((releaseOnlyWrite.mapSchedContextInPlace _ _ _).trans
        (releaseSetPrev_releaseOnlyWrite _ _ _)).withScheduler
      ((SchedulerState.releaseOnly.refl _).setReleaseHeadOnCore _ _)).withScheduler
      ((SchedulerState.releaseOnly.refl _).setReleaseCountOnCore _ _)
  · exact ((releaseOnlyWrite.mapSchedContextInPlace _ _ _).trans
      ((releaseOnlyWrite.mapSchedContextInPlace _ _ _).trans
          (releaseSetPrev_releaseOnlyWrite _ _ _))).withScheduler
      ((SchedulerState.releaseOnly.refl _).setReleaseCountOnCore _ _)

theorem releaseInsertFresh_releaseOnlyWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) : releaseOnlyWrite (st.releaseInsertFresh c s t) st :=
  (releaseLinkIn_releaseOnlyWrite st c s t).withScheduler
    ((SchedulerState.releaseOnly.refl _).setReplenishQueueOnCore _ _)

theorem releaseInsertOn_releaseOnlyWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (t : UInt64) : releaseOnlyWrite (st.releaseInsertOn c s t) st := by
  unfold releaseInsertOn
  split
  · exact .refl _
  · exact releaseInsertFresh_releaseOnlyWrite st c s t

theorem releaseRemoveAnywhere_releaseOnlyWrite (st : SystemState) (s : SeLe4n.SchedContextId) :
    releaseOnlyWrite (st.releaseRemoveAnywhere s) st := by
  unfold releaseRemoveAnywhere
  split
  · exact releaseRemoveOn_releaseOnlyWrite _ _ _
  · exact .refl _

theorem releasePlace_releaseOnlyWrite (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    releaseOnlyWrite (st.releasePlace c s) st := by
  unfold releasePlace
  split
  · split
    · exact (releaseInsertOn_releaseOnlyWrite _ _ _ _).trans (releaseRemoveOn_releaseOnlyWrite _ _ _)
    · exact releaseRemoveOn_releaseOnlyWrite _ _ _
  · exact .refl _

/-! ## Moving a context between cores -/

/-- After its removal from the queue it was on, a context is on no queue. -/
theorem releaseRemoveOn_not_queued {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    (hq : st.releaseQueuedOn c s = true) :
    (st.releaseRemoveOn c s).releaseQueuedAnywhere s = false := by
  rw [releaseQueuedAnywhere_eq_false_iff, releaseRemoveOn_of_queued hq]
  intro c'
  show (st.releaseUnlinkOn c s).releaseLinkOn c' s = none
  rw [releaseLinkOn_releaseUnlinkOn st c s hq]; simp

/-- The guarded insert of a context on no queue is the fresh insert. -/
theorem releaseInsertOn_eq_fresh {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    {t : UInt64} (hfree : st.releaseQueuedAnywhere s = false)
    (hsome : (st.getSchedContext? s).isSome = true) (hs0 : s.val ≠ 0) :
    st.releaseInsertOn c s t = st.releaseInsertFresh c s t := by
  unfold releaseInsertOn
  rw [ite_eq_right]
  cases e : st.getSchedContext? s with
  | none => rw [e] at hsome; cases hsome
  | some _ =>
    have hw : s.word ≠ 0 := fun e => hs0 ((SeLe4n.SchedContextId.val_eq_zero_iff s).2 e)
    simp [hfree, hw]

/-- A context on core `c`'s queue holds the entry its link keys. -/
theorem releaseQueueRefinedOnCore.mem_of_queued {st : SystemState} {c : CoreId}
    (h : st.releaseQueueRefinedOnCore c) {s : SeLe4n.SchedContextId}
    (hq : st.releaseQueuedOn c s = true) :
    (s, st.releaseAtOn c s) ∈ (st.scheduler.replenishQueueOnCore c).entries := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((h.queued s).mp hq)
  rw [h.at_eq e he]; exact he

/-- A context off core `c`'s queue holds no entry there. -/
theorem releaseQueueRefinedOnCore.not_mem_of_not_queued {st : SystemState} {c : CoreId}
    (h : st.releaseQueueRefinedOnCore c) {s : SeLe4n.SchedContextId}
    (hq : st.releaseQueuedOn c s = false) (t : UInt64) :
    (s, t) ∉ (st.scheduler.replenishQueueOnCore c).entries := fun m => by
  have := (h.queued s).mpr (List.mem_map.mpr ⟨_, m, rfl⟩)
  rw [hq] at this; cases this

/-- An entry naming `s` on core `c`'s queue is `s`'s keyed entry. -/
theorem releaseQueueRefinedOnCore.eq_of_mem {st : SystemState} {c : CoreId}
    (h : st.releaseQueueRefinedOnCore c) {s : SeLe4n.SchedContextId} {t : UInt64}
    (m : (s, t) ∈ (st.scheduler.replenishQueueOnCore c).entries) :
    st.releaseQueuedOn c s = true ∧ st.releaseAtOn c s = t :=
  ⟨(h.queued s).mpr (List.mem_map.mpr ⟨_, m, rfl⟩), h.at_eq _ m⟩

theorem releaseInsertOn_replenishQueueOnCore_ne (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (t : UInt64) (c' : CoreId) (h : c' ≠ c) :
    (st.releaseInsertOn c s t).scheduler.replenishQueueOnCore c' =
      st.scheduler.replenishQueueOnCore c' := by
  unfold releaseInsertOn
  split
  · rfl
  · rw [releaseInsertFresh_replenishQueueOnCore, ite_eq_right h]

/-- The reserved id `0` is never queued: its insert writes nothing. -/
theorem releaseInsertOn_of_zero (st : SystemState) (c : CoreId) {s : SeLe4n.SchedContextId}
    (t : UInt64) (hs : s.val = 0) : st.releaseInsertOn c s t = st := by
  unfold releaseInsertOn
  rw [ite_eq_left (by simp [(SeLe4n.SchedContextId.val_eq_zero_iff s).1 hs])]

/-- **A removal only ever drops entries**: every core's abstract queue after it
holds a subset of what it held before, whatever the links say. -/
theorem releaseRemoveOn_entries_subset (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId)
    (c' : CoreId) (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ ((st.releaseRemoveOn c s).scheduler.replenishQueueOnCore c').entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c').entries := by
  rw [releaseRemoveOn_replenishQueueOnCore] at he
  split at he
  · rename_i hc; subst hc
    exact releaseDropped_entries_subset st _ s he
  · exact he

/-- ...and, on an agreeing core, never keeps an entry naming the removed context. -/
theorem releaseRemoveOn_entries_ne {st : SystemState} {c : CoreId}
    (h : st.releaseQueueRefinedOnCore c) (s : SeLe4n.SchedContextId)
    (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ ((st.releaseRemoveOn c s).scheduler.replenishQueueOnCore c).entries) : e.1 ≠ s := by
  rw [releaseRemoveOn_replenishQueueOnCore, ite_eq_left rfl,
    releaseDropped_entries_of_refined h] at he
  intro hk
  have := (List.mem_filter.mp he).2
  simp [hk] at this

/-- On a core free for it, the removal leaves the context on no queue. -/
theorem releaseRemoveOn_not_queued_of_free {st : SystemState} {c : CoreId}
    {s : SeLe4n.SchedContextId} (hf : st.releaseFreeFor c s = true) :
    (st.releaseRemoveOn c s).releaseQueuedAnywhere s = false := by
  cases e : st.releaseCoreOf s with
  | some d =>
    have hd : d = c := (releaseFreeFor_iff st c s).mp hf d e
    subst hd
    exact releaseRemoveOn_not_queued (releaseQueuedOn_of_releaseCoreOf e)
  | none =>
    rw [releaseQueuedAnywhere_eq_false_iff]
    intro c'
    rw [releaseRemoveOn_of_not_queued
      (by rw [releaseQueuedOn_eq, releaseLinkOn_of_releaseCoreOf_none e c]; rfl)]
    exact releaseLinkOn_of_releaseCoreOf_none e c'

theorem releasePlace_agree (st : SystemState) (c : CoreId) (s : SeLe4n.SchedContextId) :
    objectsAgreeOffReleaseLinks (st.releasePlace c s) st := by
  unfold releasePlace
  split
  · split
    · exact (releaseInsertOn_agree _ _ _ _).trans (releaseRemoveOn_agree _ _ _)
    · exact releaseRemoveOn_agree _ _ _
  · exact .refl _

theorem releasePlace_refined {st : SystemState} (h : st.releaseQueueRefined) (c : CoreId)
    (s : SeLe4n.SchedContextId) : (st.releasePlace c s).releaseQueueRefined := by
  unfold releasePlace
  split
  · split
    · exact releaseInsertOn_refined (releaseRemoveOn_refined h c s) _ _ _
    · exact releaseRemoveOn_refined h c s
  · exact h

/-- **The insert's refusal is dead** on a free core: after the removal the
context is on no queue and still held, so placing it always links it in. -/
theorem releasePlace_eq_fresh {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    {sc : SchedContext} {t : UInt64} (hf : st.releaseFreeFor c s = true)
    (hsc : st.getSchedContext? s = some sc) (hk : sc.releaseKey? = some t) (hs0 : s.val ≠ 0) :
    st.releasePlace c s = (st.releaseRemoveOn c s).releaseInsertFresh c s t := by
  unfold releasePlace
  rw [ite_eq_left hf, releaseKeyOf_eq_some.mpr ⟨sc, hsc, hk⟩]
  dsimp only
  refine releaseInsertOn_eq_fresh (releaseRemoveOn_not_queued_of_free hf) ?_ hs0
  rw [(releaseRemoveOn_agree st c s).getSchedContext?_isSome, hsc]; rfl

/-- **Placing writes core `c`'s abstract queue alone.** -/
theorem releasePlace_replenishQueueOnCore_ne (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (c' : CoreId) (h : c' ≠ c) :
    (st.releasePlace c s).scheduler.replenishQueueOnCore c' =
      st.scheduler.replenishQueueOnCore c' := by
  unfold releasePlace
  split
  · split
    · rw [releaseInsertOn_replenishQueueOnCore_ne _ _ _ _ _ h,
        releaseRemoveOn_replenishQueueOnCore, ite_eq_right h]
    · rw [releaseRemoveOn_replenishQueueOnCore, ite_eq_right h]
  · rfl

/-- **What placing writes to core `c`'s abstract queue**: the context's entry
dropped and, when it has a place, placed there. -/
theorem releasePlace_replenishQueueOnCore_self {st : SystemState} {c : CoreId}
    {s : SeLe4n.SchedContextId} (hf : st.releaseFreeFor c s = true) (hs0 : s.val ≠ 0) :
    (st.releasePlace c s).scheduler.replenishQueueOnCore c =
      match st.releaseKeyOf s with
      | some t => (st.releaseDropped c s).insert s t
      | none => st.releaseDropped c s := by
  cases hk : st.releaseKeyOf s with
  | none =>
    unfold releasePlace; rw [ite_eq_left hf, hk]; dsimp only
    rw [releaseRemoveOn_replenishQueueOnCore, ite_eq_left rfl]
  | some t =>
    dsimp only
    obtain ⟨sc, hsc, hk'⟩ := releaseKeyOf_eq_some.mp hk
    rw [releasePlace_eq_fresh hf hsc hk' hs0, releaseInsertFresh_replenishQueueOnCore, ite_eq_left rfl,
      releaseRemoveOn_replenishQueueOnCore, ite_eq_left rfl]

/-- Placing the reserved id `0` on a core free for it drops its entry and
queues nothing. -/
theorem releasePlace_replenishQueueOnCore_self_of_zero {st : SystemState} {c : CoreId}
    {s : SeLe4n.SchedContextId} (hf : st.releaseFreeFor c s = true) (hs0 : s.val = 0) :
    (st.releasePlace c s).scheduler.replenishQueueOnCore c =
      st.releaseDropped c s := by
  unfold releasePlace
  rw [ite_eq_left hf]
  split
  · rw [releaseInsertOn_of_zero _ _ _ hs0, releaseRemoveOn_replenishQueueOnCore, ite_eq_left rfl]
  · rw [releaseRemoveOn_replenishQueueOnCore, ite_eq_left rfl]

/-- A core not free for the context is left as it was. -/
theorem releasePlace_of_not_free {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    (hf : st.releaseFreeFor c s = false) : st.releasePlace c s = st := by
  unfold releasePlace; rw [ite_eq_right (by rw [hf]; decide)]

/-- An entry of a queue with `s` dropped and re-inserted at `t` was there
before or is `(s, t)`. -/
theorem _root_.SeLe4n.Kernel.ReplenishQueue.mem_remove_insert {q : ReplenishQueue}
    {s : SeLe4n.SchedContextId} {t : UInt64} {e : SeLe4n.SchedContextId × UInt64}
    (he : e ∈ ((q.remove s).insert s t).entries) : e ∈ q.entries ∨ e = (s, t) := by
  simp only [ReplenishQueue.insert, ReplenishQueue.remove] at he
  rw [insertSorted_eq_split] at he
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | he | he
  · exact Or.inl (List.mem_filter.mp ((List.takeWhile_sublist _).subset he)).1
  · exact Or.inr he
  · exact Or.inl (List.mem_filter.mp ((List.dropWhile_sublist _).subset he)).1

theorem _root_.SeLe4n.Kernel.ReplenishQueue.mem_of_mem_remove {q : ReplenishQueue}
    {s : SeLe4n.SchedContextId} {e : SeLe4n.SchedContextId × UInt64}
    (he : e ∈ (q.remove s).entries) : e ∈ q.entries :=
  (List.mem_filter.mp he).1

/-- An entry of a queue with `(s, t)` inserted was there before or is `(s, t)`. -/
theorem _root_.SeLe4n.Kernel.ReplenishQueue.mem_insert_cases {q : ReplenishQueue}
    {s : SeLe4n.SchedContextId} {t : UInt64} {e : SeLe4n.SchedContextId × UInt64}
    (he : e ∈ (q.insert s t).entries) : e ∈ q.entries ∨ e = (s, t) := by
  simp only [ReplenishQueue.insert] at he
  rw [insertSorted_eq_split] at he
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | he | he
  · exact Or.inl ((List.takeWhile_sublist _).subset he)
  · exact Or.inr he
  · exact Or.inl ((List.dropWhile_sublist _).subset he)

/-- An entry of core `c`'s dropped queue with `(s, t)` inserted was on the
queue before or is `(s, t)`. -/
theorem releaseDropped_mem_insert {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId}
    {t : UInt64} {e : SeLe4n.SchedContextId × UInt64}
    (he : e ∈ ((st.releaseDropped c s).insert s t).entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c).entries ∨ e = (s, t) :=
  (ReplenishQueue.mem_insert_cases he).imp (releaseDropped_entries_subset st c s) id

/-- **Placing adds no other context's entry**: every entry on any core's queue
afterwards was there before, or is the placed context's own, at its key. -/
theorem releasePlace_entries_cases (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (c' : CoreId) (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ ((st.releasePlace c s).scheduler.replenishQueueOnCore c').entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c').entries ∨
      (e.1 = s ∧ st.releaseKeyOf s = some e.2) := by
  by_cases hc : c' = c
  · subst hc
    cases hf : st.releaseFreeFor c' s with
    | false => rw [releasePlace_of_not_free hf] at he; exact Or.inl he
    | true =>
      by_cases hs0 : s.val = 0
      · rw [releasePlace_replenishQueueOnCore_self_of_zero hf hs0] at he
        exact Or.inl (releaseDropped_entries_subset st _ s he)
      rw [releasePlace_replenishQueueOnCore_self hf hs0] at he
      cases hk : st.releaseKeyOf s with
      | none => rw [hk] at he; exact Or.inl (releaseDropped_entries_subset st _ s he)
      | some t =>
        rw [hk] at he
        rcases releaseDropped_mem_insert he with m | rfl
        · exact Or.inl m
        · exact Or.inr ⟨rfl, rfl⟩
  · rw [releasePlace_replenishQueueOnCore_ne st c s c' hc] at he; exact Or.inl he

theorem releasePlace_entries_provenance (st : SystemState) (c : CoreId)
    (s : SeLe4n.SchedContextId) (c' : CoreId) (e : SeLe4n.SchedContextId × UInt64)
    (he : e ∈ ((st.releasePlace c s).scheduler.replenishQueueOnCore c').entries) :
    e ∈ (st.scheduler.replenishQueueOnCore c').entries ∨ e.1 = s :=
  (releasePlace_entries_cases st c s c' e he).imp id And.left

/-- **Placing keeps the queues keyed.** -/
theorem releasePlace_keyed {st : SystemState} (hK : st.releaseQueueKeyed)
    (c : CoreId) (s : SeLe4n.SchedContextId) : (st.releasePlace c s).releaseQueueKeyed := by
  refine releaseQueueKeyed_of hK (releasePlace_agree st c s) fun c' e he => ?_
  rcases releasePlace_entries_cases st c s c' e he with m | ⟨hs, hk⟩
  · exact Or.inl m
  · right; rw [(releasePlace_agree st c s).releaseKeyOf, hs]; exact hk

/-- **Placing strands no refill**: on a core free for it, a context with a place
is on that core's queue at it afterwards. -/
theorem releasePlace_mem {st : SystemState} {c : CoreId} {s : SeLe4n.SchedContextId} {t : UInt64}
    (hf : st.releaseFreeFor c s = true) (hk : st.releaseKeyOf s = some t) (hs0 : s.val ≠ 0) :
    (s, t) ∈ ((st.releasePlace c s).scheduler.replenishQueueOnCore c).entries := by
  rw [releasePlace_replenishQueueOnCore_self hf hs0, hk]
  simp only [ReplenishQueue.insert]
  rw [insertSorted_eq_split]
  simp

/-- On a core free for it, a context holding no pending refill is on no queue
after placing it. -/
theorem releasePlace_not_mem {st : SystemState} (h : st.releaseQueueRefined) {c : CoreId}
    {s : SeLe4n.SchedContextId} (hf : st.releaseFreeFor c s = true)
    (hk : st.releaseKeyOf s = none) (c' : CoreId) :
    s ∉ (st.releasePlace c s).releaseIds c' := by
  have hEq : st.releasePlace c s = st.releaseRemoveOn c s := by
    unfold releasePlace; rw [ite_eq_left hf, hk]
  rw [hEq]
  intro m
  have hq := ((releaseRemoveOn_refined h c s c').queued s).mpr m
  have hn := (releaseQueuedAnywhere_eq_false_iff _ s).mp (releaseRemoveOn_not_queued_of_free hf) c'
  rw [releaseQueuedOn_eq, hn] at hq; cases hq

/-! ## No refill is stranded -/

/-- A context's place when it is bound: its `releaseKey?` while a thread holds
it, `none` otherwise. -/
@[inline] def _root_.SeLe4n.Kernel.SchedContext.boundReleaseKey? (sc : SchedContext) :
    Option UInt64 :=
  if sc.boundThread.isSome then sc.releaseKey? else none

/-- WS-ZA ZA6.33: **the thread holding a context is not suspended**: the
context is bound, and its thread has a TCB that is not `.Inactive`.  seL4-MCS's
`suspend` takes a thread's context off the release queue (`tcbReleaseRemove`)
and leaves it bound, so a context whose holder is suspended is on no queue
until `restart` resumes it (`schedContext_resume`). -/
@[inline] def holderActive (st : SystemState) (sc : SchedContext) : Bool :=
  match sc.boundThread with
  | some t => (st.getTcb? t).any fun x => x.threadState != .Inactive
  | none => false

/-- A context whose holder is not suspended is bound. -/
theorem holderActive_bound {st : SystemState} {sc : SchedContext}
    (h : st.holderActive sc = true) : sc.boundThread.isSome = true := by
  unfold holderActive at h
  cases e : sc.boundThread with
  | none => rw [e] at h; cases h
  | some _ => rfl

/-- WS-ZA ZA6.33: a context's place while a thread that is not suspended holds
it: its `releaseKey?` then, `none` otherwise. -/
@[inline] def heldReleaseKey? (st : SystemState) (sc : SchedContext) : Option UInt64 :=
  if st.holderActive sc then sc.releaseKey? else none

/-- A held place is a bound place. -/
theorem heldReleaseKey?_bound {st : SystemState} {sc : SchedContext} {t : UInt64}
    (h : st.heldReleaseKey? sc = some t) : sc.boundReleaseKey? = some t := by
  unfold heldReleaseKey? at h
  unfold SchedContext.boundReleaseKey?
  split at h
  · rw [ite_eq_left (holderActive_bound ‹_›)]; exact h
  · cases h

/-- ...read through the store. -/
theorem bind_heldReleaseKey?_bound {st st0 : SystemState} {s : SeLe4n.SchedContextId} {t : UInt64}
    (h : (st0.getSchedContext? s).bind st.heldReleaseKey? = some t) :
    (st0.getSchedContext? s).bind SchedContext.boundReleaseKey? = some t := by
  cases e : st0.getSchedContext? s with
  | none => rw [e] at h; cases h
  | some sc => rw [e] at h; exact heldReleaseKey?_bound h

/-- Two states with the same threads read every context's held place alike. -/
theorem heldReleaseKey?_of_getTcb? {st st' : SystemState}
    (h : ∀ t, st'.getTcb? t = st.getTcb? t) (sc : SchedContext) :
    st'.heldReleaseKey? sc = st.heldReleaseKey? sc := by
  unfold heldReleaseKey? holderActive
  cases sc.boundThread with
  | none => rfl
  | some t => simp only [h t]

/-- WS-ZA ZA6.4 / ZA6.33: **no refill is stranded** (seL4-MCS's release-queue
rule): every context held by a thread that is not suspended, whose head refill
is used up and pending, is on some core's release queue, at that refill's
release time.  A context left off every queue with a pending refill would never
be released: the drain reads the queues alone.  A context bound to a suspended
thread is exempt, as seL4-MCS's invariants state it: `suspend` takes it off the
queue and `restart` puts it back (`schedContext_resume`). -/
def releaseNoRefillStranded (st : SystemState) : Prop :=
  ∀ s t, s.val ≠ 0 → (st.getSchedContext? s).bind st.heldReleaseKey? = some t →
    ∃ c, (s, t) ∈ (st.scheduler.replenishQueueOnCore c).entries

/-- **A step that holds every context off its release fields and every queue's
entries keeps no refill stranded.** -/
theorem releaseNoRefillStranded_of_frame {st st' : SystemState} (h : st.releaseNoRefillStranded)
    (hA : objectsAgreeOffReleaseLinks st' st)
    (hQ : ∀ c, (st'.scheduler.replenishQueueOnCore c).entries =
      (st.scheduler.replenishQueueOnCore c).entries) :
    st'.releaseNoRefillStranded := by
  intro s t hs0 hk
  have hm := hA.getSchedContext?_map st.heldReleaseKey? (fun _ => rfl) s
  have hH : st'.heldReleaseKey? = st.heldReleaseKey? :=
    funext (heldReleaseKey?_of_getTcb? hA.getTcb?)
  rw [hH] at hk
  have hk' : (st.getSchedContext? s).bind st.heldReleaseKey? = some t := by
    cases e : st.getSchedContext? s <;> cases e' : st'.getSchedContext? s <;>
      rw [e, e'] at hm <;> rw [e'] at hk <;> simp_all
  obtain ⟨c, hc⟩ := h s t hs0 hk'
  exact ⟨c, by rw [hQ c]; exact hc⟩

/-- **Placing a context strands no refill**: the placed context is on its core's
queue at its place when it has one, and every other context's entry stays where
it was. -/
theorem releasePlace_noRefillStranded {st : SystemState} (h : st.releaseNoRefillStranded)
    (c : CoreId) (s : SeLe4n.SchedContextId) : (st.releasePlace c s).releaseNoRefillStranded := by
  cases hf : st.releaseFreeFor c s with
  | false => rw [releasePlace_of_not_free hf]; exact h
  | true =>
    intro s' t hs0' hk
    have hm := (releasePlace_agree st c s).getSchedContext?_map
      st.heldReleaseKey? (fun _ => rfl) s'
    have hH : (st.releasePlace c s).heldReleaseKey? = st.heldReleaseKey? :=
      funext (heldReleaseKey?_of_getTcb? (releasePlace_agree st c s).getTcb?)
    rw [hH] at hk
    have hk' : (st.getSchedContext? s').bind st.heldReleaseKey? = some t := by
      cases e : st.getSchedContext? s' <;> cases e' : (st.releasePlace c s).getSchedContext? s' <;>
        rw [e, e'] at hm <;> rw [e'] at hk <;> simp_all
    by_cases hs : s' = s
    · subst hs
      refine ⟨c, releasePlace_mem hf ?_ hs0'⟩
      unfold SystemState.releaseKeyOf
      cases e : st.getSchedContext? s' with
      | none => rw [e] at hk'; cases hk'
      | some sc =>
        rw [e] at hk'
        simp only [Option.bind_some, heldReleaseKey?] at hk' ⊢
        split at hk'
        · exact hk'
        · cases hk'
    · obtain ⟨d, hd⟩ := h s' t hs0' hk'
      refine ⟨d, ?_⟩
      by_cases hdc : d = c
      · subst hdc
        have hr : (s', t) ∈ (st.releaseDropped d s).entries :=
          releaseDropped_mem_of_ne st d s hd hs
        by_cases hs0 : s.val = 0
        · rw [releasePlace_replenishQueueOnCore_self_of_zero hf hs0]; exact hr
        rw [releasePlace_replenishQueueOnCore_self hf hs0]
        split
        · exact subset_insertSorted _ _ _ _ hr
        · exact hr
      · rw [releasePlace_replenishQueueOnCore_ne st c s d hdc]; exact hd

/-! ## Steps that write no release field -/

/-- A scheduler's release-queue slots: the abstract queues, the heads and the
counts. -/
noncomputable def _root_.SeLe4n.Model.SchedulerState.releaseSlots (sch : SchedulerState) :
    SeLe4n.Erased (Vector SeLe4n.Kernel.ReplenishQueue SeLe4n.Kernel.Concurrency.numCores) ×
      SeLe4n.WordVec32 SeLe4n.Kernel.Concurrency.numCores × SeLe4n.WordVec SeLe4n.Kernel.Concurrency.numCores :=
  (sch.replenishQueue, sch.releaseHeadCode, sch.releaseCount)

/-- WS-ZA ZA6.3: `st'` holds `st`'s release queues exactly — every context's
link on every core, and every release-queue slot. -/
def releaseStateAgree (st' st : SystemState) : Prop :=
  ReleaseLinksAgree st' st ∧ st'.scheduler.releaseSlots = st.scheduler.releaseSlots

namespace releaseStateAgree

theorem refl (st : SystemState) : releaseStateAgree st st := ⟨.refl st, rfl⟩

theorem trans {a b d : SystemState} (h₁ : releaseStateAgree a b) (h₂ : releaseStateAgree b d) :
    releaseStateAgree a d := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- **A step holding the release queues keeps them refined.** -/
theorem refined {st st' : SystemState} (h : releaseStateAgree st' st)
    (hr : st.releaseQueueRefined) : st'.releaseQueueRefined := by
  have hS := h.2
  simp only [SchedulerState.releaseSlots, Prod.mk.injEq] at hS
  exact releaseQueueRefined_of_frame h.1 hS.1 hS.2.1 hS.2.2 hr

theorem replenishQueueOnCore {st st' : SystemState} (h : releaseStateAgree st' st) (c : CoreId) :
    st'.scheduler.replenishQueueOnCore c = st.scheduler.replenishQueueOnCore c := by
  have hS := h.2
  simp only [SchedulerState.releaseSlots, Prod.mk.injEq] at hS
  unfold SchedulerState.replenishQueueOnCore; rw [hS.1]

theorem of_getSchedContext? {st st' : SystemState}
    (hG : ∀ s, st'.getSchedContext? s = st.getSchedContext? s)
    (hS : st'.scheduler.releaseSlots = st.scheduler.releaseSlots) : releaseStateAgree st' st :=
  ⟨.of_getSchedContext? hG, hS⟩

theorem of_objects_eq {st st' : SystemState} (hO : st'.objects = st.objects)
    (hS : st'.scheduler.releaseSlots = st.scheduler.releaseSlots) : releaseStateAgree st' st :=
  ⟨.of_objects_eq hO, hS⟩

/-- A store whose object gives its slot's release links holds the release
queues. -/
theorem storeObject {st st' : SystemState} {k : SeLe4n.ObjId} {o : KernelObject}
    (hInv : st.objects.invExt) (hS : SeLe4n.Model.storeObject k o st = .ok ((), st'))
    (h : ∀ c, objReleaseLinkOn (some o) c = objReleaseLinkOn st.objects[k]? c) :
    releaseStateAgree st' st := by
  unfold SeLe4n.Model.storeObject at hS; cases hS; exact ⟨.insert hInv rfl h, rfl⟩

/-- A store of a thread over a thread holds the release queues. -/
theorem storeObject_tcb {st st' : SystemState} {k : SeLe4n.ObjId} {t old : TCB}
    (hInv : st.objects.invExt) (hS : SeLe4n.Model.storeObject k (.tcb t) st = .ok ((), st'))
    (hOld : st.objects[k]? = some (.tcb old)) : releaseStateAgree st' st :=
  storeObject hInv hS fun _ => by rw [hOld]; rfl

/-- A context update keeping its link fields holds the release queues. -/
theorem updateSchedContext (st : SystemState) (scId : SeLe4n.SchedContextId)
    (f : SchedContext → SchedContext) (hInv : st.objects.invExt)
    (hf : ∀ sc, (f sc).releaseNextCode = sc.releaseNextCode ∧
      (f sc).releaseCoreCode = sc.releaseCoreCode ∧ (f sc).releaseAt = sc.releaseAt ∧
      (f sc).releasePrevCode = sc.releasePrevCode) :
    releaseStateAgree (st.updateSchedContext scId f) st := by
  refine ⟨fun c s => ?_, by rw [updateSchedContext_scheduler]⟩
  unfold releaseLinkOn
  by_cases hs : s = scId
  · subst hs
    rw [updateSchedContext_getSchedContext?_self _ _ _ hInv]
    cases st.getSchedContext? s with
    | none => rfl
    | some sc =>
      simp only [Option.map_some]
      obtain ⟨h1, h2, h3, h4⟩ := hf sc
      unfold SchedContext.releaseLinkOn
      rw [h1, h2, h3, h4]
  · rw [updateSchedContext_getSchedContext?_ne _ _ _ hInv _
      (fun h => hs (SeLe4n.SchedContextId.toObjId_injective _ _ h).symm)]

end releaseStateAgree
