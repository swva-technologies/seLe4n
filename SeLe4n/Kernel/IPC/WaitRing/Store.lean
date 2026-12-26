-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Model.ObjectStore
import SeLe4n.Kernel.IPC.WaitRing.Model

/-! # Wait rings in the object table

WS-WQ.  A queue's links are TCB fields: `waitPrevCode` / `waitNextCode` for the
ring of waiters and `runLeadPrevCode` / `runLeadNextCode` for the ring of run
leaders, read with the TCB's priority.  `view o h` reads the table `o` as the
model's state (`St`) for the queue whose word is `h`, and each operation here is
the model's operation written into the table: the same reads, and each link
write a write of one TCB field in its slot.

The table and the model agree at every live key (a nonzero word naming a TCB):
a write at a key that names no TCB writes nothing, while the model's point
update writes there anyway, but no queue member is such a key.  `Agrees o s`
is that agreement, and every write keeps it (`Agrees.setNx` and its siblings),
so an operation that reads only live keys after its first write keeps it whole.

Every operation works on the table alone and returns it, so a caller rebuilds
its state record once around the writes, and each word it returns (the walk's
answer, the queue's new word) is a scalar. -/

namespace SeLe4n.Kernel.WaitRing

open SeLe4n.Model

/-- The table key a link word names. -/
@[inline] def keyOf (k : Word) : SeLe4n.ObjId := ⟨k⟩

/-- A word of the TCB that `k` names, `0` when it names none. -/
@[inline] def tcbWordAt (o : ObjectStore) (f : TCB → UInt64) (k : Word) : Word :=
  match o[keyOf k]? with
  | some (.tcb x) => f x
  | _ => 0

/-- The priority of the TCB that `k` names, `0` when it names none. -/
@[inline] def prioAt (o : ObjectStore) (k : Word) : Nat :=
  match o[keyOf k]? with
  | some (.tcb x) => x.priority.val
  | _ => 0

/-- The table read as the model's state of the queue whose word is `h`. -/
noncomputable def view (o : ObjectStore) (h : Word) : St where
  nx := tcbWordAt o TCB.waitNextCode
  pv := tcbWordAt o TCB.waitPrevCode
  gn := tcbWordAt o TCB.runLeadNextCode
  gp := tcbWordAt o TCB.runLeadPrevCode
  prio := prioAt o
  head := h

/-- A nonzero word naming a TCB: what every queue member is. -/
def Live (o : ObjectStore) (k : Word) : Prop := k ≠ 0 ∧ ∃ x, o[keyOf k]? = some (.tcb x)

/-- A word that fits a 32-bit link code: every word a ring writes into a link
(WS-WQ WQ3.2), which stores it narrowed. -/
def Fits (v : Word) : Prop := v.toNat < 2 ^ 32

theorem fits_zero : Fits 0 := by unfold Fits; decide

/-- The check that a word fits a ring link, as the boot runs it. -/
@[inline] def fitsB (v : Word) : Bool := v < 4294967296

theorem fits_of_fitsB {v : Word} (h : fitsB v = true) : Fits v := by
  unfold fitsB at h; unfold Fits
  have := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true h)
  simpa using this

/-- A link read back fits: it was stored as a 32-bit code. -/
theorem tcbWordAt_fits (o : ObjectStore) {f : TCB → UInt64}
    (hf : ∀ x, (f x).toNat < 2 ^ 32) (y : Word) : Fits (tcbWordAt o f y) := by
  unfold Fits tcbWordAt
  split
  · exact hf _
  · decide

/-- Two tables read a thread field alike at `k` when each holds a thread there
exactly when the other does, with the field alike. -/
theorem tcbWordAt_congr {o o' : ObjectStore} {f : TCB → UInt64} (k : Word)
    (hF : ∀ t, o[keyOf k]? = some (.tcb t) → ∃ t', o'[keyOf k]? = some (.tcb t') ∧ f t' = f t)
    (hB : ∀ t', o'[keyOf k]? = some (.tcb t') → ∃ t, o[keyOf k]? = some (.tcb t)) :
    tcbWordAt o' f k = tcbWordAt o f k := by
  unfold tcbWordAt
  by_cases hT : ∃ t, o[keyOf k]? = some (.tcb t)
  · obtain ⟨t, h1⟩ := hT
    obtain ⟨t', h2, e⟩ := hF t h1
    rw [h1, h2]; exact e
  · have h1 : ∀ t, o[keyOf k]? ≠ some (.tcb t) := fun t e => hT ⟨t, e⟩
    have h2 : ∀ t', o'[keyOf k]? ≠ some (.tcb t') := fun t' e => by
      obtain ⟨t, e'⟩ := hB t' e; exact h1 t e'
    revert h1 h2
    cases o[keyOf k]? with
    | none =>
        cases o'[keyOf k]? with
        | none => intros; rfl
        | some b => cases b <;> intro _ h2 <;> first | exact absurd rfl (h2 _) | rfl
    | some a =>
        cases o'[keyOf k]? with
        | none => cases a <;> intro h1 _ <;> first | exact absurd rfl (h1 _) | rfl
        | some b => cases a <;> cases b <;> intro h1 h2 <;>
            first | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | rfl

/-- Two tables holding the same thread at a key read its priority alike. -/
theorem prioAt_congr {o o' : ObjectStore} (k : Word)
    (hA : ∀ t, o[keyOf k]? = some (.tcb t) ↔ o'[keyOf k]? = some (.tcb t)) :
    prioAt o' k = prioAt o k := by
  unfold prioAt
  by_cases hT : ∃ t, o[keyOf k]? = some (.tcb t)
  · obtain ⟨t, h1⟩ := hT
    rw [h1, (hA t).mp h1]
  · have h1 : ∀ t, o[keyOf k]? ≠ some (.tcb t) := fun t e => hT ⟨t, e⟩
    have h2 : ∀ t', o'[keyOf k]? ≠ some (.tcb t') := fun t' e => h1 t' ((hA t').mpr e)
    revert h1 h2
    cases o[keyOf k]? with
    | none =>
        cases o'[keyOf k]? with
        | none => intros; rfl
        | some b => cases b <;> intro _ h2 <;> first | exact absurd rfl (h2 _) | rfl
    | some a =>
        cases o'[keyOf k]? with
        | none => cases a <;> intro h1 _ <;> first | exact absurd rfl (h1 _) | rfl
        | some b => cases a <;> cases b <;> intro h1 h2 <;>
            first | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | rfl

/-- WS-WQ WQ3.3: **two tables holding the same threads read as the same
queue**: the model's view reads thread records alone. -/
theorem view_congr {o o' : ObjectStore}
    (hA : ∀ (k : SeLe4n.ObjId) (t : TCB), o[k]? = some (.tcb t) ↔ o'[k]? = some (.tcb t))
    (h : Word) : view o' h = view o h := by
  have hW : ∀ f : TCB → UInt64, tcbWordAt o' f = tcbWordAt o f := fun f => funext fun k =>
    tcbWordAt_congr k (fun t e => ⟨t, (hA _ t).mp e, rfl⟩) (fun t e => ⟨t, (hA _ t).mpr e⟩)
  have hP : prioAt o' = prioAt o := funext fun k => prioAt_congr k (fun t => hA _ t)
  simp only [view, hW, hP]

theorem waitPrevCode_lt (x : TCB) : x.waitPrevCode.toNat < 2 ^ 32 := by
  simpa [TCB.waitPrevCode] using x.waitPrevWord.toNat_lt
theorem waitNextCode_lt (x : TCB) : x.waitNextCode.toNat < 2 ^ 32 := by
  simpa [TCB.waitNextCode] using x.waitNextWord.toNat_lt
theorem runLeadPrevCode_lt (x : TCB) : x.runLeadPrevCode.toNat < 2 ^ 32 := by
  simpa [TCB.runLeadPrevCode] using x.runLeadPrevWord.toNat_lt
theorem runLeadNextCode_lt (x : TCB) : x.runLeadNextCode.toNat < 2 ^ 32 := by
  simpa [TCB.runLeadNextCode] using x.runLeadNextWord.toNat_lt

/-! ## One field written -/

/-- Rewrite the TCB that `k` names through `g`, in its slot; nothing for `0` or
for a key that names no TCB. -/
@[inline] def writeTcb (o : ObjectStore) (k : Word) (g : TCB → TCB) : ObjectStore :=
  if k = 0 then o
  else o.mapValueAt (keyOf k) fun
    | .tcb x => .tcb (g x)
    | obj => obj

@[inline] def setNx (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with waitNextWord := v.toUInt32 }
@[inline] def setPv (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with waitPrevWord := v.toUInt32 }
@[inline] def setGn (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with runLeadNextWord := v.toUInt32 }
@[inline] def setGp (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with runLeadPrevWord := v.toUInt32 }

theorem keyOf_beq (a b : Word) : (keyOf a == keyOf b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : keyOf a ≠ keyOf b := fun e => h (congrArg SeLe4n.ObjId.word e)
    simp [h, this]

theorem writeTcb_get (o : ObjectStore) (k : Word) (g : TCB → TCB) (y : Word) :
    (writeTcb o k g)[keyOf y]? =
      if k ≠ 0 ∧ k = y then
        (o[keyOf y]?).map (fun | .tcb x => .tcb (g x) | obj => obj)
      else o[keyOf y]? := by
  unfold writeTcb
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk, ObjectStore.getElem?_mapValueAt, keyOf_beq]
    by_cases e : k = y
    · subst e; simp [hk]
    · simp [hk, e]

/-- A write keeps which keys hold TCBs. -/
theorem live_writeTcb {o : ObjectStore} {k y : Word} {g : TCB → TCB} :
    Live (writeTcb o k g) y ↔ Live o y := by
  unfold Live
  rw [writeTcb_get]
  split
  · constructor
    · rintro ⟨h0, x, hx⟩
      refine ⟨h0, ?_⟩
      cases ho : o[keyOf y]? with
      | none => rw [ho] at hx; cases hx
      | some obj => cases obj <;> simp_all
    · rintro ⟨h0, x, hx⟩; exact ⟨h0, g x, by rw [hx]; rfl⟩
  · exact Iff.rfl

/-- A write reads back at a live key as the point update of the field it
writes, and leaves every field it does not write. -/
theorem tcbWordAt_writeTcb {o : ObjectStore} {k y : Word} {g : TCB → TCB}
    (f : TCB → UInt64) (hy : Live o y) :
    tcbWordAt (writeTcb o k g) f y =
      if y = k then (match o[keyOf y]? with | some (.tcb x) => f (g x) | _ => 0)
      else tcbWordAt o f y := by
  obtain ⟨hy0, x, hx⟩ := hy
  unfold tcbWordAt
  rw [writeTcb_get]
  by_cases e : y = k
  · subst e; rw [ite_eq_left ⟨hy0, rfl⟩, ite_eq_left rfl, hx]; rfl
  · rw [ite_eq_right (fun h => e h.2.symm), ite_eq_right e]

/-- A write leaves every field it does not write, at every key. -/
theorem tcbWordAt_writeTcb_of {o : ObjectStore} {k : Word} {g : TCB → TCB}
    {f : TCB → UInt64} (hf : ∀ x, f (g x) = f x) (y : Word) :
    tcbWordAt (writeTcb o k g) f y = tcbWordAt o f y := by
  unfold tcbWordAt
  rw [writeTcb_get]
  by_cases hc : k ≠ 0 ∧ k = y
  · rw [ite_eq_left hc]
    cases o[keyOf y]? with
    | none => rfl
    | some obj => cases obj <;> first | rfl | exact hf _
  · rw [ite_eq_right hc]

theorem prioAt_writeTcb {o : ObjectStore} {k : Word} {g : TCB → TCB}
    (hg : ∀ x, (g x).priority = x.priority) (y : Word) :
    prioAt (writeTcb o k g) y = prioAt o y := by
  unfold prioAt
  rw [writeTcb_get]
  by_cases hc : k ≠ 0 ∧ k = y
  · rw [ite_eq_left hc]
    cases o[keyOf y]? with
    | none => rfl
    | some obj => cases obj <;> first | rfl | simp [hg]
  · rw [ite_eq_right hc]

/-! ## Agreement at live keys -/

/-- The table and a model state read alike at every live key. -/
structure Agrees (o : ObjectStore) (s : St) : Prop where
  nx : ∀ y, Live o y → s.nx y = tcbWordAt o TCB.waitNextCode y
  pv : ∀ y, Live o y → s.pv y = tcbWordAt o TCB.waitPrevCode y
  gn : ∀ y, Live o y → s.gn y = tcbWordAt o TCB.runLeadNextCode y
  gp : ∀ y, Live o y → s.gp y = tcbWordAt o TCB.runLeadPrevCode y
  prio : ∀ y, Live o y → s.prio y = prioAt o y

theorem Agrees.view (o : ObjectStore) (h : Word) : Agrees o (view o h) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Agrees.setNx {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word)
    (hv : Fits v) :
    Agrees (WaitRing.setNx o k v) { s with nx := upd s.nx k v } := by
  have hl : ∀ y, Live (WaitRing.setNx o k v) y → Live o y := fun _ hy => live_writeTcb.mp hy
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hy' := hl y hy
    show upd s.nx k v y = _
    unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb _ hy']
    obtain ⟨_, x, hx⟩ := hy'
    by_cases e : y = k
    · subst e; rw [ite_eq_left rfl, hx, upd_same]; exact (TCB.waitWord_roundTrip hv).symm
    · rw [ite_eq_right e, upd_ne _ _ e, ha.nx y (hl y hy)]
  · unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb_of (f := TCB.waitPrevCode) (by intro _; rfl)]; exact ha.pv y (hl y hy)
  · unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadNextCode) (by intro _; rfl)]; exact ha.gn y (hl y hy)
  · unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadPrevCode) (by intro _; rfl)]; exact ha.gp y (hl y hy)
  · unfold WaitRing.setNx
    rw [prioAt_writeTcb (by intro _; rfl) y]; exact ha.prio y (hl y hy)

theorem Agrees.setPv {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word)
    (hv : Fits v) :
    Agrees (WaitRing.setPv o k v) { s with pv := upd s.pv k v } := by
  have hl : ∀ y, Live (WaitRing.setPv o k v) y → Live o y := fun _ hy => live_writeTcb.mp hy
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · unfold WaitRing.setPv
    rw [tcbWordAt_writeTcb_of (f := TCB.waitNextCode) (by intro _; rfl)]; exact ha.nx y (hl y hy)
  · have hy' := hl y hy
    show upd s.pv k v y = _
    unfold WaitRing.setPv
    rw [tcbWordAt_writeTcb _ hy']
    obtain ⟨_, x, hx⟩ := hy'
    by_cases e : y = k
    · subst e; rw [ite_eq_left rfl, hx, upd_same]; exact (TCB.waitWord_roundTrip hv).symm
    · rw [ite_eq_right e, upd_ne _ _ e, ha.pv y (hl y hy)]
  · unfold WaitRing.setPv
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadNextCode) (by intro _; rfl)]; exact ha.gn y (hl y hy)
  · unfold WaitRing.setPv
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadPrevCode) (by intro _; rfl)]; exact ha.gp y (hl y hy)
  · unfold WaitRing.setPv
    rw [prioAt_writeTcb (by intro _; rfl) y]; exact ha.prio y (hl y hy)

theorem Agrees.setGn {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word)
    (hv : Fits v) :
    Agrees (WaitRing.setGn o k v) { s with gn := upd s.gn k v } := by
  have hl : ∀ y, Live (WaitRing.setGn o k v) y → Live o y := fun _ hy => live_writeTcb.mp hy
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · unfold WaitRing.setGn
    rw [tcbWordAt_writeTcb_of (f := TCB.waitNextCode) (by intro _; rfl)]; exact ha.nx y (hl y hy)
  · unfold WaitRing.setGn
    rw [tcbWordAt_writeTcb_of (f := TCB.waitPrevCode) (by intro _; rfl)]; exact ha.pv y (hl y hy)
  · have hy' := hl y hy
    show upd s.gn k v y = _
    unfold WaitRing.setGn
    rw [tcbWordAt_writeTcb _ hy']
    obtain ⟨_, x, hx⟩ := hy'
    by_cases e : y = k
    · subst e; rw [ite_eq_left rfl, hx, upd_same]; exact (TCB.waitWord_roundTrip hv).symm
    · rw [ite_eq_right e, upd_ne _ _ e, ha.gn y (hl y hy)]
  · unfold WaitRing.setGn
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadPrevCode) (by intro _; rfl)]; exact ha.gp y (hl y hy)
  · unfold WaitRing.setGn
    rw [prioAt_writeTcb (by intro _; rfl) y]; exact ha.prio y (hl y hy)

theorem Agrees.setGp {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word)
    (hv : Fits v) :
    Agrees (WaitRing.setGp o k v) { s with gp := upd s.gp k v } := by
  have hl : ∀ y, Live (WaitRing.setGp o k v) y → Live o y := fun _ hy => live_writeTcb.mp hy
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · unfold WaitRing.setGp
    rw [tcbWordAt_writeTcb_of (f := TCB.waitNextCode) (by intro _; rfl)]; exact ha.nx y (hl y hy)
  · unfold WaitRing.setGp
    rw [tcbWordAt_writeTcb_of (f := TCB.waitPrevCode) (by intro _; rfl)]; exact ha.pv y (hl y hy)
  · unfold WaitRing.setGp
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadNextCode) (by intro _; rfl)]; exact ha.gn y (hl y hy)
  · have hy' := hl y hy
    show upd s.gp k v y = _
    unfold WaitRing.setGp
    rw [tcbWordAt_writeTcb _ hy']
    obtain ⟨_, x, hx⟩ := hy'
    by_cases e : y = k
    · subst e; rw [ite_eq_left rfl, hx, upd_same]; exact (TCB.waitWord_roundTrip hv).symm
    · rw [ite_eq_right e, upd_ne _ _ e, ha.gp y (hl y hy)]
  · unfold WaitRing.setGp
    rw [prioAt_writeTcb (by intro _; rfl) y]; exact ha.prio y (hl y hy)

theorem Agrees.withHead {o : ObjectStore} {s : St} (ha : Agrees o s) (h : Word) :
    Agrees o { s with head := h } := ⟨ha.nx, ha.pv, ha.gn, ha.gp, ha.prio⟩

theorem live_setNx {o : ObjectStore} {k v y : Word} : Live (setNx o k v) y ↔ Live o y := live_writeTcb
theorem live_setPv {o : ObjectStore} {k v y : Word} : Live (setPv o k v) y ↔ Live o y := live_writeTcb
theorem live_setGn {o : ObjectStore} {k v y : Word} : Live (setGn o k v) y ↔ Live o y := live_writeTcb
theorem live_setGp {o : ObjectStore} {k v y : Word} : Live (setGp o k v) y ↔ Live o y := live_writeTcb

/-! ## Splices -/

/-- `spliceMain`: `t` goes in the ring of waiters just before `b`. -/
@[inline] def spliceMainO (o : ObjectStore) (t b : Word) : ObjectStore :=
  let p := tcbWordAt o TCB.waitPrevCode b
  setPv (setPv (setNx (setNx o p t) t b) b t) t p

/-- `spliceLeader`: `t` goes in the ring of run leaders just before `b`. -/
@[inline] def spliceLeaderO (o : ObjectStore) (t b : Word) : ObjectStore :=
  let g := tcbWordAt o TCB.runLeadPrevCode b
  setGp (setGp (setGn (setGn o g t) t b) b t) t g

theorem live_spliceMainO {o : ObjectStore} {t b y : Word} :
    Live (spliceMainO o t b) y ↔ Live o y := by
  simp only [spliceMainO, live_setNx, live_setPv]

theorem live_spliceLeaderO {o : ObjectStore} {t b y : Word} :
    Live (spliceLeaderO o t b) y ↔ Live o y := by
  simp only [spliceLeaderO, live_setGn, live_setGp]

theorem Agrees.spliceMain {o : ObjectStore} {s : St} (ha : Agrees o s) {b : Word}
    (hb : Live o b) (hbF : Fits b) {t : Word} (ht : Fits t) :
    Agrees (spliceMainO o t b) (WaitRing.spliceMain s t b) := by
  unfold spliceMainO WaitRing.spliceMain
  rw [ha.pv b hb]
  exact (((ha.setNx _ t ht).setNx t b hbF).setPv b t ht).setPv t _
    (tcbWordAt_fits o waitPrevCode_lt b)

theorem Agrees.spliceLeader {o : ObjectStore} {s : St} (ha : Agrees o s) {b : Word}
    (hb : Live o b) (hbF : Fits b) {t : Word} (ht : Fits t) :
    Agrees (spliceLeaderO o t b) (WaitRing.spliceLeader s t b) := by
  unfold spliceLeaderO WaitRing.spliceLeader
  rw [ha.gp b hb]
  exact (((ha.setGn _ t ht).setGn t b hbF).setGp b t ht).setGp t _
    (tcbWordAt_fits o runLeadPrevCode_lt b)

/-! ## Insert -/

/-- The walk over the run leaders as the table holds them: the first leader
below priority `p`, `0` when the walk comes back round to `start` first or
meets a leader with no successor. -/
noncomputable def walkO (o : ObjectStore) (p : Nat) (start : Word) : Nat → Word → Word
  | 0, _ => 0
  | fuel + 1, cur =>
      if prioAt o cur < p then cur
      else if tcbWordAt o TCB.runLeadNextCode cur = start ∨
          tcbWordAt o TCB.runLeadNextCode cur = 0 then 0
      else walkO o p start fuel (tcbWordAt o TCB.runLeadNextCode cur)

theorem walkO_eq (o : ObjectStore) (h : Word) (p : Nat) (start : Word) :
    ∀ (fuel : Nat) (cur : Word),
      walkO o p start fuel cur = (walk (view o h).gn (view o h).prio p start fuel cur).getD 0
  | 0, _ => rfl
  | fuel + 1, cur => by
      unfold walkO walk
      show _ = (if prioAt o cur < p then _ else _ : Option Word).getD 0
      split
      · rfl
      · show _ = (if tcbWordAt o TCB.runLeadNextCode cur = start ∨
            tcbWordAt o TCB.runLeadNextCode cur = 0 then _ else _ : Option Word).getD 0
        split
        · rfl
        · exact walkO_eq o h p start fuel _

/-- The compiled walk: `walkO` with its turns counted down in a word, so no turn
makes Nat arithmetic (`walkOCode_eq`). -/
def walkOCode (o : ObjectStore) (p : Nat) (start : Word) (fuel : UInt64) (cur : Word) : Word :=
  if h : fuel = 0 then 0
  else if prioAt o cur < p then cur
  else if tcbWordAt o TCB.runLeadNextCode cur = start ∨
      tcbWordAt o TCB.runLeadNextCode cur = 0 then 0
  else walkOCode o p start (fuel - 1) (tcbWordAt o TCB.runLeadNextCode cur)
  termination_by fuel.toNat
  decreasing_by
    have h0 : fuel.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
    have h1 : (1 : UInt64) ≤ fuel := by
      rw [UInt64.le_iff_toNat_le]; simp only [UInt64.toNat_one]; omega
    rw [UInt64.toNat_sub_of_le _ _ h1]; simp only [UInt64.toNat_one]; omega

/-- The word-counted walk is the walk, turn for turn. -/
theorem walkOCode_eq (o : ObjectStore) (p : Nat) (start : Word) :
    ∀ (n : Nat) (fuel : UInt64) (cur : Word), fuel.toNat = n →
      walkOCode o p start fuel cur = walkO o p start n cur
  | 0, fuel, cur, hf => by
      have : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hf)
      subst this; unfold walkOCode; rfl
  | n + 1, fuel, cur, hf => by
      have h0 : fuel ≠ 0 := fun e => by subst e; simp at hf
      rw [walkOCode, dite_eq_right h0]
      unfold walkO
      split
      · rfl
      · split
        · rfl
        · refine walkOCode_eq o p start n _ _ ?_
          have h1 : (1 : UInt64) ≤ fuel := by
            rw [UInt64.le_iff_toNat_le]; simp; omega
          rw [UInt64.toNat_sub_of_le _ _ h1]; simp; omega

/-- Where `t` joins the queue whose first waiter is `h`: before the first run
leader below its priority, or at the back (`0`). -/
noncomputable def insertPoint (o : ObjectStore) (h t : Word) : Word :=
  walkO o (prioAt o t) h maxPrio h

/-- The walk stops at `0` or at a thread it reached from a fitting start
through stored links, so its answer fits when the start does. -/
theorem walkO_fits (o : ObjectStore) (p : Nat) (start : Word) :
    ∀ (fuel : Nat) (cur : Word), Fits cur → Fits (walkO o p start fuel cur)
  | 0, _, _ => fits_zero
  | fuel + 1, cur, hc => by
      unfold walkO
      split
      · exact hc
      · split
        · exact fits_zero
        · exact walkO_fits o p start fuel _ (tcbWordAt_fits o runLeadNextCode_lt _)

/-- The insertion point fits when the first waiter does. -/
theorem insertPoint_fits (o : ObjectStore) {h : Word} (t : Word) (hh : Fits h) :
    Fits (insertPoint o h t) :=
  walkO_fits o _ h _ h hh

/-- The insertion point as compiled: the walk with a word counter. -/
def insertPointCode (o : ObjectStore) (h t : Word) : Word :=
  walkOCode o (prioAt o t) h 256 h

/-- The compiled insertion point is the insertion point (`walkOCode_eq`). -/
@[csimp] theorem insertPoint_eq_code : @insertPoint = @insertPointCode := by
  funext o h t
  exact (walkOCode_eq o _ h maxPrio 256 h rfl).symm

/-- The link writes of `t` joining the queue whose first waiter is `h`, before
`b` (`insertPoint`), or at the back when `b` is `0`. -/
def insertLinks (o : ObjectStore) (h t b : Word) : ObjectStore :=
  if h = 0 then setGp (setGn (setPv (setNx o t t) t t) t t) t t
  else if b ≠ 0 then
    if b = h then spliceLeaderO (spliceMainO o t b) t b
    else if prioAt o (tcbWordAt o TCB.waitPrevCode b) = prioAt o t then spliceMainO o t b
    else spliceLeaderO (spliceMainO o t b) t b
  else if prioAt o (tcbWordAt o TCB.waitPrevCode h) = prioAt o t then spliceMainO o t h
  else spliceLeaderO (spliceMainO o t h) t h

/-- `t` joining the queue whose first waiter is `h` by priority: the walk and the
splice over the store alone.  Out of line, so a caller that rebuilds the state
record around it makes no branchy read between taking the record apart and
rebuilding it (which would copy the record), and the store it is handed is its
only reference when the splice writes it. -/
@[noinline] def insertByPriority (o : ObjectStore) (h t : Word) : ObjectStore :=
  insertLinks o h t (insertPoint o h t)

/-- The queue's word once `t` joins it before `b`: `t` leads an empty queue and
a queue it joins at the front. -/
@[inline] def insertHead (h t b : Word) : Word := if h = 0 ∨ b = h then t else h

theorem live_insertLinks {o : ObjectStore} {h t b y : Word} :
    Live (insertLinks o h t b) y ↔ Live o y := by
  unfold insertLinks
  repeat' split
  all_goals simp only [live_setNx, live_setPv, live_setGn, live_setGp, live_spliceMainO,
    live_spliceLeaderO]

theorem Agrees.insert {o : ObjectStore} {h : Word} {q : List Word} (hi : Inv (WaitRing.view o h) q)
    (hq : ∀ x ∈ q, Live o x) (hqF : ∀ x ∈ q, Fits x) {t : Word} (ht : Fits t) :
    Agrees (insertLinks o h t (insertPoint o h t)) (WaitRing.insert (WaitRing.view o h) t) ∧
      (WaitRing.insert (WaitRing.view o h) t).head = insertHead h t (insertPoint o h t) := by
  have hv := Agrees.view o h
  have hh : h = q.headD 0 := hi.head
  unfold WaitRing.insert insertLinks insertHead
  by_cases h0 : h = 0
  · have : (WaitRing.view o h).head = 0 := h0
    rw [this, ite_eq_left rfl, ite_eq_left h0, ite_eq_left (Or.inl h0)]
    exact ⟨((((hv.setNx t t ht).setPv t t ht).setGn t t ht).setGp t t ht).withHead t, rfl⟩
  have hvh : (WaitRing.view o h).head = h := rfl
  rw [hvh, ite_eq_right h0, ite_eq_right h0]
  have hqne : q ≠ [] := by
    intro e; subst e; exact h0 hh
  have hhq : h ∈ q := by
    cases q with
    | nil => exact absurd rfl hqne
    | cons a r => simp [hh]
  have hhl : Live o h := hq h hhq
  have hw := walk_eq_find hi hqne ((WaitRing.view o h).prio t)
  rw [hvh] at hw
  have hP : insertPoint o h t =
      (walk (WaitRing.view o h).gn (WaitRing.view o h).prio ((WaitRing.view o h).prio t) h
        maxPrio h).getD 0 :=
    walkO_eq o h _ h maxPrio h
  generalize hb : walk (WaitRing.view o h).gn (WaitRing.view o h).prio
    ((WaitRing.view o h).prio t) h maxPrio h = r at hw hP ⊢
  cases r with
  | some b =>
      have hbq : b ∈ q := List.mem_of_find?_eq_some hw.symm
      have hbl := hq b hbq
      have hb0 : b ≠ 0 := hbl.1
      simp only [Option.getD_some] at hP
      rw [hP]
      simp only [ne_eq, hb0, not_false_eq_true, ite_true]
      have hml : Live (spliceMainO o t b) b := live_spliceMainO.mpr hbl
      by_cases hbh : b = h
      · subst hbh
        simp only [ite_true, or_true]
        exact ⟨((hv.spliceMain hbl (hqF _ hbq) ht).spliceLeader hml (hqF _ hbq) ht).withHead t,
          trivial⟩
      · simp only [hbh, ite_false, h0, or_self]
        show Agrees (if prioAt o (tcbWordAt o TCB.waitPrevCode b) = prioAt o t then _ else _)
          (if prioAt o (tcbWordAt o TCB.waitPrevCode b) = prioAt o t then _ else _) ∧ _
        split
        · exact ⟨hv.spliceMain hbl (hqF _ hbq) ht, by split <;> rfl⟩
        · exact ⟨(hv.spliceMain hbl (hqF _ hbq) ht).spliceLeader hml (hqF _ hbq) ht,
            by split <;> rfl⟩
  | none =>
      simp only [Option.getD_none] at hP
      have hml : Live (spliceMainO o t h) h := live_spliceMainO.mpr hhl
      have h0' : ¬ (0 : Word) = h := fun e => h0 e.symm
      rw [hP]
      simp only [ne_eq, not_true_eq_false, ite_false, h0, h0', or_self]
      show Agrees (if prioAt o (tcbWordAt o TCB.waitPrevCode h) = prioAt o t then _ else _)
        (if prioAt o (tcbWordAt o TCB.waitPrevCode h) = prioAt o t then _ else _) ∧ _
      split
      · exact ⟨hv.spliceMain hhl (hqF _ hhq) ht, by split <;> rfl⟩
      · exact ⟨(hv.spliceMain hhl (hqF _ hhq) ht).spliceLeader hml (hqF _ hhq) ht,
          by split <;> rfl⟩

/-! ## Remove -/

/-- `removeLeader`: `t` leaves the ring of run leaders. -/
@[inline] def removeLeaderO (o : ObjectStore) (t : Word) : ObjectStore :=
  let g := tcbWordAt o TCB.runLeadPrevCode t
  let n := tcbWordAt o TCB.runLeadNextCode t
  setGp (setGn o g n) n g

/-- `n` takes `t`'s place in the ring of run leaders: `t`'s predecessor and
successor there (or `n` itself, when `t` leads alone) become `n`'s.  The model's
`removeLeader (spliceLeader s n t) t` (`removeLeader_spliceLeader_eq`), written
so that every word it stores is a link the store already holds: it never
stores `t`'s own word, so a 32-bit link reads back what was written without
any bound on `t` (WS-WQ WQ3.2). -/
@[inline] def replaceLeaderO (o : ObjectStore) (t n : Word) : ObjectStore :=
  let g := tcbWordAt o TCB.runLeadPrevCode t
  let m := if g = t then n else tcbWordAt o TCB.runLeadNextCode t
  setGp (setGp (setGp (setGn (setGn o g n) n m) t n) n g) m n

/-- `leaderFix`: when `t` leads its run, its successor in the run takes over or
the run ends. -/
def leaderFixO (o : ObjectStore) (h t : Word) : ObjectStore :=
  let n := tcbWordAt o TCB.waitNextCode t
  if t = h ∨ prioAt o (tcbWordAt o TCB.waitPrevCode t) ≠ prioAt o t then
    if n ≠ h ∧ prioAt o n = prioAt o t then replaceLeaderO o t n
    else removeLeaderO o t
  else o

/-- `removeLink`: `t` leaves the ring of waiters. -/
@[inline] def removeLinkO (o : ObjectStore) (t : Word) : ObjectStore :=
  let p := tcbWordAt o TCB.waitPrevCode t
  let n := tcbWordAt o TCB.waitNextCode t
  setPv (setNx o p n) n p

/-- The link writes that take `t` out of the ring whose first waiter is `h`,
from anywhere in it, in constant time.  The last waiter leaving writes nothing
here: the queue's word goes to `0` (`removeHead`). -/
def spliceOutO (o : ObjectStore) (h t : Word) : ObjectStore :=
  if tcbWordAt o TCB.waitNextCode t = t then o else removeLinkO (leaderFixO o h t) t

/-- `t`'s own four links go to `0`, in one write of its record: a thread on no
queue names no neighbour, in either ring. -/
@[inline] def clearOwnO (o : ObjectStore) (t : Word) : ObjectStore :=
  writeTcb o t fun x =>
    { x with waitNextWord := 0, waitPrevWord := 0, runLeadNextWord := 0, runLeadPrevWord := 0 }

/-- The link writes of `t` leaving the queue whose first waiter is `h`, from
anywhere in it, in constant time: its neighbours close the gap
(`spliceOutO`) and `t`'s own four links go to `0`, so a thread on no queue holds
no link, as seL4's `tcbQueueRemove` leaves it. -/
def removeLinks (o : ObjectStore) (h t : Word) : ObjectStore :=
  clearOwnO (spliceOutO o h t) t

/-- The queue's word once `t` leaves it.  An empty queue (`h = 0`) stays empty,
whatever `t` names: a queue word never moves off `0` but by an insertion.  Only
the first waiter leaving moves the word: to its successor, or to `0` when it
waited alone.  Any other thread leaving leaves the word as it was, whatever its
links say, so a removal from one queue never writes another queue's word. -/
@[inline] def removeHead (o : ObjectStore) (h t : Word) : Word :=
  let n := tcbWordAt o TCB.waitNextCode t
  if h = 0 then 0 else if t = h then (if n = t then 0 else n) else h

/-- The first waiter after the first waiter's own removal fits: `0` or a
link read back. -/
theorem removeHead_self_fits (o : ObjectStore) (h : Word) : Fits (removeHead o h h) := by
  have hn := tcbWordAt_fits o waitNextCode_lt h
  unfold removeHead
  dsimp only
  split
  · exact fits_zero
  · simp only [↓reduceIte]
    split
    · exact fits_zero
    · exact hn

/-- The first waiter after a removal fits when the old one does. -/
theorem removeHead_fits (o : ObjectStore) {h : Word} (t : Word) (hh : Fits h) :
    Fits (removeHead o h t) := by
  have hn := tcbWordAt_fits o waitNextCode_lt t
  unfold removeHead
  dsimp only
  split
  · exact fits_zero
  · split
    · split
      · exact fits_zero
      · exact hn
    · exact hh

theorem live_removeLeaderO {o : ObjectStore} {t y : Word} :
    Live (removeLeaderO o t) y ↔ Live o y := by
  simp only [removeLeaderO, live_setGn, live_setGp]

theorem live_leaderFixO {o : ObjectStore} {h t y : Word} :
    Live (leaderFixO o h t) y ↔ Live o y := by
  unfold leaderFixO
  split
  · dsimp only
    split
    · simp only [replaceLeaderO, live_setGn, live_setGp]
    · exact live_removeLeaderO
  · exact Iff.rfl

theorem live_spliceOutO {o : ObjectStore} {h t y : Word} :
    Live (spliceOutO o h t) y ↔ Live o y := by
  unfold spliceOutO removeLinkO
  split
  · exact Iff.rfl
  · simp only [live_setNx, live_setPv, live_leaderFixO]

theorem live_removeLinks {o : ObjectStore} {h t y : Word} :
    Live (removeLinks o h t) y ↔ Live o y := by
  simp only [removeLinks, clearOwnO, live_writeTcb, live_spliceOutO]

/-- Clearing `t`'s links leaves every other key as it was. -/
theorem clearOwnO_get_ne (o : ObjectStore) {t y : Word} (hy : y ≠ t) :
    (clearOwnO o t)[keyOf y]? = o[keyOf y]? := by
  have e : ¬ (t ≠ 0 ∧ t = y) := fun h => hy h.2.symm
  simp only [clearOwnO, writeTcb_get, e, ite_false]

/-- Clearing `t`'s links leaves them `0`. -/
theorem clearOwnO_links (o : ObjectStore) {t : Word} (ht : t ≠ 0) {x : TCB}
    (hx : (clearOwnO o t)[keyOf t]? = some (.tcb x)) :
    x.waitNextCode = 0 ∧ x.waitPrevCode = 0 ∧ x.runLeadNextCode = 0 ∧ x.runLeadPrevCode = 0 := by
  have e : t ≠ 0 ∧ t = t := ⟨ht, rfl⟩
  rw [clearOwnO, writeTcb_get, ite_eq_left e] at hx
  cases h : o[keyOf t]? with
  | none => rw [h] at hx; cases hx
  | some obj =>
    rw [h] at hx
    cases obj <;> simp at hx
    subst hx; exact ⟨rfl, rfl, rfl, rfl⟩

theorem Agrees.removeLeader {o : ObjectStore} {s : St} (ha : Agrees o s) {t : Word}
    (ht : Live o t) : Agrees (removeLeaderO o t) (WaitRing.removeLeader s t) := by
  unfold removeLeaderO WaitRing.removeLeader
  rw [ha.gp t ht, ha.gn t ht]
  exact (ha.setGn _ _ (tcbWordAt_fits o runLeadNextCode_lt t)).setGp _ _
    (tcbWordAt_fits o runLeadPrevCode_lt t)

theorem Agrees.removeLink {o : ObjectStore} {s : St} (ha : Agrees o s) {t : Word}
    (ht : Live o t) : Agrees (removeLinkO o t) (WaitRing.removeLink s t) := by
  unfold removeLinkO WaitRing.removeLink
  rw [ha.pv t ht, ha.nx t ht]
  exact (ha.setNx _ _ (tcbWordAt_fits o waitNextCode_lt t)).setPv _ _
    (tcbWordAt_fits o waitPrevCode_lt t)

/-- The model's leader handover, written as one splice and one removal. -/
theorem removeLeader_spliceLeader_eq (s : St) {t n : Word} (hnt : n ≠ t) :
    removeLeader (spliceLeader s n t) t =
      let g := s.gp t
      let m := if g = t then n else s.gn t
      { s with gn := upd (upd s.gn g n) n m, gp := upd (upd (upd s.gp t n) n g) m n } := by
  have h1 : upd (upd s.gp t n) n (s.gp t) t = n := by
    rw [upd_ne _ _ (Ne.symm hnt), upd_same]
  have h2 : upd (upd s.gn (s.gp t) n) n t t = if s.gp t = t then n else s.gn t := by
    rw [upd_ne _ _ (Ne.symm hnt)]
    by_cases e : s.gp t = t
    · rw [ite_eq_left e]; unfold upd; rw [ite_eq_left e.symm]
    · rw [ite_eq_right e, upd_ne _ _ (Ne.symm e)]
  simp only [removeLeader, spliceLeader, h1, h2]
  congr 1
  funext x; simp only [upd]; split <;> rfl

theorem Agrees.replaceLeader {o : ObjectStore} {s : St} (ha : Agrees o s) {t n : Word}
    (ht : Live o t) (hnt : n ≠ t) (hnF : Fits n) :
    Agrees (replaceLeaderO o t n) (WaitRing.removeLeader (WaitRing.spliceLeader s n t) t) := by
  rw [removeLeader_spliceLeader_eq s hnt]
  unfold replaceLeaderO
  dsimp only
  rw [ha.gp t ht, ha.gn t ht]
  have hmF : Fits (if tcbWordAt o TCB.runLeadPrevCode t = t then n
      else tcbWordAt o TCB.runLeadNextCode t) := by
    split
    · exact hnF
    · exact tcbWordAt_fits o runLeadNextCode_lt t
  exact ((((ha.setGn _ _ hnF).setGn _ _ hmF).setGp _ _ hnF).setGp _ _
    (tcbWordAt_fits o runLeadPrevCode_lt t)).setGp _ _ hnF

/-- The table's removal agrees with the model's, and so does the queue's word,
once a thread that waits alone is known to be the first waiter (`hs`), which
the queue's invariant says. -/
theorem Agrees.remove {o : ObjectStore} {h t : Word} (ht : Live o t) :
    Agrees (spliceOutO o h t) (WaitRing.remove (WaitRing.view o h) t) ∧
      ((tcbWordAt o TCB.waitNextCode t = t → h ≠ 0 → t = h) →
        (WaitRing.remove (WaitRing.view o h) t).head = removeHead o h t) := by
  have hv := Agrees.view o h
  unfold WaitRing.remove spliceOutO removeHead
  show Agrees (if tcbWordAt o TCB.waitNextCode t = t then _ else _)
    (if tcbWordAt o TCB.waitNextCode t = t then _ else _) ∧ _
  by_cases hn : tcbWordAt o TCB.waitNextCode t = t
  · have hn' : (WaitRing.view o h).nx t = t := hn
    simp only [hn, hn', ite_true]
    refine ⟨hv.withHead 0, fun hs => ?_⟩
    by_cases h0 : h = 0
    · simp [h0]
    · simp [h0, hs trivial h0]
  · have hn' : ¬ (WaitRing.view o h).nx t = t := hn
    simp only [hn, hn', ite_false]
    have hhead : (if t = (WaitRing.view o h).head then (WaitRing.view o h).nx t
        else (WaitRing.view o h).head) =
        if h = 0 then 0 else if t = h then tcbWordAt o TCB.waitNextCode t else h := by
      by_cases h0 : h = 0
      · have : t ≠ h := fun e => ht.1 (e.trans h0)
        show (if t = h then _ else h) = _
        rw [ite_eq_right this, ite_eq_left h0, h0]
      · simp only [h0, ite_false]; rfl
    refine ⟨?_, fun _ => hhead⟩
    refine Agrees.withHead ?_ _
    have hfix : Agrees (leaderFixO o h t) (WaitRing.leaderFix (WaitRing.view o h) t) := by
      unfold leaderFixO WaitRing.leaderFix
      show Agrees (if t = h ∨ prioAt o (tcbWordAt o TCB.waitPrevCode t) ≠ prioAt o t then _ else _)
        (if t = h ∨ prioAt o (tcbWordAt o TCB.waitPrevCode t) ≠ prioAt o t then _ else _)
      split
      · show Agrees (if tcbWordAt o TCB.waitNextCode t ≠ h ∧
            prioAt o (tcbWordAt o TCB.waitNextCode t) = prioAt o t then _ else _)
          (if tcbWordAt o TCB.waitNextCode t ≠ h ∧
            prioAt o (tcbWordAt o TCB.waitNextCode t) = prioAt o t then _ else _)
        split
        · exact hv.replaceLeader ht hn (tcbWordAt_fits o waitNextCode_lt t)
        · exact hv.removeLeader ht
      · exact hv
    have hlf : Live (leaderFixO o h t) t := live_leaderFixO.mpr ht
    exact hfix.removeLink hlf

/-! ## The invariant in the table -/

/-- A model state that agrees with the table at the members of `q` and at
nothing else carries the table's queue: the table read as the model is then the
model state itself at every key the invariant reads. -/
theorem Inv.ofAgrees {o : ObjectStore} {s : St} {h : Word} {q : List Word} (hi : Inv s q)
    (ha : Agrees o s) (hh : s.head = h) (hq : ∀ x ∈ q, Live o x) : Inv (view o h) q :=
  hi.frame hh.symm (fun x hx => (ha.nx x (hq x hx)).symm) (fun x hx => (ha.pv x (hq x hx)).symm)
    (fun x hx => (ha.prio x (hq x hx)).symm)
    (fun x hx => (ha.gn x (hq x ((leaders_sublist _).subset hx))).symm)
    (fun x hx => (ha.gp x (hq x ((leaders_sublist _).subset hx))).symm)

/-- The queue's invariant reads the table only at the queue's members, so a
table that agrees with `o` there carries the same queue. -/
theorem Inv.view_congr {o o' : ObjectStore} {h : Word} {q : List Word} (hi : Inv (view o h) q)
    (hq : ∀ x ∈ q, o'[keyOf x]? = o[keyOf x]?) : Inv (view o' h) q :=
  hi.frame rfl (fun x hx => by simp only [view, tcbWordAt, hq x hx])
    (fun x hx => by simp only [view, tcbWordAt, hq x hx])
    (fun x hx => by simp only [view, prioAt, hq x hx])
    (fun x hx => by simp only [view, tcbWordAt, hq x ((leaders_sublist _).subset hx)])
    (fun x hx => by simp only [view, tcbWordAt, hq x ((leaders_sublist _).subset hx)])

/-- Two TCBs that agree on everything a ring reads of a member: its four
wait-queue links and its priority. -/
def SameRingFields (t' t : TCB) : Prop :=
  t'.waitNextCode = t.waitNextCode ∧ t'.waitPrevCode = t.waitPrevCode ∧
  t'.runLeadNextCode = t.runLeadNextCode ∧ t'.runLeadPrevCode = t.runLeadPrevCode ∧
  t'.priority = t.priority

/-- Two TCBs with the same four links and the same priority. -/
theorem SameRingFields.of_ringLinks {t' t : TCB} (h : t'.ringLinks = t.ringLinks)
    (hp : t'.priority = t.priority) : SameRingFields t' t := by
  simp only [TCB.ringLinks, Prod.mk.injEq] at h
  exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1, hp⟩

/-- A table whose member TCBs keep their ring fields carries the same queue. -/
theorem Inv.view_ringFields {o o' : ObjectStore} {h : Word} {q : List Word}
    (hi : Inv (view o h) q) (hl : ∀ x ∈ q, Live o x)
    (hq : ∀ x ∈ q, ∀ t, o[keyOf x]? = some (.tcb t) →
      ∃ t', o'[keyOf x]? = some (.tcb t') ∧ SameRingFields t' t) : Inv (view o' h) q := by
  have key : ∀ x ∈ q, ∃ t t', o[keyOf x]? = some (.tcb t) ∧ o'[keyOf x]? = some (.tcb t') ∧
      SameRingFields t' t := by
    intro x hx
    obtain ⟨t, ht⟩ := (hl x hx).2
    obtain ⟨t', ht', hs⟩ := hq x hx t ht
    exact ⟨t, t', ht, ht', hs⟩
  have hmem : ∀ x ∈ leaders (view o h).prio q, x ∈ q := fun x hx => (leaders_sublist _).subset hx
  refine hi.frame rfl (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_)
  · obtain ⟨t, t', ht, ht', hs⟩ := key x hx
    simp only [view, tcbWordAt, ht, ht', hs.1]
  · obtain ⟨t, t', ht, ht', hs⟩ := key x hx
    simp only [view, tcbWordAt, ht, ht', hs.2.1]
  · obtain ⟨t, t', ht, ht', hs⟩ := key x hx
    simp only [view, prioAt, ht, ht', hs.2.2.2.2]
  · obtain ⟨t, t', ht, ht', hs⟩ := key x (hmem x hx)
    simp only [view, tcbWordAt, ht, ht', hs.2.2.1]
  · obtain ⟨t, t', ht, ht', hs⟩ := key x (hmem x hx)
    simp only [view, tcbWordAt, ht, ht', hs.2.2.2.1]

/-- WS-WQ WQ3.3: an IPC state in which a thread waits on a ring (a notification
wait, an endpoint send, call or receive).  Only such a thread's wait pair is a
ring's: the run queue holds the pair of every other thread it links. -/
def OnRing : ThreadIpcState → Prop
  | .blockedOnNotification _ | .blockedOnSend _ | .blockedOnReceive _ | .blockedOnCall _ => True
  | _ => False

/-- A ready thread waits on no ring. -/
theorem not_onRing_ready : ¬ OnRing .ready := id

/-- WS-WQ WQ3.3: **one TCB replaced by another keeping what the rings read of
it**: the run-leader pair and the priority, which no run-queue write touches,
and, while the thread waits on a ring, its IPC state and its wait pair.  The
wait pair of a thread on no ring is the run queue's, so it may move. -/
def RingFieldsKept (t' t : TCB) : Prop :=
  t'.runLeadNextCode = t.runLeadNextCode ∧ t'.runLeadPrevCode = t.runLeadPrevCode ∧
  t'.priority = t.priority ∧
  (OnRing t.ipcState → t'.ipcState = t.ipcState ∧ t'.waitNextCode = t.waitNextCode ∧
    t'.waitPrevCode = t.waitPrevCode)

theorem RingFieldsKept.refl (t : TCB) : RingFieldsKept t t :=
  ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem RingFieldsKept.trans {t1 t2 t3 : TCB} (h₂ : RingFieldsKept t3 t2)
    (h₁ : RingFieldsKept t2 t1) : RingFieldsKept t3 t1 :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, fun hr =>
    let ⟨hI, hN, hP⟩ := h₁.2.2.2 hr
    let ⟨hI', hN', hP'⟩ := h₂.2.2.2 (hI ▸ hr)
    ⟨hI'.trans hI, hN'.trans hN, hP'.trans hP⟩⟩

/-- A write keeping the ring fields and, on a ring, the IPC state. -/
theorem RingFieldsKept.of_same {t' t : TCB} (h : SameRingFields t' t)
    (hI : OnRing t.ipcState → t'.ipcState = t.ipcState) : RingFieldsKept t' t :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun hr => ⟨hI hr, h.1, h.2.1⟩⟩

/-- On a ring, the kept fields are the ring fields. -/
theorem RingFieldsKept.same {t' t : TCB} (h : RingFieldsKept t' t) (hr : OnRing t.ipcState) :
    SameRingFields t' t :=
  let ⟨_, hN, hP⟩ := h.2.2.2 hr
  ⟨hN, hP, h.1, h.2.1, h.2.2.1⟩

/-- Two tables that agree, key by key, on everything a ring reads: a key holds
a TCB in neither, or a TCB in both keeping its ring fields (`RingFieldsKept`). -/
def RingFieldsAgree (o o' : ObjectStore) : Prop :=
  ∀ k : SeLe4n.ObjId, ((∀ t, o[k]? ≠ some (.tcb t)) ∧ (∀ t, o'[k]? ≠ some (.tcb t))) ∨
    ∃ t t', o[k]? = some (.tcb t) ∧ o'[k]? = some (.tcb t') ∧ RingFieldsKept t' t

/-- A word read off one TCB field answers alike in two agreeing tables wherever
the field is kept. -/
theorem RingFieldsAgree.tcbWordAt_of {o o' : ObjectStore} (hA : RingFieldsAgree o o')
    {f : TCB → UInt64} (x : Word)
    (hf : ∀ t t', o[keyOf x]? = some (.tcb t) → RingFieldsKept t' t → f t' = f t) :
    WaitRing.tcbWordAt o' f x = WaitRing.tcbWordAt o f x := by
  unfold WaitRing.tcbWordAt
  rcases hA (keyOf x) with ⟨h1, h2⟩ | ⟨t, t', h1, h2, hs⟩
  · generalize o'[keyOf x]? = u' at h2 ⊢
    generalize o[keyOf x]? = u at h1 ⊢
    have z : ∀ {β : Type} (v : Option KernelObject) (g : TCB → β) (d : β), (∀ t, v ≠ some (.tcb t)) →
        (match v with | some (.tcb y) => g y | _ => d) = d := by
      intro _ v g d hv; rcases v with _ | v
      · rfl
      · cases v <;> first | rfl | exact absurd rfl (hv _)
    rw [z u' _ _ h2, z u _ _ h1]
  · rw [h1, h2]; exact hf t t' h1 hs

/-- Every read of a field every kept TCB keeps answers alike. -/
theorem RingFieldsAgree.tcbWordAt {o o' : ObjectStore} (hA : RingFieldsAgree o o')
    {f : TCB → UInt64} (hf : ∀ t t', RingFieldsKept t' t → f t' = f t) (x : Word) :
    WaitRing.tcbWordAt o' f x = WaitRing.tcbWordAt o f x :=
  hA.tcbWordAt_of x fun t t' _ hs => hf t t' hs

/-- A wait-pair read at a thread waiting on a ring answers alike. -/
theorem RingFieldsAgree.tcbWordAt_onRing {o o' : ObjectStore} (hA : RingFieldsAgree o o')
    {f : TCB → UInt64} (hf : ∀ t t', SameRingFields t' t → f t' = f t) (x : Word)
    (hx : ∀ t, o[keyOf x]? = some (.tcb t) → OnRing t.ipcState) :
    WaitRing.tcbWordAt o' f x = WaitRing.tcbWordAt o f x :=
  hA.tcbWordAt_of x fun t t' ht hs => hf t t' (hs.same (hx t ht))

/-- …and so does every priority read. -/
theorem RingFieldsAgree.prioAt {o o' : ObjectStore} (hA : RingFieldsAgree o o') (x : Word) :
    WaitRing.prioAt o' x = WaitRing.prioAt o x := by
  unfold WaitRing.prioAt
  rcases hA (keyOf x) with ⟨h1, h2⟩ | ⟨t, t', h1, h2, hs⟩
  · generalize o'[keyOf x]? = u' at h2 ⊢
    generalize o[keyOf x]? = u at h1 ⊢
    have z : ∀ {β : Type} (v : Option KernelObject) (g : TCB → β) (d : β), (∀ t, v ≠ some (.tcb t)) →
        (match v with | some (.tcb y) => g y | _ => d) = d := by
      intro _ v g d hv; rcases v with _ | v
      · rfl
      · cases v <;> first | rfl | exact absurd rfl (hv _)
    rw [z u' _ _ h2, z u _ _ h1]
  · rw [h1, h2]; exact congrArg (·.val) hs.2.2.1

/-- WS-WQ WQ3.3: **two tables whose threads keep their run-leader links and
priorities**: everything an insertion's walk reads.  A write of a thread's state
or of its wait pair keeps it, whatever ring the thread is on. -/
def LeadsAgree (o o' : ObjectStore) : Prop :=
  ∀ k : SeLe4n.ObjId, ((∀ t, o[k]? ≠ some (.tcb t)) ∧ (∀ t, o'[k]? ≠ some (.tcb t))) ∨
    ∃ t t', o[k]? = some (.tcb t) ∧ o'[k]? = some (.tcb t') ∧
      t'.runLeadNextCode = t.runLeadNextCode ∧ t'.runLeadPrevCode = t.runLeadPrevCode ∧
      t'.priority = t.priority

theorem LeadsAgree.refl (o : ObjectStore) : LeadsAgree o o := fun k => by
  cases h : o[k]? with
  | none => exact .inl ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  | some x =>
    cases x
    case tcb t => exact .inr ⟨t, t, rfl, rfl, rfl, rfl, rfl⟩
    all_goals exact .inl ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem LeadsAgree.trans {o1 o2 o3 : ObjectStore} (h₁ : LeadsAgree o1 o2) (h₂ : LeadsAgree o2 o3) :
    LeadsAgree o1 o3 := fun k => by
  rcases h₁ k with ⟨a1, a2⟩ | ⟨t1, t2, b1, b2, e1, e2, e3⟩
  · rcases h₂ k with ⟨_, c3⟩ | ⟨t2, _, b2, _, _, _, _⟩
    · exact .inl ⟨a1, c3⟩
    · exact absurd b2 (a2 t2)
  · rcases h₂ k with ⟨c2, _⟩ | ⟨u2, t3, d2, d3, f1, f2, f3⟩
    · exact absurd b2 (c2 t2)
    · rw [b2] at d2; cases d2
      exact .inr ⟨t1, t3, b1, d3, f1.trans e1, f2.trans e2, f3.trans e3⟩

/-- A table that keeps every ring field keeps the run leaders. -/
theorem RingFieldsAgree.leads {o o' : ObjectStore} (hA : RingFieldsAgree o o') :
    LeadsAgree o o' := fun k => by
  rcases hA k with h | ⟨t, t', h1, h2, hs⟩
  · exact .inl h
  · exact .inr ⟨t, t', h1, h2, hs.1, hs.2.1, hs.2.2.1⟩

/-- A run-leader read answers alike. -/
theorem LeadsAgree.tcbWordAt {o o' : ObjectStore} (hA : LeadsAgree o o')
    {f : TCB → UInt64}
    (hf : ∀ t t' : TCB, t'.runLeadNextCode = t.runLeadNextCode →
      t'.runLeadPrevCode = t.runLeadPrevCode → f t' = f t) (x : Word) :
    WaitRing.tcbWordAt o' f x = WaitRing.tcbWordAt o f x := by
  unfold WaitRing.tcbWordAt
  rcases hA (keyOf x) with ⟨h1, h2⟩ | ⟨t, t', h1, h2, e1, e2, _⟩
  · generalize o'[keyOf x]? = u' at h2 ⊢
    generalize o[keyOf x]? = u at h1 ⊢
    have z : ∀ (v : Option KernelObject) (g : TCB → UInt64), (∀ t, v ≠ some (.tcb t)) →
        (match v with | some (.tcb y) => g y | _ => 0) = 0 := by
      intro v g hv; rcases v with _ | v
      · rfl
      · cases v <;> first | rfl | exact absurd rfl (hv _)
    rw [z u' _ h2, z u _ h1]
  · rw [h1, h2]; exact hf t t' e1 e2

/-- …and so does every priority read. -/
theorem LeadsAgree.prioAt {o o' : ObjectStore} (hA : LeadsAgree o o') (x : Word) :
    WaitRing.prioAt o' x = WaitRing.prioAt o x := by
  unfold WaitRing.prioAt
  rcases hA (keyOf x) with ⟨h1, h2⟩ | ⟨t, t', h1, h2, _, _, e3⟩
  · generalize o'[keyOf x]? = u' at h2 ⊢
    generalize o[keyOf x]? = u at h1 ⊢
    have z : ∀ {β : Type} (v : Option KernelObject) (g : TCB → β) (d : β), (∀ t, v ≠ some (.tcb t)) →
        (match v with | some (.tcb y) => g y | _ => d) = d := by
      intro _ v g d hv; rcases v with _ | v
      · rfl
      · cases v <;> first | rfl | exact absurd rfl (hv _)
    rw [z u' _ _ h2, z u _ _ h1]
  · rw [h1, h2]; exact congrArg (·.val) e3

/-- …so the walk, which reads run leaders and priorities alone, finds the same
leader. -/
theorem LeadsAgree.walkO {o o' : ObjectStore} (hA : LeadsAgree o o') (p : Nat)
    (start : Word) : ∀ (fuel : Nat) (cur : Word),
      WaitRing.walkO o' p start fuel cur = WaitRing.walkO o p start fuel cur
  | 0, _ => rfl
  | fuel + 1, cur => by
      unfold WaitRing.walkO
      rw [hA.prioAt cur, hA.tcbWordAt (fun _ _ e _ => e) cur, LeadsAgree.walkO hA p start fuel]

/-- …and the insertion the same point. -/
theorem LeadsAgree.insertPoint {o o' : ObjectStore} (hA : LeadsAgree o o')
    (h t : Word) : WaitRing.insertPoint o' h t = WaitRing.insertPoint o h t := by
  unfold WaitRing.insertPoint
  rw [hA.prioAt t, hA.walkO]

theorem RingFieldsAgree.insertPoint {o o' : ObjectStore} (hA : RingFieldsAgree o o')
    (h t : Word) : WaitRing.insertPoint o' h t = WaitRing.insertPoint o h t :=
  hA.leads.insertPoint h t

/-- In a well-formed table the insertion point is `0` or a waiter on the ring. -/
theorem insertPoint_eq_zero_or_mem {o : ObjectStore} {h : Word} {q : List Word}
    (hi : Inv (view o h) q) (h0 : h ≠ 0) (t : Word) :
    insertPoint o h t = 0 ∨ insertPoint o h t ∈ q := by
  by_cases hq : q = []
  · subst hq
    exact absurd (by simpa [view] using hi.head) h0
  · have hw := walk_eq_find hi hq (prioAt o t)
    have hp : insertPoint o h t = (q.find? (fun x => decide (prioAt o x < prioAt o t))).getD 0 := by
      unfold insertPoint
      rw [walkO_eq o h]
      have hh : (view o h).head = h := rfl
      rw [← hh]; exact congrArg (·.getD 0) hw
    rw [hp]
    cases hf : q.find? (fun x => decide (prioAt o x < prioAt o t)) with
    | none => left; rfl
    | some x => right; exact List.mem_of_find?_eq_some hf
/-- WS-WQ WQ3.3: **the thread a join reads its neighbours off waits on a
ring**: the insertion point, or the first waiter where there is none.  Its wait
pair is the ring's, so a run write leaves it in place. -/
def JoinOnRing (o : ObjectStore) (h w : Word) : Prop :=
  h ≠ 0 → ∀ t, o[keyOf (if insertPoint o h w ≠ 0 then insertPoint o h w else h)]? = some (.tcb t) →
    OnRing t.ipcState

/-- The join reads a member of a well-formed ring whose members all wait on it. -/
theorem JoinOnRing.of_mem {o : ObjectStore} {h : Word} {q : List Word} (hi : Inv (view o h) q)
    (hm : ∀ x ∈ q, ∀ t, o[keyOf x]? = some (.tcb t) → OnRing t.ipcState) (w : Word) :
    JoinOnRing o h w := by
  intro h0 t ht
  refine hm _ ?_ t ht
  have hq : q ≠ [] := fun e => h0 (by simpa [view, e] using hi.head)
  have hh : h ∈ q := by
    cases q with
    | nil => exact absurd rfl hq
    | cons a r =>
      have : h = a := by simpa [view] using hi.head
      rw [this]; exact List.mem_cons_self
  split
  · next hb => exact (insertPoint_eq_zero_or_mem hi h0 w).resolve_left hb
  · exact hh

/-- WS-WQ WQ3.3: **the join reads the same predecessor in both tables**: the
one pair read of an insertion that is not of a run leader. -/
def JoinPrevAgrees (o o' : ObjectStore) (h w : Word) : Prop :=
  h ≠ 0 →
    tcbWordAt o' TCB.waitPrevCode (if insertPoint o h w ≠ 0 then insertPoint o h w else h) =
      tcbWordAt o TCB.waitPrevCode (if insertPoint o h w ≠ 0 then insertPoint o h w else h)

/-- Two tables that keep the ring fields of every thread on a ring agree on the
join's predecessor when the join reads a thread on a ring. -/
theorem RingFieldsAgree.joinPrevAgrees {o o' : ObjectStore} (hA : RingFieldsAgree o o')
    {h w : Word} (hJ : JoinOnRing o h w) : JoinPrevAgrees o o' h w := fun h0 =>
  hA.tcbWordAt_onRing (fun _ _ hs => hs.2.1) _ (hJ h0)

/-- Two tables that agree on every predecessor link agree on the join's. -/
theorem JoinPrevAgrees.of_prev {o o' : ObjectStore} {h w : Word}
    (hP : ∀ x, tcbWordAt o' TCB.waitPrevCode x = tcbWordAt o TCB.waitPrevCode x) :
    JoinPrevAgrees o o' h w := fun _ => hP _



theorem prioAt_lt_maxPrio (o : ObjectStore) (t : Word) : prioAt o t < maxPrio := by
  unfold prioAt maxPrio
  split
  · exact UInt8.toNat_lt _
  · decide

/-- **Insert, in the table.**  `t` joins behind every waiter of its priority
or higher and ahead of every lower one; the table then holds that queue. -/
theorem insert_inv {o : ObjectStore} {h t : Word} {q : List Word} (hi : Inv (view o h) q)
    (hq : ∀ x ∈ q, Live o x) (hqF : ∀ x ∈ q, Fits x) (ht : Live o t) (htF : Fits t)
    (htq : t ∉ q) :
    ∃ l1 l2, q = l1 ++ l2 ∧ (∀ x ∈ l1, ¬ prioAt o x < prioAt o t) ∧
      (∀ x ∈ l2, prioAt o x < prioAt o t) ∧
      Inv (view (insertLinks o h t (insertPoint o h t)) (insertHead h t (insertPoint o h t)))
        (l1 ++ t :: l2) := by
  obtain ⟨l1, l2, hq', h1, h2, hinv⟩ :=
    insert_spec (view o h) q t hi htq ht.1 (prioAt_lt_maxPrio o t)
  obtain ⟨ha, hhd⟩ := Agrees.insert hi hq hqF htF
  refine ⟨l1, l2, hq', h1, h2, hinv.ofAgrees ha hhd fun x hx => live_insertLinks.mpr ?_⟩
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · exact hq x (hq' ▸ List.mem_append_left _ hx)
  · exact ht
  · exact hq x (hq' ▸ List.mem_append_right _ hx)

/-- **Remove, in the table.**  `t` leaves from wherever it is; the table then
holds the queue without it. -/
theorem remove_inv {o : ObjectStore} {h t : Word} {q : List Word} (hi : Inv (view o h) q)
    (hq : ∀ x ∈ q, Live o x) (htq : t ∈ q) :
    ∃ l1 l2, q = l1 ++ t :: l2 ∧
      Inv (view (removeLinks o h t) (removeHead o h t)) (l1 ++ l2) := by
  obtain ⟨l1, l2, hq', hinv⟩ := remove_spec (view o h) q t hi htq
  obtain ⟨ha, hhd⟩ := Agrees.remove (h := h) (hq t htq)
  -- A thread that waits alone is the queue's only member, so its first.
  have hhd := hhd fun hn h0 => by
    have hR := hinv.head
    have hn' : (WaitRing.view o h).nx t = t := hn
    simp only [WaitRing.remove, hn', ite_true] at hR
    have hE : l1 ++ l2 = [] := by
      rcases hl : l1 ++ l2 with _ | ⟨a, l⟩
      · rfl
      · rw [hl] at hR
        exact absurd (hR ▸ List.mem_cons_self) (hl ▸ hinv.nonzero)
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hE
    have := hi.head
    simp only [hq', List.nil_append, List.headD_cons] at this
    exact this.symm
  have hmem : ∀ x ∈ l1 ++ l2, x ∈ q := fun x hx => by
    rw [hq']; simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)
  have hS : Inv (view (spliceOutO o h t) (removeHead o h t)) (l1 ++ l2) :=
    hinv.ofAgrees ha hhd fun x hx => live_spliceOutO.mpr (hq x (hmem x hx))
  have hnd : (l1 ++ t :: l2).Nodup := hq' ▸ hi.nodup
  have hnt : t ∉ l1 ++ l2 := fun h => by
    rw [List.nodup_append] at hnd
    simp only [List.mem_append] at h
    rcases h with h | h
    · exact hnd.2.2 t h t (List.mem_cons_self) rfl
    · exact (List.nodup_cons.mp hnd.2.1).1 h
  exact ⟨l1, l2, hq', hS.view_congr fun x hx =>
    clearOwnO_get_ne _ fun e => hnt (e ▸ hx)⟩

/-- The queue's word once `t` joins the queue whose first waiter is `h`, read
without the walk: `t` leads when the queue was empty or when `h` is below `t`'s
priority, the one case the walk stops at the first waiter. -/
@[inline] def headAfterInsert (o : ObjectStore) (h t : Word) : Word :=
  if h = 0 ∨ prioAt o h < prioAt o t then t else h

/-- The first waiter after an insertion fits when the old one and the new
waiter do. -/
theorem headAfterInsert_fits (o : ObjectStore) {h t : Word} (hh : Fits h) (ht : Fits t) :
    Fits (headAfterInsert o h t) := by
  unfold headAfterInsert; split
  · exact ht
  · exact hh

theorem insertHead_insertPoint {o : ObjectStore} {h t : Word} {q : List Word}
    (hi : Inv (view o h) q) :
    insertHead h t (insertPoint o h t) = headAfterInsert o h t := by
  unfold insertHead headAfterInsert
  by_cases h0 : h = 0
  · simp [h0]
  cases q with
  | nil => exact absurd (by simpa [view] using hi.head) h0
  | cons a r =>
    have ha : h = a := by simpa [view] using hi.head
    subst ha
    have hw := walk_eq_find hi (List.cons_ne_nil h r) (prioAt o t)
    have hp : insertPoint o h t =
        ((h :: r).find? (fun x => decide (prioAt o x < prioAt o t))).getD 0 := by
      unfold insertPoint
      rw [walkO_eq o h]
      exact congrArg (·.getD 0) hw
    rw [hp]
    by_cases hlt : prioAt o h < prioAt o t
    · simp [hlt]
    · have hne : (r.find? (fun x => decide (prioAt o x < prioAt o t))).getD 0 ≠ h := by
        cases hf : r.find? (fun x => decide (prioAt o x < prioAt o t)) with
        | none => exact fun e => h0 e.symm
        | some x =>
          intro e
          have hx := List.mem_of_find?_eq_some hf
          simp only [Option.getD_some] at e
          subst e
          exact (List.nodup_cons.mp hi.nodup).1 hx
      simp [hlt, h0, hne]

/-! ## The writes' frame

Every operation here rewrites wait-queue links and nothing else: each key holds
what it held, or a TCB that differs only in its four wait-queue links
(`tcbNtfnLinkRewrite`).  That is the frame every invariant outside the queues
reads. -/

/-- `o'` is `o` with at most wait-queue links rewritten. -/
def LinkRewrite (o o' : ObjectStore) : Prop :=
  (o.invExt → o'.invExt) ∧ o'.capacity = o.capacity ∧
  ∀ k : SeLe4n.ObjId, o'[k]? = o[k]? ∨
    ∃ t t', o[k]? = some (.tcb t) ∧ o'[k]? = some (.tcb t') ∧ tcbNtfnLinkRewrite t' t

theorem LinkRewrite.refl (o : ObjectStore) : LinkRewrite o o :=
  ⟨id, rfl, fun _ => Or.inl rfl⟩

theorem LinkRewrite.trans {o o' o'' : ObjectStore} (h1 : LinkRewrite o o')
    (h2 : LinkRewrite o' o'') : LinkRewrite o o'' := by
  refine ⟨h2.1 ∘ h1.1, h2.2.1.trans h1.2.1, fun k => ?_⟩
  rcases h2.2.2 k with e2 | ⟨t1, t2, h1', h2', r2⟩
  · rw [e2]; exact h1.2.2 k
  · rcases h1.2.2 k with e1 | ⟨t0, t1', h0, h1'', r1⟩
    · exact Or.inr ⟨t1, t2, e1 ▸ h1', h2', r2⟩
    · rw [h1''] at h1'; cases h1'
      exact Or.inr ⟨t0, t2, h0, h2', r2.trans r1⟩

theorem LinkRewrite.writeTcb (o : ObjectStore) (k : Word) {g : TCB → TCB}
    (hg : ∀ t, tcbNtfnLinkRewrite (g t) t) : LinkRewrite o (writeTcb o k g) := by
  unfold WaitRing.writeTcb
  split
  · exact .refl o
  · refine ⟨ObjectStore.invExt_mapValueAt _ _ _, ObjectStore.mapValueAt_capacity _ _ _,
      fun x => ?_⟩
    rw [ObjectStore.getElem?_mapValueAt]
    split
    · cases ho : o[x]? with
      | none => exact Or.inl rfl
      | some obj =>
          cases obj with
          | tcb t => exact Or.inr ⟨t, g t, rfl, rfl, hg t⟩
          | _ => exact Or.inl rfl
    · exact Or.inl rfl

theorem LinkRewrite.setNx (o : ObjectStore) (k v : Word) : LinkRewrite o (setNx o k v) :=
  .writeTcb o k fun _ => ⟨_, _, _, _, rfl⟩
theorem LinkRewrite.setPv (o : ObjectStore) (k v : Word) : LinkRewrite o (setPv o k v) :=
  .writeTcb o k fun _ => ⟨_, _, _, _, rfl⟩
theorem LinkRewrite.setGn (o : ObjectStore) (k v : Word) : LinkRewrite o (setGn o k v) :=
  .writeTcb o k fun _ => ⟨_, _, _, _, rfl⟩
theorem LinkRewrite.setGp (o : ObjectStore) (k v : Word) : LinkRewrite o (setGp o k v) :=
  .writeTcb o k fun _ => ⟨_, _, _, _, rfl⟩

theorem LinkRewrite.spliceMainO (o : ObjectStore) (t b : Word) :
    LinkRewrite o (spliceMainO o t b) :=
  ((((LinkRewrite.setNx _ _ _).trans (.setNx _ _ _)).trans (.setPv _ _ _)).trans (.setPv _ _ _))

theorem LinkRewrite.spliceLeaderO (o : ObjectStore) (t b : Word) :
    LinkRewrite o (spliceLeaderO o t b) :=
  ((((LinkRewrite.setGn _ _ _).trans (.setGn _ _ _)).trans (.setGp _ _ _)).trans (.setGp _ _ _))

theorem LinkRewrite.insertLinks (o : ObjectStore) (h t b : Word) :
    LinkRewrite o (insertLinks o h t b) := by
  have hm : ∀ c, LinkRewrite o (WaitRing.spliceMainO o t c) := fun c => .spliceMainO o t c
  have hl : ∀ c, LinkRewrite o (WaitRing.spliceLeaderO (WaitRing.spliceMainO o t c) t c) :=
    fun c => (hm c).trans (.spliceLeaderO _ t c)
  unfold WaitRing.insertLinks
  by_cases h0 : h = 0
  · rw [ite_eq_left h0]
    exact (((LinkRewrite.setNx o t t).trans (.setPv _ t t)).trans (.setGn _ t t)).trans
      (.setGp _ t t)
  rw [ite_eq_right h0]
  by_cases hb : b ≠ 0
  · rw [ite_eq_left hb]
    by_cases hbh : b = h
    · rw [ite_eq_left hbh]; exact hl b
    · rw [ite_eq_right hbh]
      by_cases hp : prioAt o (tcbWordAt o TCB.waitPrevCode b) = prioAt o t
      · rw [ite_eq_left hp]; exact hm b
      · rw [ite_eq_right hp]; exact hl b
  · rw [ite_eq_right hb]
    by_cases hp : prioAt o (tcbWordAt o TCB.waitPrevCode h) = prioAt o t
    · rw [ite_eq_left hp]; exact hm h
    · rw [ite_eq_right hp]; exact hl h

theorem LinkRewrite.removeLeaderO (o : ObjectStore) (t : Word) :
    LinkRewrite o (removeLeaderO o t) :=
  (LinkRewrite.setGn _ _ _).trans (.setGp _ _ _)

theorem LinkRewrite.replaceLeaderO (o : ObjectStore) (t n : Word) :
    LinkRewrite o (replaceLeaderO o t n) := by
  unfold WaitRing.replaceLeaderO
  exact ((((LinkRewrite.setGn _ _ _).trans (.setGn _ _ _)).trans (.setGp _ _ _)).trans
    (.setGp _ _ _)).trans (.setGp _ _ _)

theorem LinkRewrite.spliceOutO (o : ObjectStore) (h t : Word) :
    LinkRewrite o (spliceOutO o h t) := by
  have hfix : LinkRewrite o (leaderFixO o h t) := by
    unfold leaderFixO
    split
    · dsimp only
      split
      · exact LinkRewrite.replaceLeaderO _ _ _
      · exact .removeLeaderO _ _
    · exact .refl o
  unfold WaitRing.spliceOutO removeLinkO
  split
  · exact .refl o
  · exact (hfix.trans (.setNx _ _ _)).trans (.setPv _ _ _)

theorem LinkRewrite.clearOwnO (o : ObjectStore) (t : Word) : LinkRewrite o (clearOwnO o t) :=
  .writeTcb o t fun _ => ⟨_, _, _, _, rfl⟩

theorem LinkRewrite.removeLinks (o : ObjectStore) (h t : Word) :
    LinkRewrite o (removeLinks o h t) :=
  (LinkRewrite.spliceOutO o h t).trans (.clearOwnO _ _)

/-- The objects a link rewrite keeps are kept wherever no TCB stands. -/
theorem LinkRewrite.non_tcb {o o' : ObjectStore} (h : LinkRewrite o o') {k : SeLe4n.ObjId}
    (hk : ∀ t, o[k]? ≠ some (.tcb t)) : o'[k]? = o[k]? := by
  rcases h.2.2 k with e | ⟨t, _, ht, _, _⟩
  · exact e
  · exact absurd ht (hk t)


/-- A link rewrite keeps which keys hold an object. -/
theorem LinkRewrite.isSome {o o' : ObjectStore} (h : LinkRewrite o o') (k : SeLe4n.ObjId) :
    (o'[k]?).isSome = (o[k]?).isSome := by
  rcases h.2.2 k with e | ⟨_, _, h1, h2, _⟩
  · rw [e]
  · rw [h1, h2]; rfl

/-- A link rewrite keeps every key's kind. -/
theorem LinkRewrite.objectType {o o' : ObjectStore} (h : LinkRewrite o o') (k : SeLe4n.ObjId) :
    (o'[k]?).map KernelObject.objectType = (o[k]?).map KernelObject.objectType := by
  rcases h.2.2 k with e | ⟨_, _, h1, h2, _⟩
  · rw [e]
  · rw [h1, h2]; rfl

/-- A link rewrite keeps every key the table finds. -/
theorem LinkRewrite.findsKey {o o' : ObjectStore} (h : LinkRewrite o o') (k : SeLe4n.ObjId) :
    o'.findsKey k = o.findsKey k := by
  have e := h.isSome k
  cases h1 : o.findsKey k <;> cases h2 : o'.findsKey k <;> try rfl
  · exact absurd (ObjectStore.findsKey_iff.mp h2) (by
      have := ObjectStore.findsKey_iff (s := o) (id := k)
      intro hne; cases ho : o[k]? with
      | none => rw [ho] at e; cases hx : o'[k]? <;> simp_all
      | some _ => rw [ho] at this; simp_all)
  · exact absurd (ObjectStore.findsKey_iff.mp h1) (by
      have := ObjectStore.findsKey_iff (s := o') (id := k)
      intro hne; cases ho : o'[k]? with
      | none => rw [ho] at e; cases hx : o[k]? <;> simp_all
      | some _ => rw [ho] at this; simp_all)

/-- A link rewrite that leaves a key's four wait-queue links as they were left
that key's object as it was. -/
theorem LinkRewrite.get_eq_of_links {o o' : ObjectStore} (hL : LinkRewrite o o') (k : Word)
    (h1 : tcbWordAt o' TCB.waitNextCode k = tcbWordAt o TCB.waitNextCode k)
    (h2 : tcbWordAt o' TCB.waitPrevCode k = tcbWordAt o TCB.waitPrevCode k)
    (h3 : tcbWordAt o' TCB.runLeadNextCode k = tcbWordAt o TCB.runLeadNextCode k)
    (h4 : tcbWordAt o' TCB.runLeadPrevCode k = tcbWordAt o TCB.runLeadPrevCode k) :
    o'[keyOf k]? = o[keyOf k]? := by
  rcases hL.2.2 (keyOf k) with e | ⟨t, t', ht, ht', np, nn, lp, ln, rfl⟩
  · exact e
  · simp only [tcbWordAt, ht, ht'] at h1 h2 h3 h4
    rw [ht, ht']
    have e1 := UInt32.toUInt64_inj.mp h1
    have e2 := UInt32.toUInt64_inj.mp h2
    have e3 := UInt32.toUInt64_inj.mp h3
    have e4 := UInt32.toUInt64_inj.mp h4
    subst e1 e2 e3 e4
    rfl

theorem writeTcb_get_zero (o : ObjectStore) (k : Word) (g : TCB → TCB) :
    (writeTcb o k g)[keyOf 0]? = o[keyOf 0]? := by
  rw [writeTcb_get, ite_eq_right fun h => h.1 h.2]

/-- No link write reaches the key of the word `0`, which names no waiter. -/
theorem removeLinks_get_zero (o : ObjectStore) (h t : Word) :
    (removeLinks o h t)[keyOf 0]? = o[keyOf 0]? := by
  simp only [removeLinks, clearOwnO, spliceOutO, removeLinkO, leaderFixO, removeLeaderO,
    replaceLeaderO, setNx, setPv, setGn, setGp]
  (repeat' split) <;> simp only [writeTcb_get_zero]

/-- No link write of an insertion reaches the key of the word `0`. -/
theorem insertLinks_get_zero (o : ObjectStore) (h t b : Word) :
    (insertLinks o h t b)[keyOf 0]? = o[keyOf 0]? := by
  simp only [insertLinks, spliceMainO, spliceLeaderO, setNx, setPv, setGn, setGp]
  (repeat' split) <;> simp only [writeTcb_get_zero]

/-- **A removal writes only the queue's own members**: every other nonzero key
holds what it held. -/
theorem removeLinks_get_of_not_mem {o : ObjectStore} {h t : Word} {q : List Word}
    (hi : Inv (view o h) q) (hq : ∀ x ∈ q, Live o x) (ht : t ∈ q) {y : Word}
    (hy : y ∉ q) (hy0 : y ≠ 0) : (removeLinks o h t)[keyOf y]? = o[keyOf y]? := by
  rw [removeLinks, clearOwnO_get_ne _ fun (e : y = t) => hy (e ▸ ht)]
  have hL := LinkRewrite.spliceOutO o h t
  by_cases hlive : ∃ x, o[keyOf y]? = some (.tcb x)
  · have hl : Live o y := ⟨hy0, hlive⟩
    have hl' : Live (spliceOutO o h t) y := live_spliceOutO.mpr hl
    obtain ⟨ha, _⟩ := Agrees.remove (h := h) (hq t ht)
    obtain ⟨f1, f2, f3, f4, _⟩ := remove_footprint hi ht hy
    exact hL.get_eq_of_links y ((ha.nx y hl').symm.trans f1) ((ha.pv y hl').symm.trans f2)
      ((ha.gn y hl').symm.trans f3) ((ha.gp y hl').symm.trans f4)
  · exact hL.non_tcb fun x e => hlive ⟨x, e⟩

/-- **An insertion writes only the queue's members and the newcomer**: every
other nonzero key holds what it held. -/
theorem insertLinks_get_of_not_mem {o : ObjectStore} {h t : Word} {q : List Word}
    (hi : Inv (view o h) q) (hq : ∀ x ∈ q, Live o x) (hqF : ∀ x ∈ q, Fits x) (htF : Fits t)
    {y : Word}
    (hy : y ∉ q) (hyt : y ≠ t) (hy0 : y ≠ 0) :
    (insertLinks o h t (insertPoint o h t))[keyOf y]? = o[keyOf y]? := by
  have hL := LinkRewrite.insertLinks o h t (insertPoint o h t)
  by_cases hlive : ∃ x, o[keyOf y]? = some (.tcb x)
  · have hl : Live o y := ⟨hy0, hlive⟩
    have hl' : Live (insertLinks o h t (insertPoint o h t)) y := live_insertLinks.mpr hl
    obtain ⟨ha, _⟩ := Agrees.insert hi hq hqF htF
    obtain ⟨f1, f2, f3, f4, _⟩ := insert_footprint hi hy hyt
    exact hL.get_eq_of_links y ((ha.nx y hl').symm.trans f1) ((ha.pv y hl').symm.trans f2)
      ((ha.gn y hl').symm.trans f3) ((ha.gp y hl').symm.trans f4)
  · exact hL.non_tcb fun x e => hlive ⟨x, e⟩


/-- A write elsewhere leaves a key as it was. -/
theorem writeTcb_get_ne (o : ObjectStore) (k : Word) (g : TCB → TCB) {y : Word} (h : y ≠ k) :
    (writeTcb o k g)[keyOf y]? = o[keyOf y]? := by
  rw [writeTcb_get, ite_eq_right (fun h' => h h'.2.symm)]

/-- `spliceLeader`'s write set: the newcomer, the leader it joins before and that
leader's predecessor. -/
theorem spliceLeaderO_get_off {o : ObjectStore} {t b y : Word} (hyt : y ≠ t) (hyb : y ≠ b)
    (hyg : y ≠ tcbWordAt o TCB.runLeadPrevCode b) :
    (spliceLeaderO o t b)[keyOf y]? = o[keyOf y]? := by
  simp only [spliceLeaderO, setGn, setGp]
  rw [writeTcb_get_ne _ _ _ hyt, writeTcb_get_ne _ _ _ hyb, writeTcb_get_ne _ _ _ hyt,
    writeTcb_get_ne _ _ _ hyg]

theorem tcbWordAt_setGn_of (o : ObjectStore) (k v : Word) {f : TCB → UInt64}
    (hf : ∀ (x : TCB) (w : UInt32), f { x with runLeadNextWord := w } = f x) (y : Word) :
    tcbWordAt (setGn o k v) f y = tcbWordAt o f y :=
  tcbWordAt_writeTcb_of (fun x => hf x _) y

theorem tcbWordAt_setGp_of (o : ObjectStore) (k v : Word) {f : TCB → UInt64}
    (hf : ∀ (x : TCB) (w : UInt32), f { x with runLeadPrevWord := w } = f x) (y : Word) :
    tcbWordAt (setGp o k v) f y = tcbWordAt o f y :=
  tcbWordAt_writeTcb_of (fun x => hf x _) y

/-- `leaderFix` writes only leader links: every other word reads as it did. -/
theorem tcbWordAt_leaderFixO_wait {o : ObjectStore} {h t : Word} {f : TCB → UInt64}
    (h1 : ∀ (x : TCB) (v : UInt32), f { x with runLeadNextWord := v } = f x)
    (h2 : ∀ (x : TCB) (v : UInt32), f { x with runLeadPrevWord := v } = f x) (y : Word) :
    tcbWordAt (leaderFixO o h t) f y = tcbWordAt o f y := by
  unfold leaderFixO
  split
  · dsimp only
    split
    · simp only [replaceLeaderO, tcbWordAt_setGn_of _ _ _ h1, tcbWordAt_setGp_of _ _ _ h2]
    · simp only [removeLeaderO, tcbWordAt_setGn_of _ _ _ h1, tcbWordAt_setGp_of _ _ _ h2]
  · rfl

/-- **A removal's write set**: it rewrites the leaving thread, its two ring
neighbours and its two run-leader neighbours, and every other key holds what it
held.  This is the footprint a cancellation declares locks for. -/
theorem removeLinks_get_off {o : ObjectStore} {h t y : Word} (hyt : y ≠ t)
    (hyn : y ≠ tcbWordAt o TCB.waitNextCode t)
    (hyp : y ≠ tcbWordAt o TCB.waitPrevCode t) (hygn : y ≠ tcbWordAt o TCB.runLeadNextCode t)
    (hygp : y ≠ tcbWordAt o TCB.runLeadPrevCode t) :
    (removeLinks o h t)[keyOf y]? = o[keyOf y]? := by
  rw [removeLinks, clearOwnO_get_ne _ hyt]
  unfold spliceOutO
  split
  · rfl
  have hfix : (leaderFixO o h t)[keyOf y]? = o[keyOf y]? := by
    unfold leaderFixO
    split
    · dsimp only
      split
      · -- the successor takes over the run: the handover writes `t`, its successor
        -- and `t`'s two run-leader neighbours
        have hym : y ≠ (if tcbWordAt o TCB.runLeadPrevCode t = t then tcbWordAt o TCB.waitNextCode t
            else tcbWordAt o TCB.runLeadNextCode t) := by
          split
          · exact hyn
          · exact hygn
        simp only [replaceLeaderO, setGn, setGp]
        rw [writeTcb_get_ne _ _ _ hym, writeTcb_get_ne _ _ _ hyn, writeTcb_get_ne _ _ _ hyt,
          writeTcb_get_ne _ _ _ hyn, writeTcb_get_ne _ _ _ hygp]
      · unfold removeLeaderO
        dsimp only
        simp only [setGn, setGp]
        rw [writeTcb_get_ne _ _ _ hygn, writeTcb_get_ne _ _ _ hygp]
    · rfl
  unfold removeLinkO
  dsimp only
  simp only [setNx, setPv]
  have hNotNext : y ≠ tcbWordAt (leaderFixO o h t) TCB.waitNextCode t := by
    rw [tcbWordAt_leaderFixO_wait (fun _ _ => rfl) (fun _ _ => rfl)]; exact hyn
  have hNotPrev : y ≠ tcbWordAt (leaderFixO o h t) TCB.waitPrevCode t := by
    rw [tcbWordAt_leaderFixO_wait (fun _ _ => rfl) (fun _ _ => rfl)]; exact hyp
  rw [writeTcb_get_ne _ _ _ hNotNext, writeTcb_get_ne _ _ _ hNotPrev, hfix]

/-- **A removal's write set, for any leaving key that names a TCB**: the
leaving thread and the four neighbours its record names. -/
theorem removeLinks_get_off_of_tcb {o : ObjectStore} {h t y : Word} {x : TCB}
    (hx : o[keyOf t]? = some (.tcb x)) (hyt : y ≠ t)
    (hyn : y ≠ x.waitNextCode) (hyp : y ≠ x.waitPrevCode) (hygn : y ≠ x.runLeadNextCode)
    (hygp : y ≠ x.runLeadPrevCode) :
    (removeLinks o h t)[keyOf y]? = o[keyOf y]? := by
  have hw : ∀ f : TCB → UInt64, tcbWordAt o f t = f x := fun f => by
    unfold tcbWordAt; rw [hx]
  exact removeLinks_get_off hyt (by rw [hw]; exact hyn) (by rw [hw]; exact hyp)
    (by rw [hw]; exact hygn) (by rw [hw]; exact hygp)

/-- `spliceMain`'s write set: the newcomer, the waiter it joins before and that
waiter's predecessor. -/
theorem spliceMainO_get_off {o : ObjectStore} {t b y : Word} (hyt : y ≠ t) (hyb : y ≠ b)
    (hyp : y ≠ tcbWordAt o TCB.waitPrevCode b) :
    (spliceMainO o t b)[keyOf y]? = o[keyOf y]? := by
  simp only [spliceMainO, setNx, setPv]
  rw [writeTcb_get_ne _ _ _ hyt, writeTcb_get_ne _ _ _ hyb, writeTcb_get_ne _ _ _ hyt,
    writeTcb_get_ne _ _ _ hyp]

/-- `spliceMain` writes no run-leader link. -/
theorem tcbWordAt_spliceMainO_runLeadPrev (o : ObjectStore) (t b y : Word) :
    tcbWordAt (spliceMainO o t b) TCB.runLeadPrevCode y = tcbWordAt o TCB.runLeadPrevCode y := by
  simp only [spliceMainO, setNx, setPv]
  rw [tcbWordAt_writeTcb_of, tcbWordAt_writeTcb_of, tcbWordAt_writeTcb_of, tcbWordAt_writeTcb_of]
  all_goals intro _; rfl

/-- **An insertion's write set**: the newcomer `t`; the waiter `c` it joins
before (the insert point `b`, or the first waiter `h` when it joins at the
back) and `c`'s predecessor; and, when the newcomer starts a run of its
priority, the run leader before `c`.  Every other key holds what it held. -/
theorem insertLinks_get_off {o : ObjectStore} {h t b y : Word} (hyt : y ≠ t)
    (hyc : h ≠ 0 → y ≠ (if b ≠ 0 then b else h))
    (hyp : h ≠ 0 → y ≠ tcbWordAt o TCB.waitPrevCode (if b ≠ 0 then b else h))
    (hyg : h ≠ 0 → ((b ≠ 0 ∧ b = h) ∨ prioAt o (tcbWordAt o TCB.waitPrevCode
        (if b ≠ 0 then b else h)) ≠ prioAt o t) →
      y ≠ tcbWordAt o TCB.runLeadPrevCode (if b ≠ 0 then b else h)) :
    (insertLinks o h t b)[keyOf y]? = o[keyOf y]? := by
  unfold insertLinks
  by_cases hh : h = 0
  · rw [ite_eq_left hh]
    simp only [setNx, setPv, setGn, setGp]
    rw [writeTcb_get_ne _ _ _ hyt, writeTcb_get_ne _ _ _ hyt, writeTcb_get_ne _ _ _ hyt,
      writeTcb_get_ne _ _ _ hyt]
  rw [ite_eq_right hh]
  have hyc := hyc hh; have hyp := hyp hh; have hyg := hyg hh
  by_cases hb : b ≠ 0
  · rw [ite_eq_left hb] at hyc hyp hyg ⊢
    by_cases hbh : b = h
    · rw [ite_eq_left hbh, spliceLeaderO_get_off hyt hyc
        (by rw [tcbWordAt_spliceMainO_runLeadPrev]; exact hyg (Or.inl ⟨hb, hbh⟩)),
        spliceMainO_get_off hyt hyc hyp]
    · rw [ite_eq_right hbh]
      by_cases hp : prioAt o (tcbWordAt o TCB.waitPrevCode b) = prioAt o t
      · rw [ite_eq_left hp, spliceMainO_get_off hyt hyc hyp]
      · rw [ite_eq_right hp, spliceLeaderO_get_off hyt hyc
          (by rw [tcbWordAt_spliceMainO_runLeadPrev]; exact hyg (Or.inr hp)),
          spliceMainO_get_off hyt hyc hyp]
  · rw [ite_eq_right hb] at hyc hyp hyg ⊢
    by_cases hp : prioAt o (tcbWordAt o TCB.waitPrevCode h) = prioAt o t
    · rw [ite_eq_left hp, spliceMainO_get_off hyt hyc hyp]
    · rw [ite_eq_right hp, spliceLeaderO_get_off hyt hyc
        (by rw [tcbWordAt_spliceMainO_runLeadPrev]; exact hyg (Or.inr hp)),
        spliceMainO_get_off hyt hyc hyp]

/-- A TCB after a link rewrite was a TCB before it, differing only in its links. -/
theorem LinkRewrite.tcb_bwd {o o' : ObjectStore} (hL : LinkRewrite o o') {k : SeLe4n.ObjId}
    {t' : TCB} (h : o'[k]? = some (.tcb t')) : ∃ t, o[k]? = some (.tcb t) ∧ tcbNtfnLinkRewrite t' t := by
  rcases hL.2.2 k with e | ⟨t, t'', ht, ht', r⟩
  · exact ⟨t', e ▸ h, .refl t'⟩
  · rw [ht'] at h; cases h; exact ⟨t, ht, r⟩

/-- A TCB before a link rewrite is a TCB after it, differing only in its links. -/
theorem LinkRewrite.tcb_fwd {o o' : ObjectStore} (hL : LinkRewrite o o') {k : SeLe4n.ObjId}
    {t : TCB} (h : o[k]? = some (.tcb t)) : ∃ t', o'[k]? = some (.tcb t') ∧ tcbNtfnLinkRewrite t' t := by
  rcases hL.2.2 k with e | ⟨t0, t', ht, ht', r⟩
  · exact ⟨t, e ▸ h, .refl t⟩
  · rw [ht] at h; cases h; exact ⟨t', ht', r⟩


/-! ## Agreement under a projection

`RingBlind` names a projection that keeps every ring field and commutes with
the link writes: applied to one object, it commutes with every ring operation.
`PairBlind` names one that keeps the run leaders and priority and erases the
wait pair, which the run queue shares: two tables that agree under it give the
same walk, and stay in agreement through a link-in whose join point reads the
same predecessor in both.  The cross-core proofs read the ring through tables
that agree off the scheduler's links, a projection of the second kind. -/

/-- A projection of objects the ring cannot see through: it maps a TCB to a
TCB through `g`, which keeps the ring fields and commutes with the four link
writes, and every other object to an object that is no TCB. -/
structure RingBlind (F : KernelObject → KernelObject) (g : TCB → TCB) : Prop where
  tcb : ∀ t, F (.tcb t) = .tcb (g t)
  notTcb : ∀ o, (∀ t, o ≠ .tcb t) → ∀ t, F o ≠ .tcb t
  nx : ∀ t, (g t).waitNextCode = t.waitNextCode
  pv : ∀ t, (g t).waitPrevCode = t.waitPrevCode
  gn : ∀ t, (g t).runLeadNextCode = t.runLeadNextCode
  gp : ∀ t, (g t).runLeadPrevCode = t.runLeadPrevCode
  prio : ∀ t, (g t).priority = t.priority
  setNx : ∀ t (v : UInt32), g { t with waitNextWord := v } = { g t with waitNextWord := v }
  setPv : ∀ t (v : UInt32), g { t with waitPrevWord := v } = { g t with waitPrevWord := v }
  setGn : ∀ t (v : UInt32), g { t with runLeadNextWord := v } = { g t with runLeadNextWord := v }
  setGp : ∀ t (v : UInt32), g { t with runLeadPrevWord := v } = { g t with runLeadPrevWord := v }
  clear : ∀ t, g { t with waitNextWord := 0, waitPrevWord := 0, runLeadNextWord := 0, runLeadPrevWord := 0 } =
    { g t with waitNextWord := 0, waitPrevWord := 0, runLeadNextWord := 0, runLeadPrevWord := 0 }

/-- A projection that keeps a thread's run leaders and priority and erases its
wait pair.  Run links share the wait pair, so the scheduler-blind projection the
cross-core proofs read through has this shape: a write to the pair, by the run
queue or by a ring, is invisible under it. -/
structure PairBlind (F : KernelObject → KernelObject) (g : TCB → TCB) : Prop where
  tcb : ∀ t, F (.tcb t) = .tcb (g t)
  notTcb : ∀ o, (∀ t, o ≠ .tcb t) → ∀ t, F o ≠ .tcb t
  gn : ∀ t, (g t).runLeadNextCode = t.runLeadNextCode
  gp : ∀ t, (g t).runLeadPrevCode = t.runLeadPrevCode
  prio : ∀ t, (g t).priority = t.priority
  setNx : ∀ t (v : UInt32), g { t with waitNextWord := v } = g t
  setPv : ∀ t (v : UInt32), g { t with waitPrevWord := v } = g t
  setGn : ∀ t (v : UInt32), g { t with runLeadNextWord := v } = { g t with runLeadNextWord := v }
  setGp : ∀ t (v : UInt32), g { t with runLeadPrevWord := v } = { g t with runLeadPrevWord := v }

/-- Two tables agree under the projection `F`. -/
def ProjAgree (F : KernelObject → KernelObject) (o1 o2 : ObjectStore) : Prop :=
  ∀ x : SeLe4n.ObjId, (o1[x]?).map F = (o2[x]?).map F

section ProjAgree

variable {F : KernelObject → KernelObject} {g : TCB → TCB}

private theorem projAgree_tcb (hB : PairBlind F g) {o1 o2 : ObjectStore}
    (hA : ProjAgree F o1 o2) {k : SeLe4n.ObjId} {a : TCB} (h1 : o1[k]? = some (.tcb a)) :
    ∃ b, o2[k]? = some (.tcb b) ∧ g b = g a := by
  have e := hA k
  rw [h1] at e
  cases h2 : o2[k]? with
  | none => rw [h2] at e; cases e
  | some ob =>
      rw [h2] at e
      simp only [Option.map_some, Option.some.injEq, hB.tcb] at e
      cases ob with
      | tcb b =>
          rw [hB.tcb] at e
          injection e with e'
          exact ⟨b, rfl, e'.symm⟩
      | _ => exact absurd e.symm (hB.notTcb _ (fun _ h => KernelObject.noConfusion h) _)

theorem ProjAgree.symm {o1 o2 : ObjectStore} (hA : ProjAgree F o1 o2) : ProjAgree F o2 o1 :=
  fun x => (hA x).symm

theorem ProjAgree.trans {o1 o2 o3 : ObjectStore} (hA : ProjAgree F o1 o2)
    (hB : ProjAgree F o2 o3) : ProjAgree F o1 o3 :=
  fun x => (hA x).trans (hB x)

private theorem projAgree_notTcb (hB : PairBlind F g) {o1 o2 : ObjectStore}
    (hA : ProjAgree F o1 o2) {k : SeLe4n.ObjId} (h1 : ∀ t, o1[k]? ≠ some (.tcb t)) :
    ∀ t, o2[k]? ≠ some (.tcb t) := fun t h2 => by
  obtain ⟨a, h1', _⟩ := projAgree_tcb hB hA.symm h2
  exact h1 a h1'

/-- Two agreeing tables keep every thread's run leaders and priority alike. -/
theorem ProjAgree.leadsAgree (hB : PairBlind F g) {o1 o2 : ObjectStore}
    (hA : ProjAgree F o1 o2) : LeadsAgree o1 o2 := fun k => by
  by_cases hT : ∃ a, o1[k]? = some (.tcb a)
  · obtain ⟨a, h1⟩ := hT
    obtain ⟨b, h2, e⟩ := projAgree_tcb hB hA h1
    exact .inr ⟨a, b, h1, h2, by rw [← hB.gn b, e, hB.gn], by rw [← hB.gp b, e, hB.gp],
      by rw [← hB.prio b, e, hB.prio]⟩
  · have h1 : ∀ t, o1[k]? ≠ some (.tcb t) := fun t h => hT ⟨t, h⟩
    exact .inl ⟨h1, projAgree_notTcb hB hA h1⟩

/-- A write that commutes with `g` keeps two tables in agreement. -/
theorem ProjAgree.writeTcb (hB : PairBlind F g) {o1 o2 : ObjectStore} (hA : ProjAgree F o1 o2)
    (k : Word) {w : TCB → TCB} (hw : ∀ a b, g a = g b → g (w a) = g (w b)) :
    ProjAgree F (WaitRing.writeTcb o1 k w) (WaitRing.writeTcb o2 k w) := by
  intro x
  unfold WaitRing.writeTcb
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk]; exact hA x
  rw [ite_eq_right hk, ite_eq_right hk, ObjectStore.getElem?_mapValueAt,
    ObjectStore.getElem?_mapValueAt]
  split
  · by_cases hT : ∃ a, o1[x]? = some (.tcb a)
    · obtain ⟨a, h1⟩ := hT
      obtain ⟨b, h2, e⟩ := projAgree_tcb hB hA h1
      rw [h1, h2]; simp only [Option.map_some, hB.tcb, hw a b e.symm]
    · have h1 : ∀ t, o1[x]? ≠ some (.tcb t) := fun t h => hT ⟨t, h⟩
      have h2 := projAgree_notTcb hB hA h1
      have hid : ∀ u : Option KernelObject, (∀ t, u ≠ some (.tcb t)) →
          u.map (fun x => match x with
            | .tcb x => .tcb (w x)
            | obj => obj) = u := by
        intro u hu
        cases u with
        | none => rfl
        | some ob => cases ob <;> first | exact absurd rfl (hu _) | rfl
      rw [hid _ h1, hid _ h2]; exact hA x
  · exact hA x

/-- A write the projection cannot see leaves a table agreeing with itself. -/
theorem projAgree_writeTcb_self (hB : PairBlind F g) (o : ObjectStore) (k : Word)
    {w : TCB → TCB} (hw : ∀ a, g (w a) = g a) : ProjAgree F o (WaitRing.writeTcb o k w) := by
  intro x
  unfold WaitRing.writeTcb
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
  rw [ite_eq_right hk, ObjectStore.getElem?_mapValueAt]
  split
  · cases o[x]? with
    | none => rfl
    | some ob => cases ob <;> simp [hB.tcb, hw]
  · rfl

theorem projAgree_setNx_self (hB : PairBlind F g) (o : ObjectStore) (k v : Word) :
    ProjAgree F o (WaitRing.setNx o k v) :=
  projAgree_writeTcb_self hB o k fun a => hB.setNx a _
theorem projAgree_setPv_self (hB : PairBlind F g) (o : ObjectStore) (k v : Word) :
    ProjAgree F o (WaitRing.setPv o k v) :=
  projAgree_writeTcb_self hB o k fun a => hB.setPv a _

/-- The main-ring splice writes wait pairs alone, so the projection cannot see it. -/
theorem projAgree_spliceMainO_self (hB : PairBlind F g) (o : ObjectStore) (t b : Word) :
    ProjAgree F o (WaitRing.spliceMainO o t b) := by
  unfold WaitRing.spliceMainO
  exact (((projAgree_setNx_self hB _ _ _).trans (projAgree_setNx_self hB _ _ _)).trans
    (projAgree_setPv_self hB _ _ _)).trans (projAgree_setPv_self hB _ _ _)

theorem ProjAgree.setGn (hB : PairBlind F g) {o1 o2 : ObjectStore} (hA : ProjAgree F o1 o2)
    (k v : Word) : ProjAgree F (WaitRing.setGn o1 k v) (WaitRing.setGn o2 k v) :=
  hA.writeTcb hB k fun a b e => by rw [hB.setGn a v.toUInt32, hB.setGn b v.toUInt32, e]
theorem ProjAgree.setGp (hB : PairBlind F g) {o1 o2 : ObjectStore} (hA : ProjAgree F o1 o2)
    (k v : Word) : ProjAgree F (WaitRing.setGp o1 k v) (WaitRing.setGp o2 k v) :=
  hA.writeTcb hB k fun a b e => by rw [hB.setGp a v.toUInt32, hB.setGp b v.toUInt32, e]

theorem ProjAgree.spliceMainO (hB : PairBlind F g) {o1 o2 : ObjectStore}
    (hA : ProjAgree F o1 o2) (t b : Word) :
    ProjAgree F (WaitRing.spliceMainO o1 t b) (WaitRing.spliceMainO o2 t b) :=
  ((projAgree_spliceMainO_self hB o1 t b).symm.trans hA).trans (projAgree_spliceMainO_self hB o2 t b)

theorem ProjAgree.spliceLeaderO (hB : PairBlind F g) {o1 o2 : ObjectStore}
    (hA : ProjAgree F o1 o2) (t b : Word) :
    ProjAgree F (WaitRing.spliceLeaderO o1 t b) (WaitRing.spliceLeaderO o2 t b) := by
  unfold WaitRing.spliceLeaderO
  rw [(hA.leadsAgree hB).tcbWordAt (f := TCB.runLeadPrevCode) (fun _ _ _ e => e) b]
  exact (((hA.setGn hB _ _).setGn hB _ _).setGp hB _ _).setGp hB _ _

/-- The link-in carries the agreement when the two tables agree on the one pair
it reads, the join point's predecessor, which decides whether a new run of the
leader ring begins. -/
theorem ProjAgree.insertLinks (hB : PairBlind F g) {o1 o2 : ObjectStore}
    (hA : ProjAgree F o1 o2) (h t b : Word)
    (hJ : h ≠ 0 → WaitRing.tcbWordAt o2 TCB.waitPrevCode (if b ≠ 0 then b else h) =
      WaitRing.tcbWordAt o1 TCB.waitPrevCode (if b ≠ 0 then b else h)) :
    ProjAgree F (WaitRing.insertLinks o1 h t b) (WaitRing.insertLinks o2 h t b) := by
  have hL := hA.leadsAgree hB
  have hm : ∀ c, ProjAgree F (WaitRing.spliceMainO o1 t c) (WaitRing.spliceMainO o2 t c) :=
    fun c => hA.spliceMainO hB t c
  have hl : ∀ c, ProjAgree F (WaitRing.spliceLeaderO (WaitRing.spliceMainO o1 t c) t c)
      (WaitRing.spliceLeaderO (WaitRing.spliceMainO o2 t c) t c) :=
    fun c => (hm c).spliceLeaderO hB t c
  have hp : ∀ c, WaitRing.tcbWordAt o2 TCB.waitPrevCode c = WaitRing.tcbWordAt o1 TCB.waitPrevCode c →
      (WaitRing.prioAt o1 (WaitRing.tcbWordAt o1 TCB.waitPrevCode c) = WaitRing.prioAt o1 t ↔
      WaitRing.prioAt o2 (WaitRing.tcbWordAt o2 TCB.waitPrevCode c) = WaitRing.prioAt o2 t) :=
    fun c hc => by simp only [hc, hL.prioAt]
  unfold WaitRing.insertLinks
  by_cases h0 : h = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    refine ((?_ : ProjAgree F _ _).setGn hB _ _).setGp hB _ _
    exact (((projAgree_setNx_self hB _ _ _).trans (projAgree_setPv_self hB _ _ _)).symm.trans
      hA).trans ((projAgree_setNx_self hB _ _ _).trans (projAgree_setPv_self hB _ _ _))
  rw [ite_eq_right h0, ite_eq_right h0]
  have hJ' := hJ h0
  by_cases hb : b ≠ 0
  · rw [ite_eq_left hb] at hJ'
    rw [ite_eq_left hb, ite_eq_left hb]
    by_cases hbh : b = h
    · rw [ite_eq_left hbh, ite_eq_left hbh]; exact hl b
    · rw [ite_eq_right hbh, ite_eq_right hbh]
      by_cases e : WaitRing.prioAt o1 (WaitRing.tcbWordAt o1 TCB.waitPrevCode b) = WaitRing.prioAt o1 t
      · rw [ite_eq_left e, ite_eq_left ((hp b hJ').mp e)]; exact hm b
      · rw [ite_eq_right e, ite_eq_right (fun e' => e ((hp b hJ').mpr e'))]; exact hl b
  · rw [ite_eq_right hb] at hJ'
    rw [ite_eq_right hb, ite_eq_right hb]
    by_cases e : WaitRing.prioAt o1 (WaitRing.tcbWordAt o1 TCB.waitPrevCode h) = WaitRing.prioAt o1 t
    · rw [ite_eq_left e, ite_eq_left ((hp h hJ').mp e)]; exact hm h
    · rw [ite_eq_right e, ite_eq_right (fun e' => e ((hp h hJ').mpr e'))]; exact hl h

end ProjAgree

end SeLe4n.Kernel.WaitRing
