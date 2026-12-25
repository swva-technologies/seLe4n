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
def view (o : ObjectStore) (h : Word) : St where
  nx := tcbWordAt o TCB.waitNextCode
  pv := tcbWordAt o TCB.waitPrevCode
  gn := tcbWordAt o TCB.runLeadNextCode
  gp := tcbWordAt o TCB.runLeadPrevCode
  prio := prioAt o
  head := h

/-- A nonzero word naming a TCB: what every queue member is. -/
def Live (o : ObjectStore) (k : Word) : Prop := k ≠ 0 ∧ ∃ x, o[keyOf k]? = some (.tcb x)

/-! ## One field written -/

/-- Rewrite the TCB that `k` names through `g`, in its slot; nothing for `0` or
for a key that names no TCB. -/
@[inline] def writeTcb (o : ObjectStore) (k : Word) (g : TCB → TCB) : ObjectStore :=
  if k = 0 then o
  else o.mapValueAt (keyOf k) fun
    | .tcb x => .tcb (g x)
    | obj => obj

@[inline] def setNx (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with waitNextCode := v }
@[inline] def setPv (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with waitPrevCode := v }
@[inline] def setGn (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with runLeadNextCode := v }
@[inline] def setGp (o : ObjectStore) (k v : Word) : ObjectStore :=
  writeTcb o k fun x => { x with runLeadPrevCode := v }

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

theorem Agrees.setNx {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word) :
    Agrees (WaitRing.setNx o k v) { s with nx := upd s.nx k v } := by
  have hl : ∀ y, Live (WaitRing.setNx o k v) y → Live o y := fun _ hy => live_writeTcb.mp hy
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have hy' := hl y hy
    show upd s.nx k v y = _
    unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb _ hy']
    obtain ⟨_, x, hx⟩ := hy'
    by_cases e : y = k
    · subst e; rw [ite_eq_left rfl, hx, upd_same]
    · rw [ite_eq_right e, upd_ne _ _ e, ha.nx y (hl y hy)]
  · unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb_of (f := TCB.waitPrevCode) (by intro _; rfl)]; exact ha.pv y (hl y hy)
  · unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadNextCode) (by intro _; rfl)]; exact ha.gn y (hl y hy)
  · unfold WaitRing.setNx
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadPrevCode) (by intro _; rfl)]; exact ha.gp y (hl y hy)
  · unfold WaitRing.setNx
    rw [prioAt_writeTcb (by intro _; rfl) y]; exact ha.prio y (hl y hy)

theorem Agrees.setPv {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word) :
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
    · subst e; rw [ite_eq_left rfl, hx, upd_same]
    · rw [ite_eq_right e, upd_ne _ _ e, ha.pv y (hl y hy)]
  · unfold WaitRing.setPv
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadNextCode) (by intro _; rfl)]; exact ha.gn y (hl y hy)
  · unfold WaitRing.setPv
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadPrevCode) (by intro _; rfl)]; exact ha.gp y (hl y hy)
  · unfold WaitRing.setPv
    rw [prioAt_writeTcb (by intro _; rfl) y]; exact ha.prio y (hl y hy)

theorem Agrees.setGn {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word) :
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
    · subst e; rw [ite_eq_left rfl, hx, upd_same]
    · rw [ite_eq_right e, upd_ne _ _ e, ha.gn y (hl y hy)]
  · unfold WaitRing.setGn
    rw [tcbWordAt_writeTcb_of (f := TCB.runLeadPrevCode) (by intro _; rfl)]; exact ha.gp y (hl y hy)
  · unfold WaitRing.setGn
    rw [prioAt_writeTcb (by intro _; rfl) y]; exact ha.prio y (hl y hy)

theorem Agrees.setGp {o : ObjectStore} {s : St} (ha : Agrees o s) (k v : Word) :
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
    · subst e; rw [ite_eq_left rfl, hx, upd_same]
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
    (hb : Live o b) (t : Word) : Agrees (spliceMainO o t b) (WaitRing.spliceMain s t b) := by
  unfold spliceMainO WaitRing.spliceMain
  rw [ha.pv b hb]
  exact (((ha.setNx _ t).setNx t b).setPv b t).setPv t _

theorem Agrees.spliceLeader {o : ObjectStore} {s : St} (ha : Agrees o s) {b : Word}
    (hb : Live o b) (t : Word) : Agrees (spliceLeaderO o t b) (WaitRing.spliceLeader s t b) := by
  unfold spliceLeaderO WaitRing.spliceLeader
  rw [ha.gp b hb]
  exact (((ha.setGn _ t).setGn t b).setGp b t).setGp t _

/-! ## Insert -/

/-- The walk over the run leaders as the table holds them: the first leader
below priority `p`, `0` when the walk comes back round to `start` first. -/
def walkO (o : ObjectStore) (p : Nat) (start : Word) : Nat → Word → Word
  | 0, _ => 0
  | fuel + 1, cur =>
      if prioAt o cur < p then cur
      else if tcbWordAt o TCB.runLeadNextCode cur = start then 0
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
      · show _ = (if tcbWordAt o TCB.runLeadNextCode cur = start then _ else _ : Option Word).getD 0
        split
        · rfl
        · exact walkO_eq o h p start fuel _

/-- Where `t` joins the queue whose first waiter is `h`: before the first run
leader below its priority, or at the back (`0`). -/
@[inline] def insertPoint (o : ObjectStore) (h t : Word) : Word :=
  walkO o (prioAt o t) h maxPrio h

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
    (hq : ∀ x ∈ q, Live o x) (t : Word) :
    Agrees (insertLinks o h t (insertPoint o h t)) (WaitRing.insert (WaitRing.view o h) t) ∧
      (WaitRing.insert (WaitRing.view o h) t).head = insertHead h t (insertPoint o h t) := by
  have hv := Agrees.view o h
  have hh : h = q.headD 0 := hi.head
  unfold WaitRing.insert insertLinks insertHead
  by_cases h0 : h = 0
  · have : (WaitRing.view o h).head = 0 := h0
    rw [this, ite_eq_left rfl, ite_eq_left h0, ite_eq_left (Or.inl h0)]
    exact ⟨((((hv.setNx t t).setPv t t).setGn t t).setGp t t).withHead t, rfl⟩
  have hvh : (WaitRing.view o h).head = h := rfl
  rw [hvh, ite_eq_right h0, ite_eq_right h0]
  have hqne : q ≠ [] := by
    intro e; subst e; exact h0 hh
  have hhl : Live o h := hq h (by
    cases q with
    | nil => exact absurd rfl hqne
    | cons a r => simp [hh])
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
      · simp only [hbh, ite_true, or_true]
        exact ⟨((hv.spliceMain (hbh ▸ hbl) t).spliceLeader (hbh ▸ hml) t).withHead t, trivial⟩
      · simp only [hbh, ite_false, h0, or_self]
        show Agrees (if prioAt o (tcbWordAt o TCB.waitPrevCode b) = prioAt o t then _ else _)
          (if prioAt o (tcbWordAt o TCB.waitPrevCode b) = prioAt o t then _ else _) ∧ _
        split
        · exact ⟨hv.spliceMain hbl t, by split <;> rfl⟩
        · exact ⟨(hv.spliceMain hbl t).spliceLeader hml t, by split <;> rfl⟩
  | none =>
      simp only [Option.getD_none] at hP
      have hml : Live (spliceMainO o t h) h := live_spliceMainO.mpr hhl
      have h0' : ¬ (0 : Word) = h := fun e => h0 e.symm
      rw [hP]
      simp only [ne_eq, not_true_eq_false, ite_false, h0, h0', or_self]
      show Agrees (if prioAt o (tcbWordAt o TCB.waitPrevCode h) = prioAt o t then _ else _)
        (if prioAt o (tcbWordAt o TCB.waitPrevCode h) = prioAt o t then _ else _) ∧ _
      split
      · exact ⟨hv.spliceMain hhl t, by split <;> rfl⟩
      · exact ⟨(hv.spliceMain hhl t).spliceLeader hml t, by split <;> rfl⟩

/-! ## Remove -/

/-- `removeLeader`: `t` leaves the ring of run leaders. -/
@[inline] def removeLeaderO (o : ObjectStore) (t : Word) : ObjectStore :=
  let g := tcbWordAt o TCB.runLeadPrevCode t
  let n := tcbWordAt o TCB.runLeadNextCode t
  setGp (setGn o g n) n g

/-- `leaderFix`: when `t` leads its run, its successor in the run takes over or
the run ends. -/
def leaderFixO (o : ObjectStore) (h t : Word) : ObjectStore :=
  let n := tcbWordAt o TCB.waitNextCode t
  if t = h ∨ prioAt o (tcbWordAt o TCB.waitPrevCode t) ≠ prioAt o t then
    if n ≠ h ∧ prioAt o n = prioAt o t then removeLeaderO (spliceLeaderO o n t) t
    else removeLeaderO o t
  else o

/-- `removeLink`: `t` leaves the ring of waiters. -/
@[inline] def removeLinkO (o : ObjectStore) (t : Word) : ObjectStore :=
  let p := tcbWordAt o TCB.waitPrevCode t
  let n := tcbWordAt o TCB.waitNextCode t
  setPv (setNx o p n) n p

/-- The link writes of `t` leaving the queue whose first waiter is `h`, from
anywhere in it, in constant time.  The last waiter leaving writes nothing: the
queue's word goes to `0` (`removeHead`). -/
def removeLinks (o : ObjectStore) (h t : Word) : ObjectStore :=
  if tcbWordAt o TCB.waitNextCode t = t then o else removeLinkO (leaderFixO o h t) t

/-- The queue's word once `t` leaves it. -/
@[inline] def removeHead (o : ObjectStore) (h t : Word) : Word :=
  let n := tcbWordAt o TCB.waitNextCode t
  if n = t then 0 else if t = h then n else h

theorem live_removeLeaderO {o : ObjectStore} {t y : Word} :
    Live (removeLeaderO o t) y ↔ Live o y := by
  simp only [removeLeaderO, live_setGn, live_setGp]

theorem live_leaderFixO {o : ObjectStore} {h t y : Word} :
    Live (leaderFixO o h t) y ↔ Live o y := by
  unfold leaderFixO
  split
  · dsimp only
    split
    · simp only [live_removeLeaderO, live_spliceLeaderO]
    · exact live_removeLeaderO
  · exact Iff.rfl

theorem live_removeLinks {o : ObjectStore} {h t y : Word} :
    Live (removeLinks o h t) y ↔ Live o y := by
  unfold removeLinks removeLinkO
  split
  · exact Iff.rfl
  · simp only [live_setNx, live_setPv, live_leaderFixO]

theorem Agrees.removeLeader {o : ObjectStore} {s : St} (ha : Agrees o s) {t : Word}
    (ht : Live o t) : Agrees (removeLeaderO o t) (WaitRing.removeLeader s t) := by
  unfold removeLeaderO WaitRing.removeLeader
  rw [ha.gp t ht, ha.gn t ht]
  exact (ha.setGn _ _).setGp _ _

theorem Agrees.removeLink {o : ObjectStore} {s : St} (ha : Agrees o s) {t : Word}
    (ht : Live o t) : Agrees (removeLinkO o t) (WaitRing.removeLink s t) := by
  unfold removeLinkO WaitRing.removeLink
  rw [ha.pv t ht, ha.nx t ht]
  exact (ha.setNx _ _).setPv _ _

theorem Agrees.remove {o : ObjectStore} {h t : Word} (ht : Live o t) :
    Agrees (removeLinks o h t) (WaitRing.remove (WaitRing.view o h) t) ∧
      (WaitRing.remove (WaitRing.view o h) t).head = removeHead o h t := by
  have hv := Agrees.view o h
  unfold WaitRing.remove removeLinks removeHead
  show Agrees (if tcbWordAt o TCB.waitNextCode t = t then _ else _)
    (if tcbWordAt o TCB.waitNextCode t = t then _ else _) ∧ _
  by_cases hn : tcbWordAt o TCB.waitNextCode t = t
  · have hn' : (WaitRing.view o h).nx t = t := hn
    simp only [hn, hn', ite_true]
    exact ⟨hv.withHead 0, trivial⟩
  · have hn' : ¬ (WaitRing.view o h).nx t = t := hn
    simp only [hn, hn', ite_false]
    refine ⟨?_, rfl⟩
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
        · exact (hv.spliceLeader ht _).removeLeader (live_spliceLeaderO.mpr ht)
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

theorem prioAt_lt_maxPrio (o : ObjectStore) (t : Word) : prioAt o t < maxPrio := by
  unfold prioAt maxPrio
  split
  · exact UInt8.toNat_lt _
  · decide

/-- **Insert, in the table.**  `t` joins behind every waiter of its priority
or higher and ahead of every lower one; the table then holds that queue. -/
theorem insert_inv {o : ObjectStore} {h t : Word} {q : List Word} (hi : Inv (view o h) q)
    (hq : ∀ x ∈ q, Live o x) (ht : Live o t) (htq : t ∉ q) :
    ∃ l1 l2, q = l1 ++ l2 ∧ (∀ x ∈ l1, ¬ prioAt o x < prioAt o t) ∧
      (∀ x ∈ l2, prioAt o x < prioAt o t) ∧
      Inv (view (insertLinks o h t (insertPoint o h t)) (insertHead h t (insertPoint o h t)))
        (l1 ++ t :: l2) := by
  obtain ⟨l1, l2, hq', h1, h2, hinv⟩ :=
    insert_spec (view o h) q t hi htq ht.1 (prioAt_lt_maxPrio o t)
  obtain ⟨ha, hhd⟩ := Agrees.insert hi hq t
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
  refine ⟨l1, l2, hq', hinv.ofAgrees ha hhd fun x hx => live_removeLinks.mpr (hq x ?_)⟩
  rw [hq']; simp only [List.mem_append, List.mem_cons] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inr hx)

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

theorem LinkRewrite.removeLinks (o : ObjectStore) (h t : Word) :
    LinkRewrite o (removeLinks o h t) := by
  have hfix : LinkRewrite o (leaderFixO o h t) := by
    unfold leaderFixO
    split
    · dsimp only
      split
      · exact (LinkRewrite.spliceLeaderO _ _ _).trans (.removeLeaderO _ _)
      · exact .removeLeaderO _ _
    · exact .refl o
  unfold WaitRing.removeLinks removeLinkO
  split
  · exact .refl o
  · exact (hfix.trans (.setNx _ _ _)).trans (.setPv _ _ _)

/-- The objects a link rewrite keeps are kept wherever no TCB stands. -/
theorem LinkRewrite.non_tcb {o o' : ObjectStore} (h : LinkRewrite o o') {k : SeLe4n.ObjId}
    (hk : ∀ t, o[k]? ≠ some (.tcb t)) : o'[k]? = o[k]? := by
  rcases h.2.2 k with e | ⟨t, _, ht, _, _⟩
  · exact e
  · exact absurd ht (hk t)

end SeLe4n.Kernel.WaitRing
