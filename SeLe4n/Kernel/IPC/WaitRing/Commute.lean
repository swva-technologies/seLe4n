-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.WaitRing.Store

/-! # Ring writes commute with a ring-blind rewrite of one slot

WS-WQ.  A rewrite of one object slot through a projection the ring cannot see
through (`RingBlind F g`: a TCB rewritten by `g`, which keeps the ring fields
and the priority and commutes with every link write) changes no ring read,
and commutes with every ring write: the walk, the insertion and the removal
read the same words and write the same fields either side of it.  The
answer a reply writes into a caller's saved registers is such a rewrite, so
the receive side's queue writes and the answer may run in either order. -/

namespace SeLe4n.Kernel.WaitRing

open SeLe4n.Model

section Commute

variable {F : KernelObject → KernelObject} {g : TCB → TCB}

/-- A ring field reads the same after the slot rewrite. -/
theorem tcbWordAt_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    {fld : TCB → UInt64} (hf : ∀ t, fld (g t) = fld t) (x : Word) :
    tcbWordAt (o.mapValueAt k F) fld x = tcbWordAt o fld x := by
  unfold tcbWordAt
  rw [ObjectStore.getElem?_mapValueAt]
  by_cases hk : (k == keyOf x) = true
  · rw [ite_eq_left hk]
    cases h : o[keyOf x]? with
    | none => rfl
    | some ob =>
        cases ob with
        | tcb t => simp only [Option.map_some, hB.tcb, hf]
        | _ =>
            simp only [Option.map_some]
            generalize hFo : F _ = fo
            cases fo with
            | tcb t' => exact absurd hFo (hB.notTcb _ (fun _ h => KernelObject.noConfusion h) t')
            | _ => rfl
  · rw [ite_eq_right hk]

/-- A priority reads the same after the slot rewrite. -/
theorem prioAt_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId) (x : Word) :
    prioAt (o.mapValueAt k F) x = prioAt o x := by
  unfold prioAt
  rw [ObjectStore.getElem?_mapValueAt]
  by_cases hk : (k == keyOf x) = true
  · rw [ite_eq_left hk]
    cases h : o[keyOf x]? with
    | none => rfl
    | some ob =>
        cases ob with
        | tcb t => simp only [Option.map_some, hB.tcb, hB.prio]
        | _ =>
            simp only [Option.map_some]
            generalize hFo : F _ = fo
            cases fo with
            | tcb t' => exact absurd hFo (hB.notTcb _ (fun _ h => KernelObject.noConfusion h) t')
            | _ => rfl
  · rw [ite_eq_right hk]

/-- A TCB write that commutes with `g` commutes with the slot rewrite. -/
theorem writeTcb_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (x : Word) {w : TCB → TCB} (hw : ∀ t, g (w t) = w (g t)) :
    writeTcb (o.mapValueAt k F) x w = (writeTcb o x w).mapValueAt k F := by
  unfold writeTcb
  by_cases hx : x = 0
  · rw [ite_eq_left hx, ite_eq_left hx]
  rw [ite_eq_right hx, ite_eq_right hx]
  by_cases e : keyOf x = k
  · subst e
    rw [ObjectStore.mapValueAt_mapValueAt, ObjectStore.mapValueAt_mapValueAt]
    congr 1
    funext ob
    cases ob with
    | tcb t => simp only [Function.comp, hB.tcb, hw]
    | _ =>
        simp only [Function.comp]
        generalize hFo : F _ = fo
        cases fo with
        | tcb t' => exact absurd hFo (hB.notTcb _ (fun _ h => KernelObject.noConfusion h) t')
        | _ => rfl
  · exact ObjectStore.mapValueAt_comm _ _ _ e

theorem setNx_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId) (x v : Word) :
    setNx (o.mapValueAt k F) x v = (setNx o x v).mapValueAt k F :=
  writeTcb_mapValueAt hB o k x fun t => hB.setNx t v.toUInt32

theorem setPv_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId) (x v : Word) :
    setPv (o.mapValueAt k F) x v = (setPv o x v).mapValueAt k F :=
  writeTcb_mapValueAt hB o k x fun t => hB.setPv t v.toUInt32

theorem setGn_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId) (x v : Word) :
    setGn (o.mapValueAt k F) x v = (setGn o x v).mapValueAt k F :=
  writeTcb_mapValueAt hB o k x fun t => hB.setGn t v.toUInt32

theorem setGp_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId) (x v : Word) :
    setGp (o.mapValueAt k F) x v = (setGp o x v).mapValueAt k F :=
  writeTcb_mapValueAt hB o k x fun t => hB.setGp t v.toUInt32

theorem clearOwnO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId) (x : Word) :
    clearOwnO (o.mapValueAt k F) x = (clearOwnO o x).mapValueAt k F :=
  writeTcb_mapValueAt hB o k x fun t => hB.clear t

theorem spliceMainO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (t b : Word) :
    spliceMainO (o.mapValueAt k F) t b = (spliceMainO o t b).mapValueAt k F := by
  unfold spliceMainO
  simp only [tcbWordAt_mapValueAt hB o k hB.pv, setNx_mapValueAt hB, setPv_mapValueAt hB]

theorem spliceLeaderO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (t b : Word) :
    spliceLeaderO (o.mapValueAt k F) t b = (spliceLeaderO o t b).mapValueAt k F := by
  unfold spliceLeaderO
  simp only [tcbWordAt_mapValueAt hB o k hB.gp, setGn_mapValueAt hB, setGp_mapValueAt hB]

theorem walkO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (p : Nat) (start : Word) :
    ∀ fuel cur, walkO (o.mapValueAt k F) p start fuel cur = walkO o p start fuel cur
  | 0, _ => rfl
  | fuel + 1, cur => by
      unfold walkO
      rw [prioAt_mapValueAt hB, tcbWordAt_mapValueAt hB o k hB.gn,
        walkO_mapValueAt hB o k p start fuel]

theorem insertPoint_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (h t : Word) : insertPoint (o.mapValueAt k F) h t = insertPoint o h t := by
  unfold insertPoint; rw [prioAt_mapValueAt hB, walkO_mapValueAt hB]

theorem headAfterInsert_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (h t : Word) : headAfterInsert (o.mapValueAt k F) h t = headAfterInsert o h t := by
  unfold headAfterInsert; rw [prioAt_mapValueAt hB, prioAt_mapValueAt hB]

theorem removeHead_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (h t : Word) : removeHead (o.mapValueAt k F) h t = removeHead o h t := by
  unfold removeHead; rw [tcbWordAt_mapValueAt hB o k hB.nx]

theorem insertLinks_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (h t b : Word) :
    insertLinks (o.mapValueAt k F) h t b = (insertLinks o h t b).mapValueAt k F := by
  unfold insertLinks
  simp only [prioAt_mapValueAt hB, tcbWordAt_mapValueAt hB o k hB.pv, setNx_mapValueAt hB,
    setPv_mapValueAt hB, setGn_mapValueAt hB, setGp_mapValueAt hB, spliceMainO_mapValueAt hB,
    spliceLeaderO_mapValueAt hB]
  split
  · rfl
  · split
    · split
      · rfl
      · split <;> rfl
    · split <;> rfl

theorem removeLeaderO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (t : Word) : removeLeaderO (o.mapValueAt k F) t = (removeLeaderO o t).mapValueAt k F := by
  unfold removeLeaderO
  simp only [tcbWordAt_mapValueAt hB o k hB.gp, tcbWordAt_mapValueAt hB o k hB.gn,
    setGn_mapValueAt hB, setGp_mapValueAt hB]

theorem replaceLeaderO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (t n : Word) : replaceLeaderO (o.mapValueAt k F) t n = (replaceLeaderO o t n).mapValueAt k F := by
  unfold replaceLeaderO
  simp only [tcbWordAt_mapValueAt hB o k hB.gp, tcbWordAt_mapValueAt hB o k hB.gn,
    setGn_mapValueAt hB, setGp_mapValueAt hB]

theorem leaderFixO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (h t : Word) : leaderFixO (o.mapValueAt k F) h t = (leaderFixO o h t).mapValueAt k F := by
  unfold leaderFixO
  simp only [tcbWordAt_mapValueAt hB o k hB.nx, tcbWordAt_mapValueAt hB o k hB.pv,
    prioAt_mapValueAt hB, replaceLeaderO_mapValueAt hB, removeLeaderO_mapValueAt hB]
  split
  · split <;> rfl
  · rfl

theorem removeLinkO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (t : Word) : removeLinkO (o.mapValueAt k F) t = (removeLinkO o t).mapValueAt k F := by
  unfold removeLinkO
  simp only [tcbWordAt_mapValueAt hB o k hB.pv, tcbWordAt_mapValueAt hB o k hB.nx,
    setNx_mapValueAt hB, setPv_mapValueAt hB]

theorem spliceOutO_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (h t : Word) : spliceOutO (o.mapValueAt k F) h t = (spliceOutO o h t).mapValueAt k F := by
  unfold spliceOutO
  rw [tcbWordAt_mapValueAt hB o k hB.nx, leaderFixO_mapValueAt hB, removeLinkO_mapValueAt hB]
  split <;> rfl

/-- **The removal commutes with a ring-blind slot rewrite.** -/
theorem removeLinks_mapValueAt (hB : RingBlind F g) (o : ObjectStore) (k : SeLe4n.ObjId)
    (h t : Word) : removeLinks (o.mapValueAt k F) h t = (removeLinks o h t).mapValueAt k F := by
  unfold removeLinks
  rw [spliceOutO_mapValueAt hB, clearOwnO_mapValueAt hB]

end Commute

end SeLe4n.Kernel.WaitRing
