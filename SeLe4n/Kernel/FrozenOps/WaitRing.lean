-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.FrozenOps.Core
import SeLe4n.Kernel.IPC.WaitRing.Model

/-!
# The wait ring on the frozen state

WS-WQ: the frozen mirror of `SeLe4n.Kernel.IPC.WaitRing.Store`, write for
write.  A queue is one word, its first waiter; the waiters are linked in a ring
through `waitNextCode`/`waitPrevCode`, highest priority first and FIFO within a
priority, and the first waiter of each run of one priority also sits in a ring
of run leaders through `runLeadNextCode`/`runLeadPrevCode`.  Each function here
is its live namesake with the object table read and written through the frozen
store (`FrozenSystemState.getTcb?`, `frozenMapTcbAt`); the differential suite
holds the two to each other.
-/

namespace SeLe4n.Kernel.FrozenOps

open SeLe4n.Model

/-- A word of the TCB that `k` names, `0` when it names none
(`WaitRing.tcbWordAt`). -/
@[inline] def frozenRingWord (st : FrozenSystemState) (f : TCB → UInt64) (k : UInt64) : UInt64 :=
  match st.getTcb? ⟨k⟩ with
  | some x => f x
  | none => 0

/-- The priority of the TCB that `k` names, `0` when it names none
(`WaitRing.prioAt`). -/
@[inline] def frozenRingPrio (st : FrozenSystemState) (k : UInt64) : Nat :=
  match st.getTcb? ⟨k⟩ with
  | some x => x.priority.val
  | none => 0

/-- Rewrite the TCB that `k` names through `g`; nothing for `0` or for a key
that names no TCB (`WaitRing.writeTcb`). -/
@[inline] def frozenRingWrite (st : FrozenSystemState) (k : UInt64) (g : TCB → TCB) :
    FrozenSystemState :=
  if k = 0 then st else frozenMapTcbAt st ⟨k⟩ g

@[inline] def frozenRingSetNx (st : FrozenSystemState) (k v : UInt64) : FrozenSystemState :=
  frozenRingWrite st k fun x => { x with waitNextCode := v }
@[inline] def frozenRingSetPv (st : FrozenSystemState) (k v : UInt64) : FrozenSystemState :=
  frozenRingWrite st k fun x => { x with waitPrevCode := v }
@[inline] def frozenRingSetGn (st : FrozenSystemState) (k v : UInt64) : FrozenSystemState :=
  frozenRingWrite st k fun x => { x with runLeadNextCode := v }
@[inline] def frozenRingSetGp (st : FrozenSystemState) (k v : UInt64) : FrozenSystemState :=
  frozenRingWrite st k fun x => { x with runLeadPrevCode := v }

/-- `t` goes in the ring of waiters just before `b` (`WaitRing.spliceMainO`). -/
def frozenRingSpliceMain (st : FrozenSystemState) (t b : UInt64) : FrozenSystemState :=
  let p := frozenRingWord st TCB.waitPrevCode b
  frozenRingSetPv (frozenRingSetPv (frozenRingSetNx (frozenRingSetNx st p t) t b) b t) t p

/-- `t` goes in the ring of run leaders just before `b`
(`WaitRing.spliceLeaderO`). -/
def frozenRingSpliceLeader (st : FrozenSystemState) (t b : UInt64) : FrozenSystemState :=
  let g := frozenRingWord st TCB.runLeadPrevCode b
  frozenRingSetGp (frozenRingSetGp (frozenRingSetGn (frozenRingSetGn st g t) t b) b t) t g

/-- The walk over the run leaders: the first leader below priority `p`, `0`
when the walk comes back round to `start` first or meets a leader with no
successor (`WaitRing.walkO`). -/
def frozenRingWalk (st : FrozenSystemState) (p : Nat) (start : UInt64) :
    Nat → UInt64 → UInt64
  | 0, _ => 0
  | fuel + 1, cur =>
      if frozenRingPrio st cur < p then cur
      else if frozenRingWord st TCB.runLeadNextCode cur = start ∨
          frozenRingWord st TCB.runLeadNextCode cur = 0 then 0
      else frozenRingWalk st p start fuel (frozenRingWord st TCB.runLeadNextCode cur)

/-- Where `t` joins the queue whose first waiter is `h`
(`WaitRing.insertPoint`; 256 is `WaitRing.maxPrio`, the number of priorities). -/
@[inline] def frozenRingInsertPoint (st : FrozenSystemState) (h t : UInt64) : UInt64 :=
  frozenRingWalk st (frozenRingPrio st t) h 256 h

/-- The link writes of `t` joining the queue whose first waiter is `h`, before
`b`, or at the back when `b` is `0` (`WaitRing.insertLinks`). -/
def frozenRingInsertLinks (st : FrozenSystemState) (h t b : UInt64) : FrozenSystemState :=
  if h = 0 then
    frozenRingSetGp (frozenRingSetGn (frozenRingSetPv (frozenRingSetNx st t t) t t) t t) t t
  else if b ≠ 0 then
    if b = h then frozenRingSpliceLeader (frozenRingSpliceMain st t b) t b
    else if frozenRingPrio st (frozenRingWord st TCB.waitPrevCode b) = frozenRingPrio st t then
      frozenRingSpliceMain st t b
    else frozenRingSpliceLeader (frozenRingSpliceMain st t b) t b
  else if frozenRingPrio st (frozenRingWord st TCB.waitPrevCode h) = frozenRingPrio st t then
    frozenRingSpliceMain st t h
  else frozenRingSpliceLeader (frozenRingSpliceMain st t h) t h

/-- The queue's word once `t` joins the queue whose first waiter is `h`
(`WaitRing.headAfterInsert`). -/
@[inline] def frozenRingHeadAfterInsert (st : FrozenSystemState) (h t : UInt64) : UInt64 :=
  if h = 0 ∨ frozenRingPrio st h < frozenRingPrio st t then t else h

/-- `t` leaves the ring of run leaders (`WaitRing.removeLeaderO`). -/
def frozenRingRemoveLeader (st : FrozenSystemState) (t : UInt64) : FrozenSystemState :=
  let g := frozenRingWord st TCB.runLeadPrevCode t
  let n := frozenRingWord st TCB.runLeadNextCode t
  frozenRingSetGp (frozenRingSetGn st g n) n g

/-- When `t` leads its run, its successor in the run takes over or the run ends
(`WaitRing.leaderFixO`). -/
def frozenRingLeaderFix (st : FrozenSystemState) (h t : UInt64) : FrozenSystemState :=
  let n := frozenRingWord st TCB.waitNextCode t
  if t = h ∨ frozenRingPrio st (frozenRingWord st TCB.waitPrevCode t) ≠ frozenRingPrio st t then
    if n ≠ h ∧ frozenRingPrio st n = frozenRingPrio st t then
      frozenRingRemoveLeader (frozenRingSpliceLeader st n t) t
    else frozenRingRemoveLeader st t
  else st

/-- `t` leaves the ring of waiters (`WaitRing.removeLinkO`). -/
def frozenRingRemoveLink (st : FrozenSystemState) (t : UInt64) : FrozenSystemState :=
  let p := frozenRingWord st TCB.waitPrevCode t
  let n := frozenRingWord st TCB.waitNextCode t
  frozenRingSetPv (frozenRingSetNx st p n) n p

/-- The link writes of `t` leaving the queue whose first waiter is `h`: its
neighbours close the gap and its own four links go to `0`
(`WaitRing.removeLinks`). -/
def frozenRingRemoveLinks (st : FrozenSystemState) (h t : UInt64) : FrozenSystemState :=
  let st1 := if frozenRingWord st TCB.waitNextCode t = t then st
    else frozenRingRemoveLink (frozenRingLeaderFix st h t) t
  frozenRingWrite st1 t fun x =>
    { x with waitNextCode := 0, waitPrevCode := 0, runLeadNextCode := 0, runLeadPrevCode := 0 }

/-- The queue's word once `t` leaves it (`WaitRing.removeHead`). -/
@[inline] def frozenRingRemoveHead (st : FrozenSystemState) (h t : UInt64) : UInt64 :=
  let n := frozenRingWord st TCB.waitNextCode t
  if h = 0 then 0 else if n = t then 0 else if t = h then n else h

end SeLe4n.Kernel.FrozenOps
