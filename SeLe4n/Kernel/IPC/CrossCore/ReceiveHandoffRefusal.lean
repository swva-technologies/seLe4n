/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveRefusal
import SeLe4n.Kernel.Scheduler.ReplyWaitersOps

/-!
# The rendezvous hand-off's refusal, read before the receive writes

WS-SX SX53.3 (checks-first): the receive leg's hand-off donation runs on the
state the receive left.  What it reads there -- each thread's IPC state,
scheduling-context binding and reply link, each scheduling context, each reply
object, and which kind of object stands at each id (`handoffReadsKept`) -- the
receive writes only at the dequeued caller, its reply object and the receiver,
so the hand-off's refusal is read off the receive's entry state.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- The part of an object the hand-off reads: a thread's IPC state, binding and
reply link, a scheduling context or reply whole, anything else by kind. -/
def handoffView : KernelObject →
    ((ThreadIpcState × SchedContextBinding × Option SeLe4n.ReplyId) ⊕ SchedContext ⊕ Reply) ⊕
      KernelObjectType
  | .tcb t => .inl (.inl (t.ipcState, t.schedContextBinding, t.replyObject))
  | .schedContext sc => .inl (.inr (.inl sc))
  | .reply r => .inl (.inr (.inr r))
  | o => .inr o.objectType

/-- Two states agree on every object the hand-off reads. -/
abbrev handoffReadsKept (s' s : SystemState) : Prop :=
  ∀ x : SeLe4n.ObjId, (s'.objects[x]?).map handoffView = (s.objects[x]?).map handoffView

theorem handoffReadsKept.refl (s : SystemState) : handoffReadsKept s s := fun _ => rfl

theorem handoffReadsKept.trans {a b c : SystemState} (h₂ : handoffReadsKept c b)
    (h₁ : handoffReadsKept b a) : handoffReadsKept c a := fun x => (h₂ x).trans (h₁ x)

theorem handoffReadsKept_of_objects_eq {s' s : SystemState} (h : s'.objects = s.objects) :
    handoffReadsKept s' s := fun x => by rw [h]

theorem handoffReadsKept_storedState {st : SystemState} {k : SeLe4n.ObjId} {o o0 : KernelObject}
    (h0 : st.objects[k]? = some o0) (hV : handoffView o = handoffView o0) :
    handoffReadsKept (storedState k o st) st := by
  intro x
  rw [storedState_getElem?]
  by_cases hE : k = x
  · subst hE; simp only [beq_self_eq_true, ↓reduceIte, h0, Option.map_some, hV]
  · simp only [beq_iff_eq, hE, ↓reduceIte]

theorem handoffReadsKept.kinds {s' s : SystemState} (h : handoffReadsKept s' s) : kindsAgree s' s := by
  intro x
  have hx := h x
  cases h1 : s'.objects[x]? with
  | none => rw [h1] at hx; cases h2 : s.objects[x]? <;> simp_all
  | some o' =>
    cases h2 : s.objects[x]? with
    | none => rw [h1, h2] at hx; cases hx
    | some o =>
      rw [h1, h2] at hx
      simp only [Option.map_some, Option.some.injEq] at hx ⊢
      cases o' <;> cases o <;> first | rfl | (simp only [handoffView] at hx; cases hx)

/-- A thread write by `mapTcbInPlace` that keeps what the hand-off reads of a
thread keeps what it reads. -/
theorem mapTcbInPlace_handoffReadsKept (st : SystemState) (t : SeLe4n.ThreadId) {g : TCB → TCB}
    (hg : ∀ x, handoffView (.tcb (g x)) = handoffView (.tcb x)) :
    handoffReadsKept (st.mapTcbInPlace t g) st := by
  intro x
  rw [SystemState.objects_mapTcbInPlace]
  split
  · cases st.objects[x]? with
    | none => rfl
    | some o => cases o <;> simp only [Option.map_some, KernelObject.mapTcb, hg]
  · rfl

theorem updateTcbAtCode_handoffReadsKept (st : SystemState) (k : Nat) {g : TCB → TCB}
    (hg : ∀ x, handoffView (.tcb (g x)) = handoffView (.tcb x)) :
    handoffReadsKept (st.updateTcbAtCode k g) st := by
  unfold SystemState.updateTcbAtCode
  split
  · exact .refl _
  · exact mapTcbInPlace_handoffReadsKept _ _ hg

/-- **Linking a reply waiter keeps what the hand-off reads**: it writes only
reply-waiter links. -/
theorem linkReplyWaiter_handoffReadsKept (st : SystemState) (w s : SeLe4n.ThreadId) :
    handoffReadsKept (st.linkReplyWaiter w s) st := by
  unfold SystemState.linkReplyWaiter
  dsimp only
  have h1 := mapTcbInPlace_handoffReadsKept st w
    (g := fun x => { x with replyWaiterPrevCode := 0, replyWaiterNextCode := st.replyHeadCode s })
    (fun _ => rfl)
  have h2 := updateTcbAtCode_handoffReadsKept (st.mapTcbInPlace w fun x =>
      { x with replyWaiterPrevCode := 0, replyWaiterNextCode := st.replyHeadCode s })
    (st.replyHeadCode s) (g := fun x => { x with replyWaiterPrevCode := LinkedQueue.code w })
    (fun _ => rfl)
  exact (mapTcbInPlace_handoffReadsKept _ s (g := fun x => { x with
    replyWaitersHeadCode := LinkedQueue.code w, replyWaitersCount := x.replyWaitersCount + 1 })
    (fun _ => rfl)).trans (h2.trans h1)

end SeLe4n.Kernel
