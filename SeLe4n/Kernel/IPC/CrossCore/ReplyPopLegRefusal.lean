/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.EndpointReplyInPlace
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopRefusal

/-!
# The reply leg keeps what the reply's pop reads

WS-SX SX53.3 (checks-first): the reply's writes before its donation pop (the
leg `storeReplyLeg` and the caller off its server's reply waiters) change, of
what the pop reads, only the answered caller's IPC state (made ready) and the
answered reply's caller (cleared), when the answered reply heads a stack.  So
the pop's refusal on the state it runs on is `replyPopRefusalPre?` on the
reply's entry state, and the reply arms refuse there, before any write.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- What the reply's pop reads of one object: a thread's binding (and its IPC
state off the answered caller), a reply's links (and its caller off the
answered reply), a scheduling context whole, any other object's kind. -/
inductive ReplyPopView where
  | tcb (sc owner : Nat) (ipc : Option ThreadIpcState)
  | reply (next : Option ReplyStackLink) (prev : Option SeLe4n.ReplyId) (caller : Option Nat)
  | schedContext (sc : SchedContext)
  | other (ty : KernelObjectType)

/-- The view of the object at `x`, off the answered caller `c` and reply `rid`. -/
noncomputable def replyPopView (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) (x : SeLe4n.ObjId) :
    KernelObject → ReplyPopView
  | .tcb t => .tcb t.scBindingScCode t.scBindingOwnerCode
      (if x = c.toObjId then none else some t.ipcState)
  | .reply r => .reply r.next r.prev (if x = rid.toObjId then none else some r.callerCode)
  | .schedContext sc => .schedContext sc
  | o => .other o.objectType

/-- Two states whose objects agree in that view, everywhere. -/
def LegReadsKept (s' s : SystemState) (c : SeLe4n.ThreadId) (rid : SeLe4n.ReplyId) : Prop :=
  ∀ x, (s'.objects[x]?).map (replyPopView c rid x) = (s.objects[x]?).map (replyPopView c rid x)

namespace LegReadsKept

variable {c : SeLe4n.ThreadId} {rid : SeLe4n.ReplyId}

theorem refl (s : SystemState) : LegReadsKept s s c rid := fun _ => rfl

theorem trans {a b d : SystemState} (h₂ : LegReadsKept d b c rid) (h₁ : LegReadsKept b a c rid) :
    LegReadsKept d a c rid := fun x => (h₂ x).trans (h₁ x)

theorem view_withoutRunLinks (x : SeLe4n.ObjId) (o : KernelObject) :
    replyPopView c rid x o.withoutRunLinks = replyPopView c rid x o := by
  cases o <;> rfl

theorem of_agree {s' s : SystemState} (h : s'.objectsAgreeOffRunLinks s) :
    LegReadsKept s' s c rid := fun x => by
  have := congrArg (Option.map (replyPopView c rid x)) (h x)
  simp only [Option.map_map] at this
  have e : (replyPopView c rid x ∘ KernelObject.withoutRunLinks) = replyPopView c rid x :=
    funext (view_withoutRunLinks x)
  rw [e] at this
  exact this

theorem updateTcb_caller {s : SystemState} {g : TCB → TCB}
    (hg : ∀ t, (g t).scBindingScCode = t.scBindingScCode ∧
      (g t).scBindingOwnerCode = t.scBindingOwnerCode) :
    LegReadsKept (s.updateTcb c g) s c rid := fun x => by
  rw [SystemState.updateTcb_eq_mapTcbInPlace, SystemState.objects_mapTcbInPlace]
  split
  · next hx =>
    have hx' : x = c.toObjId := (eq_of_beq hx).symm
    rw [Option.map_map]
    congr 1; funext o
    cases o with
    | tcb t =>
      simp only [Function.comp, KernelObject.mapTcb, replyPopView, if_pos hx', (hg t).1, (hg t).2]
    | _ => rfl
  · rfl

theorem modifyObject_consumed {s : SystemState}
    (hH : ∀ r, s.objects[rid.toObjId]? = some (.reply r) → ∃ sc, r.next = some (.head sc)) :
    LegReadsKept (s.modifyObject rid.toObjId replyConsumedObject) s c rid := fun x => by
  rw [SystemState.modifyObject_eq_mapValueAt]
  change ((s.objects.mapValueAt rid.toObjId replyConsumedObject)[x]?).map _ = _
  rw [ObjectStore.getElem?_mapValueAt]
  split
  · next hx =>
    have hx' : rid.toObjId = x := eq_of_beq hx
    subst hx'
    cases ho : s.objects[rid.toObjId]? with
    | none => rfl
    | some o =>
      cases o with
      | reply r =>
        obtain ⟨sc, hn⟩ := hH r ho
        simp only [Option.map_some, replyConsumedObject, replyPopView, if_true,
          Reply.consumed, hn]
      | _ => rfl
  · rfl

theorem view_eq_cases {x : SeLe4n.ObjId} {o o' : KernelObject}
    (hv : replyPopView c rid x o' = replyPopView c rid x o) :
    (∃ t t', o = .tcb t ∧ o' = .tcb t' ∧ t'.scBindingScCode = t.scBindingScCode ∧
      t'.scBindingOwnerCode = t.scBindingOwnerCode ∧ (x ≠ c.toObjId → t'.ipcState = t.ipcState)) ∨
    (∃ r r', o = .reply r ∧ o' = .reply r' ∧ r'.next = r.next ∧ r'.prev = r.prev ∧
      (x ≠ rid.toObjId → r'.callerCode = r.callerCode)) ∨
    (∃ sc, o = .schedContext sc ∧ o' = .schedContext sc) ∨
    ((∀ t, o ≠ .tcb t) ∧ (∀ t, o' ≠ .tcb t) ∧ (∀ r, o ≠ .reply r) ∧ (∀ r, o' ≠ .reply r) ∧
      (∀ sc, o ≠ .schedContext sc) ∧ (∀ sc, o' ≠ .schedContext sc) ∧
      o'.objectType = o.objectType) := by
  cases o <;> cases o' <;> simp_all [replyPopView, KernelObject.objectType] <;>
    first
    | (split at hv <;> simp_all)
    | skip

theorem obj_cases {s' s : SystemState} (h : LegReadsKept s' s c rid) (x : SeLe4n.ObjId) :
    (s.objects[x]? = none ∧ s'.objects[x]? = none) ∨
    ∃ o o', s.objects[x]? = some o ∧ s'.objects[x]? = some o' ∧
      replyPopView c rid x o' = replyPopView c rid x o := by
  have := h x
  cases ha : s.objects[x]? with
  | none =>
    rw [ha] at this
    cases hb : s'.objects[x]? with
    | none => exact .inl ⟨rfl, rfl⟩
    | some _ => rw [hb] at this; cases this
  | some o =>
    rw [ha] at this
    cases hb : s'.objects[x]? with
    | none => rw [hb] at this; cases this
    | some o' => rw [hb] at this; exact .inr ⟨o, o', rfl, rfl, Option.some.inj this⟩

/-- **The view, with the answered caller made ready, is everything the pop
reads.** -/
theorem toPop {s' s : SystemState} (h : LegReadsKept s' s c rid)
    (hReady : ∀ x, s'.getTcb? c = some x → x.ipcState = .ready) :
    ReplyPopReadsKept s' s c rid where
  kinds := fun x => by
    rcases h.obj_cases x with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨t, t', rfl, rfl, _⟩ | ⟨r, r', rfl, rfl, _⟩ | ⟨sc, rfl, rfl⟩ |
        ⟨_, _, _, _, _, _, hT⟩
      · rfl
      · rfl
      · rfl
      · simp only [Option.map_some, hT]
  sc := fun y => by
    unfold SystemState.getSchedContext?
    rcases h.obj_cases y.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨t, t', rfl, rfl, _⟩ | ⟨r, r', rfl, rfl, _⟩ | ⟨sc, rfl, rfl⟩ |
        ⟨h1, h2, h3, h4, h5, h6, _⟩
      · rfl
      · rfl
      · rfl
      · split
        · next sc' e => cases e; exact absurd rfl (h6 sc')
        · split
          · next sc' e => cases e; exact absurd rfl (h5 sc')
          · rfl
  bind := fun t => by
    unfold SystemState.getTcb?
    rcases h.obj_cases t.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, e1, e2, _⟩ | ⟨r, r', rfl, rfl, _⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨h1, h2, _⟩
      · simp only [Option.map_some, e1, e2]
      · rfl
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h2 u)
        · split
          · next u e => cases e; exact absurd rfl (h1 u)
          · rfl
  ipc := fun t hne => by
    have hx : t.toObjId ≠ c.toObjId := fun e => hne (SeLe4n.ThreadId.toObjId_injective _ _ e)
    unfold SystemState.getTcb?
    rcases h.obj_cases t.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, _, _, e3⟩ | ⟨r, r', rfl, rfl, _⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨h1, h2, _⟩
      · simp only [Option.map_some, e3 hx]
      · rfl
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h2 u)
        · split
          · next u e => cases e; exact absurd rfl (h1 u)
          · rfl
  ready := hReady
  links := fun r => by
    unfold SystemState.getReply?
    rcases h.obj_cases r.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, _⟩ | ⟨q, q', rfl, rfl, e1, e2, _⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨_, _, h3, h4, _⟩
      · rfl
      · simp only [Option.map_some, e1, e2]
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h4 u)
        · split
          · next u e => cases e; exact absurd rfl (h3 u)
          · rfl
  caller := fun r hne => by
    have hx : r.toObjId ≠ rid.toObjId := fun e => hne (SeLe4n.ReplyId.toObjId_injective _ _ e)
    unfold SystemState.getReply?
    rcases h.obj_cases r.toObjId with ⟨ha, hb⟩ | ⟨o, o', ha, hb, hv⟩
    · rw [ha, hb]
    · rw [ha, hb]
      rcases view_eq_cases hv with ⟨u, u', rfl, rfl, _⟩ | ⟨q, q', rfl, rfl, _, _, e3⟩ |
        ⟨sc, rfl, rfl⟩ | ⟨_, _, h3, h4, _⟩
      · rfl
      · simp only [Option.map_some, Reply.caller, e3 hx]
      · rfl
      · split
        · next u e => cases e; exact absurd rfl (h4 u)
        · split
          · next u e => cases e; exact absurd rfl (h3 u)
          · rfl

end LegReadsKept

end SeLe4n.Kernel
