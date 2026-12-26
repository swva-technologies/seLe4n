-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.WaitRing.Held

/-! # Ring links stay inside one label

A labelling of thread words `lab` is respected by the links when every thread's
four ring links (`waitNextCode`, `waitPrevCode`, `runLeadNextCode`,
`runLeadPrevCode`) are each `0` or a word of the thread's own label
(`LinksLabelled`).  The ring's writes keep it: a removal writes only words
read off the leaving thread and its neighbours (`LinksLabelled.removeLinks`),
and an insertion links the newcomer to the queue's first waiter and the
waiter it joins before, which must carry its label (`LinksLabelled.insertLinks`)
— the walk only ever reaches a leader of its start's label
(`label_walkO`).  This is what lets a queue's writes be hidden from an
observer who cannot see the queue's label, read off one entry's links alone.
-/

namespace SeLe4n.Kernel.WaitRing

open SeLe4n.Model

variable {α : Type} (lab : Word → α)

/-- A link word `v` held at `k`: `0`, or a word of `k`'s label. -/
abbrev LinkIn (k v : Word) : Prop := v = 0 ∨ lab v = lab k

/-- A word of the class `c`: `0`, or a word labelled `c`. -/
abbrev InClass (c : α) (w : Word) : Prop := w = 0 ∨ lab w = c

/-- One thread record's four ring links, each held at `k`. -/
abbrev TcbLinksIn (k : Word) (x : TCB) : Prop :=
  LinkIn lab k x.waitNextCode ∧ LinkIn lab k x.waitPrevCode ∧
    LinkIn lab k x.runLeadNextCode ∧ LinkIn lab k x.runLeadPrevCode

/-- **Every thread's ring links name threads of its own label**, read as the
wait rings hold them (`TCB.ringHeld`): a pair a run queue holds may name
threads of any label, so only a pair a ring holds is bound to the thread's. -/
def LinksLabelled (o : ObjectStore) : Prop :=
  ∀ k x, o[keyOf k]? = some (.tcb x) → TcbLinksIn lab k x.ringHeld


variable {lab}

/-- Links inside a label are inside it as a ring holds them. -/
theorem TcbLinksIn.ringHeld {k : Word} {x : TCB} (h : TcbLinksIn lab k x) :
    TcbLinksIn lab k x.ringHeld := by
  by_cases hH : TCB.Holds x
  · rw [TCB.ringHeld_of_holds hH]; exact h
  · exact ⟨.inl (TCB.ringHeld_waitNextCode_of_not hH),
      .inl (TCB.ringHeld_waitPrevCode_of_not hH), h.2.2.1, h.2.2.2⟩


theorem InClass.linkIn {c : α} {k v : Word} (hk : InClass lab c k) (hv : InClass lab c v)
    (hk0 : k ≠ 0) : LinkIn lab k v := by
  rcases hv with h | h
  · exact .inl h
  · rcases hk with e | e
    · exact absurd e hk0
    · exact .inr (h.trans e.symm)

theorem inClass_of_linkIn {c : α} {k v : Word} (hv : LinkIn lab k v) (hk : lab k = c) :
    InClass lab c v :=
  hv.imp id (fun e => e.trans hk)

/-- What a store respecting the labels reads off a word of class `c` whose
pair a ring holds: four words of class `c`. -/
theorem LinksLabelled.read {o : ObjectStore} (h : LinksLabelled lab o) {c : α} {k : Word}
    (hH : HeldAt o k) (hk : lab k = c) :
    InClass lab c (tcbWordAt o TCB.waitNextCode k) ∧ InClass lab c (tcbWordAt o TCB.waitPrevCode k) ∧
      InClass lab c (tcbWordAt o TCB.runLeadNextCode k) ∧
      InClass lab c (tcbWordAt o TCB.runLeadPrevCode k) := by
  unfold tcbWordAt
  split
  · next x hx =>
    have hx' := h k x hx
    rw [TCB.ringHeld_of_holds (hH x hx)] at hx'
    obtain ⟨h1, h2, h3, h4⟩ := hx'
    exact ⟨inClass_of_linkIn h1 hk, inClass_of_linkIn h2 hk, inClass_of_linkIn h3 hk,
      inClass_of_linkIn h4 hk⟩
  · exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩

/-- The run-leader pair belongs to the wait rings alone, so its words are of
the thread's class whoever holds the shared pair. -/
theorem LinksLabelled.readLead {o : ObjectStore} (h : LinksLabelled lab o) {c : α} {k : Word}
    (hk : lab k = c) :
    InClass lab c (tcbWordAt o TCB.runLeadNextCode k) ∧
      InClass lab c (tcbWordAt o TCB.runLeadPrevCode k) := by
  unfold tcbWordAt
  split
  · next x hx =>
    obtain ⟨-, -, h3, h4⟩ := h k x hx
    exact ⟨inClass_of_linkIn h3 hk, inClass_of_linkIn h4 hk⟩
  · exact ⟨.inl rfl, .inl rfl⟩

/-- A write that keeps a thread's IPC state and run core keeps whether a ring
holds its pair. -/
theorem HeldAt.writeTcb {o : ObjectStore} {j k : Word} (hH : HeldAt o j) {g : TCB → TCB}
    (hg : ∀ x, (g x).ipcState = x.ipcState ∧ (g x).runCoreCode = x.runCoreCode) :
    HeldAt (writeTcb o k g) j := by
  intro x hx
  rw [writeTcb_get] at hx
  split at hx
  · cases hy : o[keyOf j]? with
    | none => rw [hy] at hx; cases hx
    | some obj =>
      rw [hy] at hx
      cases obj with
      | tcb x0 =>
        simp only [Option.map_some, Option.some.injEq, KernelObject.tcb.injEq] at hx
        subst hx
        obtain ⟨h1, h2⟩ := hg x0
        have := hH x0 hy
        unfold TCB.Holds at this ⊢
        rw [h1, h2]; exact this
      | _ => simp only [Option.map_some, Option.some.injEq, reduceCtorEq] at hx
  · exact hH x hx

theorem HeldAt.setNx {o : ObjectStore} {j k v : Word} (hH : HeldAt o j) : HeldAt (setNx o k v) j :=
  hH.writeTcb fun _ => ⟨rfl, rfl⟩
theorem HeldAt.setPv {o : ObjectStore} {j k v : Word} (hH : HeldAt o j) : HeldAt (setPv o k v) j :=
  hH.writeTcb fun _ => ⟨rfl, rfl⟩
theorem HeldAt.setGn {o : ObjectStore} {j k v : Word} (hH : HeldAt o j) : HeldAt (setGn o k v) j :=
  hH.writeTcb fun _ => ⟨rfl, rfl⟩
theorem HeldAt.setGp {o : ObjectStore} {j k v : Word} (hH : HeldAt o j) : HeldAt (setGp o k v) j :=
  hH.writeTcb fun _ => ⟨rfl, rfl⟩

/-- A link word that fits is stored unchanged, so it keeps its label. -/
theorem linkIn_narrow {k v : Word} (hv : Fits v) (h : LinkIn lab k v) :
    LinkIn lab k v.toUInt32.toUInt64 := by
  rw [TCB.waitWord_roundTrip hv]; exact h

/-- A thread record rewritten in place keeps the labels when its new links do. -/
theorem LinksLabelled.writeTcb {o : ObjectStore} (h : LinksLabelled lab o) {k : Word}
    {g : TCB → TCB}
    (hg : k ≠ 0 → ∀ x, TcbLinksIn lab k x.ringHeld → TcbLinksIn lab k (g x).ringHeld) :
    LinksLabelled lab (writeTcb o k g) := by
  intro y x hx
  rw [writeTcb_get] at hx
  split at hx
  · next hc =>
    obtain ⟨hk0, rfl⟩ := hc
    cases hy : o[keyOf k]? with
    | none => rw [hy] at hx; cases hx
    | some obj =>
      rw [hy] at hx
      cases obj with
      | tcb x0 =>
        simp only [Option.map_some, Option.some.injEq, KernelObject.tcb.injEq] at hx
        subst hx; exact hg hk0 x0 (h k x0 hy)
      | _ => simp only [Option.map_some, Option.some.injEq, reduceCtorEq] at hx
  · exact h y x hx

theorem LinksLabelled.setNx {o : ObjectStore} (h : LinksLabelled lab o) {k v : Word}
    (hv : Fits v) (hv' : k ≠ 0 → LinkIn lab k v) : LinksLabelled lab (setNx o k v) :=
  h.writeTcb fun hk x hx => by
    by_cases hH : TCB.Holds x
    · rw [TCB.ringHeld_of_holds hH] at hx
      rw [TCB.ringHeld_of_holds (by exact hH)]
      exact ⟨linkIn_narrow hv (hv' hk), hx.2.1, hx.2.2.1, hx.2.2.2⟩
    · obtain ⟨-, -, h3, h4⟩ := hx
      refine ⟨.inl (TCB.ringHeld_waitNextCode_of_not hH),
        .inl (TCB.ringHeld_waitPrevCode_of_not hH), h3, h4⟩

theorem LinksLabelled.setPv {o : ObjectStore} (h : LinksLabelled lab o) {k v : Word}
    (hv : Fits v) (hv' : k ≠ 0 → LinkIn lab k v) : LinksLabelled lab (setPv o k v) :=
  h.writeTcb fun hk x hx => by
    by_cases hH : TCB.Holds x
    · rw [TCB.ringHeld_of_holds hH] at hx
      rw [TCB.ringHeld_of_holds (by exact hH)]
      exact ⟨hx.1, linkIn_narrow hv (hv' hk), hx.2.2.1, hx.2.2.2⟩
    · obtain ⟨-, -, h3, h4⟩ := hx
      refine ⟨.inl (TCB.ringHeld_waitNextCode_of_not hH),
        .inl (TCB.ringHeld_waitPrevCode_of_not hH), h3, h4⟩

theorem LinksLabelled.setGn {o : ObjectStore} (h : LinksLabelled lab o) {k v : Word}
    (hv : Fits v) (hv' : k ≠ 0 → LinkIn lab k v) : LinksLabelled lab (setGn o k v) :=
  h.writeTcb fun hk x hx => by
    by_cases hH : TCB.Holds x
    · rw [TCB.ringHeld_of_holds hH] at hx
      rw [TCB.ringHeld_of_holds (by exact hH)]
      exact ⟨hx.1, hx.2.1, linkIn_narrow hv (hv' hk), hx.2.2.2⟩
    · obtain ⟨-, -, -, h4⟩ := hx
      refine ⟨.inl (TCB.ringHeld_waitNextCode_of_not hH),
        .inl (TCB.ringHeld_waitPrevCode_of_not hH), linkIn_narrow hv (hv' hk), h4⟩

theorem LinksLabelled.setGp {o : ObjectStore} (h : LinksLabelled lab o) {k v : Word}
    (hv : Fits v) (hv' : k ≠ 0 → LinkIn lab k v) : LinksLabelled lab (setGp o k v) :=
  h.writeTcb fun hk x hx => by
    by_cases hH : TCB.Holds x
    · rw [TCB.ringHeld_of_holds hH] at hx
      rw [TCB.ringHeld_of_holds (by exact hH)]
      exact ⟨hx.1, hx.2.1, hx.2.2.1, linkIn_narrow hv (hv' hk)⟩
    · obtain ⟨-, -, h3, -⟩ := hx
      refine ⟨.inl (TCB.ringHeld_waitNextCode_of_not hH),
        .inl (TCB.ringHeld_waitPrevCode_of_not hH), h3, linkIn_narrow hv (hv' hk)⟩

/-- `t` spliced into the waiters before `b`, both of class `c`. -/
theorem LinksLabelled.spliceMainO {o : ObjectStore} (h : LinksLabelled lab o) {c : α}
    {t b : Word} (ht : InClass lab c t) (hb : lab b = c) (hbH : HeldAt o b) (htF : Fits t)
    (hbF : Fits b) : LinksLabelled lab (WaitRing.spliceMainO o t b) := by
  unfold WaitRing.spliceMainO
  have hp := (h.read hbH hb).2.1
  have hb' : InClass lab c b := .inr hb
  exact (((h.setNx htF fun h0 => hp.linkIn ht h0).setNx hbF fun h0 => ht.linkIn hb' h0).setPv
    htF fun h0 => hb'.linkIn ht h0).setPv (tcbWordAt_fits o waitPrevCode_lt b)
    fun h0 => ht.linkIn hp h0

/-- `t` spliced into the run leaders before `b`, both of class `c`. -/
theorem LinksLabelled.spliceLeaderO {o : ObjectStore} (h : LinksLabelled lab o) {c : α}
    {t b : Word} (ht : InClass lab c t) (hb : lab b = c) (htF : Fits t) (hbF : Fits b) :
    LinksLabelled lab (WaitRing.spliceLeaderO o t b) := by
  unfold WaitRing.spliceLeaderO
  have hg := (h.readLead hb).2
  have hb' : InClass lab c b := .inr hb
  exact (((h.setGn htF fun h0 => hg.linkIn ht h0).setGn hbF fun h0 => ht.linkIn hb' h0).setGp
    htF fun h0 => hb'.linkIn ht h0).setGp (tcbWordAt_fits o runLeadPrevCode_lt b)
    fun h0 => ht.linkIn hg h0

/-- **A removal keeps the labels**: every word it writes was read off the
leaving thread or a neighbour, all of the leaving thread's label. -/
theorem HeldAt.leaderFixO {o : ObjectStore} {j : Word} (hH : HeldAt o j) (hd t : Word) :
    HeldAt (_root_.SeLe4n.Kernel.WaitRing.leaderFixO o hd t) j := by
  unfold _root_.SeLe4n.Kernel.WaitRing.leaderFixO replaceLeaderO removeLeaderO
  split
  · dsimp only
    split
    · exact hH.setGn.setGn.setGp.setGp.setGp
    · exact hH.setGn.setGp
  · exact hH

theorem LinksLabelled.removeLinks {o : ObjectStore} (h : LinksLabelled lab o) (hd t : Word)
    (htH : HeldAt o t) : LinksLabelled lab (WaitRing.removeLinks o hd t) := by
  have hc : lab t = lab t := rfl
  have hRL : ∀ o', LinksLabelled lab o' → LinksLabelled lab (removeLeaderO o' t) := by
    intro o' h'
    unfold removeLeaderO
    obtain ⟨hn, hg⟩ := h'.readLead hc
    exact (h'.setGn (tcbWordAt_fits o' runLeadNextCode_lt t) fun h0 => hg.linkIn hn h0).setGp
      (tcbWordAt_fits o' runLeadPrevCode_lt t) fun h0 => hn.linkIn hg h0
  have hLF : LinksLabelled lab (leaderFixO o hd t) := by
    unfold leaderFixO
    obtain ⟨hn, -, -, -⟩ := h.read htH hc
    split
    · dsimp only
      split
      · unfold replaceLeaderO
        dsimp only
        obtain ⟨hgn, hgp⟩ := h.readLead hc
        have ht' : InClass lab (lab t) t := .inr rfl
        have hm : InClass lab (lab t) (if tcbWordAt o TCB.runLeadPrevCode t = t then
            tcbWordAt o TCB.waitNextCode t else tcbWordAt o TCB.runLeadNextCode t) := by
          split
          · exact hn
          · exact hgn
        have hnF := tcbWordAt_fits o waitNextCode_lt t
        have hmF : Fits (if tcbWordAt o TCB.runLeadPrevCode t = t then
            tcbWordAt o TCB.waitNextCode t else tcbWordAt o TCB.runLeadNextCode t) := by
          split
          · exact hnF
          · exact tcbWordAt_fits o runLeadNextCode_lt t
        exact ((((h.setGn hnF fun h0 => hgp.linkIn hn h0).setGn hmF fun h0 => hn.linkIn hm h0).setGp
          hnF fun h0 => ht'.linkIn hn h0).setGp (tcbWordAt_fits o runLeadPrevCode_lt t)
          fun h0 => hn.linkIn hgp h0).setGp hnF fun h0 => hm.linkIn hn h0
      · exact hRL _ h
    · exact h
  have hSO : LinksLabelled lab (spliceOutO o hd t) := by
    unfold spliceOutO
    split
    · exact h
    · unfold removeLinkO
      obtain ⟨hn, hp, -, -⟩ := hLF.read (htH.leaderFixO hd t) hc
      exact (hLF.setNx (tcbWordAt_fits _ waitNextCode_lt t) fun h0 => hp.linkIn hn h0).setPv
        (tcbWordAt_fits _ waitPrevCode_lt t) fun h0 => hn.linkIn hp h0
  unfold WaitRing.removeLinks clearOwnO
  refine hSO.writeTcb fun _ x _ => ?_
  unfold TCB.ringHeld
  exact ⟨.inl (by split <;> rfl), .inl (by split <;> rfl), .inl rfl, .inl rfl⟩

/-- **An insertion keeps the labels** when the queue's first waiter and the
waiter `t` joins before carry `t`'s label. -/
theorem LinksLabelled.insertLinks {o : ObjectStore} (h : LinksLabelled lab o) {hd t b : Word}
    (hh : hd ≠ 0 → lab hd = lab t) (hb : hd ≠ 0 → b ≠ 0 → lab b = lab t)
    (hhH : hd ≠ 0 → HeldAt o hd) (hbH : hd ≠ 0 → b ≠ 0 → HeldAt o b)
    (htF : Fits t) (hhF : Fits hd) (hbF : Fits b) :
    LinksLabelled lab (WaitRing.insertLinks o hd t b) := by
  have ht : InClass lab (lab t) t := .inr rfl
  have hself : ∀ (_ : t ≠ 0), LinkIn lab t t := fun _ => .inr rfl
  unfold WaitRing.insertLinks
  split
  · exact (((h.setNx htF hself).setPv htF hself).setGn htF hself).setGp htF hself
  · rename_i hh0
    split
    · rename_i hb0
      have hbl := hb hh0 hb0
      have hbh := hbH hh0 hb0
      split
      · exact (h.spliceMainO ht hbl hbh htF hbF).spliceLeaderO ht hbl htF hbF
      · split
        · exact h.spliceMainO ht hbl hbh htF hbF
        · exact (h.spliceMainO ht hbl hbh htF hbF).spliceLeaderO ht hbl htF hbF
    · have hhl := hh hh0
      have hhh := hhH hh0
      split
      · exact h.spliceMainO ht hhl hhh htF hhF
      · exact (h.spliceMainO ht hhl hhh htF hhF).spliceLeaderO ht hhl htF hhF

/-- **The walk reaches only leaders of its start's label**: it follows nonzero
run-leader links alone, each of which names a thread of the label of the one
it leaves. -/
theorem label_walkO {o : ObjectStore} (h : LinksLabelled lab o) (p : Nat) (start : Word) :
    ∀ (fuel : Nat) (cur : Word), walkO o p start fuel cur ≠ 0 → lab (walkO o p start fuel cur) = lab cur
  | 0, _, hw => absurd rfl hw
  | fuel + 1, cur, hw => by
      unfold walkO at hw ⊢
      split
      · rfl
      · rename_i hp
        rw [ite_eq_right_iff.mpr (fun e => absurd e hp)] at hw
        split
        · rename_i hs; rw [ite_eq_left_iff.mpr (fun e => absurd hs e)] at hw; exact absurd rfl hw
        · rename_i hs
          rw [ite_eq_right_iff.mpr (fun e => absurd e hs)] at hw
          have hn0 : tcbWordAt o TCB.runLeadNextCode cur ≠ 0 := fun e => hs (.inr e)
          have hl : lab (tcbWordAt o TCB.runLeadNextCode cur) = lab cur :=
            ((h.readLead (c := lab cur) rfl).1).resolve_left hn0
          exact (label_walkO h p start fuel _ hw).trans hl

/-- The insertion point of a queue whose first waiter is `hd` is `0` or a
thread of `hd`'s label. -/
theorem label_insertPoint {o : ObjectStore} (h : LinksLabelled lab o) {hd t : Word}
    (hb : insertPoint o hd t ≠ 0) : lab (insertPoint o hd t) = lab hd :=
  label_walkO h _ _ _ _ hb

/-- A write of a thread's own field puts there the word it writes. -/
theorem linkIn_tcbWordAt_writeTcb_self {o : ObjectStore} {t w : Word} {g : TCB → TCB}
    {f : TCB → UInt64} (ht : t ≠ 0) (hg : ∀ x, f (g x) = w) (hw : LinkIn lab t w) :
    LinkIn lab t (tcbWordAt (writeTcb o t g) f t) := by
  unfold tcbWordAt
  rw [writeTcb_get, ite_eq_left ⟨ht, rfl⟩]
  cases o[keyOf t]? with
  | none => exact .inl rfl
  | some obj =>
    cases obj
    case tcb x => dsimp only [Option.map_some]; rw [hg]; exact hw
    all_goals exact .inl rfl

theorem linkIn_tcbWordAt_setNx_self {o : ObjectStore} {t v : Word} (ht : t ≠ 0) (hv : Fits v)
    (h : LinkIn lab t v) : LinkIn lab t (tcbWordAt (setNx o t v) TCB.waitNextCode t) :=
  linkIn_tcbWordAt_writeTcb_self (g := fun x => { x with waitNextWord := v.toUInt32 }) ht
    (fun _ => rfl) (linkIn_narrow hv h)

theorem linkIn_tcbWordAt_setPv_self {o : ObjectStore} {t v : Word} (ht : t ≠ 0) (hv : Fits v)
    (h : LinkIn lab t v) : LinkIn lab t (tcbWordAt (setPv o t v) TCB.waitPrevCode t) :=
  linkIn_tcbWordAt_writeTcb_self (g := fun x => { x with waitPrevWord := v.toUInt32 }) ht
    (fun _ => rfl) (linkIn_narrow hv h)

/-- **The newcomer's own wait links after an insertion** name threads of its
label: `t` itself, the waiter it joins before, or that waiter's predecessor.
The insertion writes both of `t`'s wait links, whatever they held before. -/
theorem ownLinks_insertLinks {o : ObjectStore} (h : LinksLabelled lab o) {hd t b : Word}
    (ht0 : t ≠ 0) (htF : Fits t) (hh : hd ≠ 0 → lab hd = lab t) (hb : hd ≠ 0 → b ≠ 0 → lab b = lab t)
    (hhH : hd ≠ 0 → HeldAt o hd) (hbH : hd ≠ 0 → b ≠ 0 → HeldAt o b)
    (hhF : Fits hd) (hbF : Fits b) :
    LinkIn lab t (tcbWordAt (WaitRing.insertLinks o hd t b) TCB.waitNextCode t) ∧
      LinkIn lab t (tcbWordAt (WaitRing.insertLinks o hd t b) TCB.waitPrevCode t) := by
  have ht : InClass lab (lab t) t := .inr rfl
  have nGn : ∀ (o' : ObjectStore) (k v : Word),
      tcbWordAt (setGn o' k v) TCB.waitNextCode t = tcbWordAt o' TCB.waitNextCode t :=
    fun o' k v => tcbWordAt_setGn_of o' k v (fun _ _ => rfl) t
  have nGp : ∀ (o' : ObjectStore) (k v : Word),
      tcbWordAt (setGp o' k v) TCB.waitNextCode t = tcbWordAt o' TCB.waitNextCode t :=
    fun o' k v => tcbWordAt_setGp_of o' k v (fun _ _ => rfl) t
  have pGn : ∀ (o' : ObjectStore) (k v : Word),
      tcbWordAt (setGn o' k v) TCB.waitPrevCode t = tcbWordAt o' TCB.waitPrevCode t :=
    fun o' k v => tcbWordAt_setGn_of o' k v (fun _ _ => rfl) t
  have pGp : ∀ (o' : ObjectStore) (k v : Word),
      tcbWordAt (setGp o' k v) TCB.waitPrevCode t = tcbWordAt o' TCB.waitPrevCode t :=
    fun o' k v => tcbWordAt_setGp_of o' k v (fun _ _ => rfl) t
  have nPv : ∀ (o' : ObjectStore) (k v : Word),
      tcbWordAt (setPv o' k v) TCB.waitNextCode t = tcbWordAt o' TCB.waitNextCode t :=
    fun o' k v => tcbWordAt_writeTcb_of (g := fun x => { x with waitPrevWord := v.toUInt32 })
      (fun _ => rfl) t
  have hL : ∀ (o' : ObjectStore) (b' : Word),
      (LinkIn lab t (tcbWordAt o' TCB.waitNextCode t) ∧
        LinkIn lab t (tcbWordAt o' TCB.waitPrevCode t)) →
      LinkIn lab t (tcbWordAt (spliceLeaderO o' t b') TCB.waitNextCode t) ∧
        LinkIn lab t (tcbWordAt (spliceLeaderO o' t b') TCB.waitPrevCode t) := by
    intro o' b' e
    simp only [spliceLeaderO, nGn, nGp, pGn, pGp]
    exact e
  have hS : ∀ b', lab b' = lab t → HeldAt o b' → Fits b' →
      LinkIn lab t (tcbWordAt (spliceMainO o t b') TCB.waitNextCode t) ∧
        LinkIn lab t (tcbWordAt (spliceMainO o t b') TCB.waitPrevCode t) := by
    intro b' hbl hbh hbF'
    have hp := (h.read hbh hbl).2.1
    unfold spliceMainO
    dsimp only
    refine ⟨?_, linkIn_tcbWordAt_setPv_self ht0 (tcbWordAt_fits o waitPrevCode_lt b')
      (ht.linkIn hp ht0)⟩
    rw [nPv, nPv]
    exact linkIn_tcbWordAt_setNx_self ht0 hbF' (.inr hbl)
  unfold WaitRing.insertLinks
  split
  · simp only [nGn, nGp, pGn, pGp]
    refine ⟨?_, linkIn_tcbWordAt_setPv_self ht0 htF (.inr rfl)⟩
    rw [nPv]
    exact linkIn_tcbWordAt_setNx_self ht0 htF (.inr rfl)
  · rename_i hh0
    split
    · rename_i hb0
      have hbl := hb hh0 hb0
      have hbh := hbH hh0 hb0
      split
      · exact hL _ _ (hS _ hbl hbh hbF)
      · split
        · exact hS _ hbl hbh hbF
        · exact hL _ _ (hS _ hbl hbh hbF)
    · split
      · exact hS _ (hh hh0) (hhH hh0) hhF
      · exact hL _ _ (hS _ (hh hh0) (hhH hh0) hhF)

end SeLe4n.Kernel.WaitRing
