-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/
import SeLe4n.Kernel.IPC.WaitRing.Store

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

/-- **Every thread's ring links name threads of its own label.** -/
def LinksLabelled (o : ObjectStore) : Prop :=
  ∀ k x, o[keyOf k]? = some (.tcb x) → TcbLinksIn lab k x

variable {lab}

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

/-- What a store respecting the labels reads off a nonzero word of class `c`:
four words of class `c`. -/
theorem LinksLabelled.read {o : ObjectStore} (h : LinksLabelled lab o) {c : α} {k : Word}
    (hk : lab k = c) :
    InClass lab c (tcbWordAt o TCB.waitNextCode k) ∧ InClass lab c (tcbWordAt o TCB.waitPrevCode k) ∧
      InClass lab c (tcbWordAt o TCB.runLeadNextCode k) ∧
      InClass lab c (tcbWordAt o TCB.runLeadPrevCode k) := by
  unfold tcbWordAt
  split
  · next x hx =>
    obtain ⟨h1, h2, h3, h4⟩ := h k x hx
    exact ⟨inClass_of_linkIn h1 hk, inClass_of_linkIn h2 hk, inClass_of_linkIn h3 hk,
      inClass_of_linkIn h4 hk⟩
  · exact ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩

/-- A link word that fits is stored unchanged, so it keeps its label. -/
theorem linkIn_narrow {k v : Word} (hv : Fits v) (h : LinkIn lab k v) :
    LinkIn lab k v.toUInt32.toUInt64 := by
  rw [TCB.waitWord_roundTrip hv]; exact h

/-- A thread record rewritten in place keeps the labels when its new links do. -/
theorem LinksLabelled.writeTcb {o : ObjectStore} (h : LinksLabelled lab o) {k : Word}
    {g : TCB → TCB} (hg : k ≠ 0 → ∀ x, TcbLinksIn lab k x → TcbLinksIn lab k (g x)) :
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
  h.writeTcb fun hk _ hx => ⟨linkIn_narrow hv (hv' hk), hx.2.1, hx.2.2.1, hx.2.2.2⟩

theorem LinksLabelled.setPv {o : ObjectStore} (h : LinksLabelled lab o) {k v : Word}
    (hv : Fits v) (hv' : k ≠ 0 → LinkIn lab k v) : LinksLabelled lab (setPv o k v) :=
  h.writeTcb fun hk _ hx => ⟨hx.1, linkIn_narrow hv (hv' hk), hx.2.2.1, hx.2.2.2⟩

theorem LinksLabelled.setGn {o : ObjectStore} (h : LinksLabelled lab o) {k v : Word}
    (hv : Fits v) (hv' : k ≠ 0 → LinkIn lab k v) : LinksLabelled lab (setGn o k v) :=
  h.writeTcb fun hk _ hx => ⟨hx.1, hx.2.1, linkIn_narrow hv (hv' hk), hx.2.2.2⟩

theorem LinksLabelled.setGp {o : ObjectStore} (h : LinksLabelled lab o) {k v : Word}
    (hv : Fits v) (hv' : k ≠ 0 → LinkIn lab k v) : LinksLabelled lab (setGp o k v) :=
  h.writeTcb fun hk _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, linkIn_narrow hv (hv' hk)⟩

/-- `t` spliced into the waiters before `b`, both of class `c`. -/
theorem LinksLabelled.spliceMainO {o : ObjectStore} (h : LinksLabelled lab o) {c : α}
    {t b : Word} (ht : InClass lab c t) (hb : lab b = c) (htF : Fits t) (hbF : Fits b) :
    LinksLabelled lab (WaitRing.spliceMainO o t b) := by
  unfold WaitRing.spliceMainO
  have hp := (h.read hb).2.1
  have hb' : InClass lab c b := .inr hb
  exact (((h.setNx htF fun h0 => hp.linkIn ht h0).setNx hbF fun h0 => ht.linkIn hb' h0).setPv
    htF fun h0 => hb'.linkIn ht h0).setPv (tcbWordAt_fits o waitPrevCode_lt b)
    fun h0 => ht.linkIn hp h0

/-- `t` spliced into the run leaders before `b`, both of class `c`. -/
theorem LinksLabelled.spliceLeaderO {o : ObjectStore} (h : LinksLabelled lab o) {c : α}
    {t b : Word} (ht : InClass lab c t) (hb : lab b = c) (htF : Fits t) (hbF : Fits b) :
    LinksLabelled lab (WaitRing.spliceLeaderO o t b) := by
  unfold WaitRing.spliceLeaderO
  have hg := (h.read hb).2.2.2
  have hb' : InClass lab c b := .inr hb
  exact (((h.setGn htF fun h0 => hg.linkIn ht h0).setGn hbF fun h0 => ht.linkIn hb' h0).setGp
    htF fun h0 => hb'.linkIn ht h0).setGp (tcbWordAt_fits o runLeadPrevCode_lt b)
    fun h0 => ht.linkIn hg h0

/-- **A removal keeps the labels**: every word it writes was read off the
leaving thread or a neighbour, all of the leaving thread's label. -/
theorem LinksLabelled.removeLinks {o : ObjectStore} (h : LinksLabelled lab o) (hd t : Word) :
    LinksLabelled lab (WaitRing.removeLinks o hd t) := by
  have hc : lab t = lab t := rfl
  have hRL : ∀ o', LinksLabelled lab o' → LinksLabelled lab (removeLeaderO o' t) := by
    intro o' h'
    unfold removeLeaderO
    obtain ⟨-, -, hn, hg⟩ := h'.read hc
    exact (h'.setGn (tcbWordAt_fits o' runLeadNextCode_lt t) fun h0 => hg.linkIn hn h0).setGp
      (tcbWordAt_fits o' runLeadPrevCode_lt t) fun h0 => hn.linkIn hg h0
  have hLF : LinksLabelled lab (leaderFixO o hd t) := by
    unfold leaderFixO
    obtain ⟨hn, -, -, -⟩ := h.read hc
    split
    · dsimp only
      split
      · unfold replaceLeaderO
        dsimp only
        obtain ⟨-, -, hgn, hgp⟩ := h.read hc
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
      obtain ⟨hn, hp, -, -⟩ := hLF.read hc
      exact (hLF.setNx (tcbWordAt_fits _ waitNextCode_lt t) fun h0 => hp.linkIn hn h0).setPv
        (tcbWordAt_fits _ waitPrevCode_lt t) fun h0 => hn.linkIn hp h0
  unfold WaitRing.removeLinks clearOwnO
  exact hSO.writeTcb fun _ _ _ => ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl⟩

/-- **An insertion keeps the labels** when the queue's first waiter and the
waiter `t` joins before carry `t`'s label. -/
theorem LinksLabelled.insertLinks {o : ObjectStore} (h : LinksLabelled lab o) {hd t b : Word}
    (hh : hd ≠ 0 → lab hd = lab t) (hb : hd ≠ 0 → b ≠ 0 → lab b = lab t)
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
      split
      · exact (h.spliceMainO ht hbl htF hbF).spliceLeaderO ht hbl htF hbF
      · split
        · exact h.spliceMainO ht hbl htF hbF
        · exact (h.spliceMainO ht hbl htF hbF).spliceLeaderO ht hbl htF hbF
    · have hhl := hh hh0
      split
      · exact h.spliceMainO ht hhl htF hhF
      · exact (h.spliceMainO ht hhl htF hhF).spliceLeaderO ht hhl htF hhF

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
            ((h.read (c := lab cur) rfl).2.2.1).resolve_left hn0
          exact (label_walkO h p start fuel _ hw).trans hl

/-- The insertion point of a queue whose first waiter is `hd` is `0` or a
thread of `hd`'s label. -/
theorem label_insertPoint {o : ObjectStore} (h : LinksLabelled lab o) {hd t : Word}
    (hb : insertPoint o hd t ≠ 0) : lab (insertPoint o hd t) = lab hd :=
  label_walkO h _ _ _ _ hb

end SeLe4n.Kernel.WaitRing
