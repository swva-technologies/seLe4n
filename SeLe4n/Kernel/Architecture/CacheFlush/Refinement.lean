-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.CacheFlush.Impl

/-!
# Cache maintenance invocations: the compiled split is the specification (WS-SX SX77.1)

An admitted flush is its write and a refused one its refusal read in place,
for the address-space and the frame flushes alike.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n.Model

/-- **An admitted address-space flush is its write.** -/
theorem vspaceFlush_of_admitted {op : CacheFlushOp} {rootId : SeLe4n.ObjId}
    {start stop : UInt64} {st : SystemState}
    (h : vspaceFlushAdmittedAt op rootId start stop st = true) :
    vspaceFlush op rootId start stop st = .ok ((), vspaceFlushPerformAt op rootId start stop st) := by
  unfold vspaceFlushAdmittedAt at h
  unfold vspaceFlush vspaceFlushPerformAt
  split at h; · cases h
  rename_i h1; rw [ite_eq_right h1]
  split at h; · cases h
  rename_i h2; rw [ite_eq_right h2]
  cases hR : st.getVSpaceRoot? rootId with
  | none => rw [hR] at h; cases h
  | some root =>
    rw [hR] at h; dsimp only at h ⊢
    split at h; · cases h
    rename_i h3; rw [ite_eq_right h3]
    cases hA : resolveAsidRoot st root.asid with
    | none => rw [hA] at h; cases h
    | some p =>
      obtain ⟨found, r⟩ := p
      rw [hA] at h; dsimp only at h ⊢
      split at h; · cases h
      rename_i h4; rw [ite_eq_right h4]
      cases hL : leafTranslationAt? st rootId
          (SeLe4n.VAddr.ofWord (start &&& ~~~cacheFlushPageMask)) with
      | none => rfl
      | some q =>
        obtain ⟨page, perms⟩ := q
        rw [hL] at h; dsimp only at h ⊢
        split at h; · cases h
        rename_i h5; rw [ite_eq_right h5]
        split at h; · cases h
        rename_i h6; rw [ite_eq_right h6]
        split at h; · cases h
        rename_i h7; rw [ite_eq_right h7]

/-- **A refused address-space flush is its refusal, read in place.** -/
theorem vspaceFlush_of_refused {op : CacheFlushOp} {rootId : SeLe4n.ObjId}
    {start stop : UInt64} {st : SystemState}
    (h : vspaceFlushAdmittedAt op rootId start stop st = false) :
    vspaceFlush op rootId start stop st = .error (vspaceFlushRefusalAt op rootId start stop st) := by
  unfold vspaceFlushAdmittedAt at h
  unfold vspaceFlush vspaceFlushRefusalAt
  split; · rfl
  rename_i h1; rw [ite_eq_right h1] at h
  split; · rfl
  rename_i h2; rw [ite_eq_right h2] at h
  cases hR : st.getVSpaceRoot? rootId with
  | none => rfl
  | some root =>
    rw [hR] at h; dsimp only at h ⊢
    split; · rfl
    rename_i h3; rw [ite_eq_right h3] at h
    cases hA : resolveAsidRoot st root.asid with
    | none => rfl
    | some p =>
      obtain ⟨found, r⟩ := p
      rw [hA] at h; dsimp only at h ⊢
      split; · rfl
      rename_i h4; rw [ite_eq_right h4] at h
      cases hL : leafTranslationAt? st rootId
          (SeLe4n.VAddr.ofWord (start &&& ~~~cacheFlushPageMask)) with
      | none => rw [hL] at h; cases h
      | some q =>
        obtain ⟨page, perms⟩ := q
        rw [hL] at h; dsimp only at h ⊢
        split; · rfl
        rename_i h5; rw [ite_eq_right h5] at h
        split; · rfl
        rename_i h6; rw [ite_eq_right h6] at h
        split; · rfl
        rename_i h7; rw [ite_eq_right h7] at h; cases h

/-- **An admitted frame flush is its write.** -/
theorem pageFlush_of_admitted {op : CacheFlushOp} {frameId : SeLe4n.ObjId}
    {cap : Capability} {start stop : UInt64} {st : SystemState}
    (h : pageFlushAdmittedAt op frameId cap start stop st = true) :
    pageFlush op frameId cap.mapping start stop st =
      .ok ((), pageFlushPerformAt op frameId start stop st) := by
  unfold pageFlushAdmittedAt at h
  unfold pageFlush pageFlushPerformAt Capability.mapping
  cases hm : cap.mapped with
  | false => simp only [hm, Bool.not_false, ite_true] at h; cases h
  | true =>
    simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h ⊢
    cases hA : resolveAsidRoot st cap.mapAsid with
    | none => rw [hA] at h; cases h
    | some p =>
      obtain ⟨rootId, r⟩ := p
      rw [hA] at h; dsimp only at h ⊢
      split at h; · cases h
      rename_i h1; rw [ite_eq_right h1]
      split at h; · cases h
      rename_i h2; rw [ite_eq_right h2]
      cases hF : st.getFrame? frameId with
      | none => rw [hF] at h; cases h
      | some f =>
        rw [hF] at h; dsimp only at h ⊢
        cases hL : leafTranslationAt? st rootId cap.mapVaddr with
        | none => rw [hL] at h; cases h
        | some q =>
          obtain ⟨page, perms⟩ := q
          rw [hL] at h; dsimp only at h ⊢
          split at h; · cases h
          rename_i h3; rw [ite_eq_right h3]
          split at h; · cases h
          rename_i h4; rw [ite_eq_right h4]
          split at h; · cases h
          rename_i h5; rw [ite_eq_right h5]
          have hP : page = f.base := Classical.not_not.mp h3
          subst hP; rfl

/-- **A refused frame flush is its refusal, read in place.** -/
theorem pageFlush_of_refused {op : CacheFlushOp} {frameId : SeLe4n.ObjId}
    {cap : Capability} {start stop : UInt64} {st : SystemState}
    (h : pageFlushAdmittedAt op frameId cap start stop st = false) :
    pageFlush op frameId cap.mapping start stop st =
      .error (pageFlushRefusalAt op frameId cap start stop st) := by
  unfold pageFlushAdmittedAt at h
  unfold pageFlush pageFlushRefusalAt Capability.mapping
  cases hm : cap.mapped with
  | false => simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
  | true =>
    simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h ⊢
    cases hA : resolveAsidRoot st cap.mapAsid with
    | none => rfl
    | some p =>
      obtain ⟨rootId, r⟩ := p
      rw [hA] at h; dsimp only at h ⊢
      split; · rfl
      rename_i h1; rw [ite_eq_right h1] at h
      split; · rfl
      rename_i h2; rw [ite_eq_right h2] at h
      cases hF : st.getFrame? frameId with
      | none => rfl
      | some f =>
        rw [hF] at h; dsimp only at h ⊢
        cases hL : leafTranslationAt? st rootId cap.mapVaddr with
        | none => rfl
        | some q =>
          obtain ⟨page, perms⟩ := q
          rw [hL] at h; dsimp only at h ⊢
          split; · rfl
          rename_i h3; rw [ite_eq_right h3] at h
          split; · rfl
          rename_i h4; rw [ite_eq_right h4] at h
          split; · rfl
          rename_i h5; rw [ite_eq_right h5] at h; cases h

end SeLe4n.Kernel.Architecture
