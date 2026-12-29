-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.Architecture.CacheFlush.Spec

/-!
# Cache maintenance invocations: what a flush writes (WS-SX SX77.1)

A successful flush is a `CacheFlushStep`: the state unchanged (a page the
address space does not map) or one maintenance recorded (`cacheFlushEffect`).
Every fact the proof stages need of the eight invocations is stated once, of
the step: it writes no object, no ASID pool, no scheduler field, no machine
state and no TLB, no ghost and no taint, and keeps the per-core cache and TLB
invariants.
-/

namespace SeLe4n.Kernel.Architecture

open SeLe4n
open SeLe4n.Model
open SeLe4n.Kernel.Concurrency

/-- **What a successful cache flush is**: nothing done, or one maintenance
recorded. -/
def CacheFlushStep (st st' : SystemState) : Prop :=
  st' = st ∨ ∃ op page offset bytes, st' = cacheFlushEffect op page offset bytes st

/-- **A successful address-space flush is a flush step.** -/
theorem vspaceFlush_step {op : CacheFlushOp} {rootId : SeLe4n.ObjId} {start stop : UInt64}
    {st st' : SystemState} (h : vspaceFlush op rootId start stop st = .ok ((), st')) :
    CacheFlushStep st st' := by
  unfold vspaceFlush at h
  repeat' split at h
  all_goals try (cases h; done)
  rcases hL : leafTranslationAt? st rootId (SeLe4n.VAddr.ofWord (start &&& ~~~cacheFlushPageMask))
    with _ | ⟨page, perms⟩ <;> simp only [hL] at h
  · simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h; exact Or.inl rfl
  · repeat' split at h
    all_goals try (cases h; done)
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h
    exact Or.inr ⟨_, _, _, _, rfl⟩

/-- **A successful frame flush is a flush step.** -/
theorem pageFlush_step {op : CacheFlushOp} {frameId : SeLe4n.ObjId}
    {mapping : Option FrameMapping} {start stop : UInt64} {st st' : SystemState}
    (h : pageFlush op frameId mapping start stop st = .ok ((), st')) :
    CacheFlushStep st st' := by
  unfold pageFlush at h
  repeat' split at h
  all_goals try (cases h; done)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; subst h; exact Or.inr ⟨_, _, _, _, rfl⟩)

namespace CacheFlushStep

/-- **A flush writes no page table, object or scheduler field**: it is a pure
cache operation, so it cannot alter a mapping and every VSpace invariant
transports unchanged. -/
theorem frame {st st' : SystemState} (h : CacheFlushStep st st') :
    st'.objects = st.objects ∧ st'.asidPools = st.asidPools ∧
    st'.scheduler = st.scheduler ∧ st'.machine = st.machine ∧
    st'.tlb = st.tlb ∧ st'.tlbShootdown = st.tlbShootdown ∧
    st'.perCoreTlb = st.perCoreTlb ∧
    st'.irqSignalLines = st.irqSignalLines := by
  rcases h with rfl | ⟨op, page, offset, bytes, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases op <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A flush writes no taint. -/
theorem declassificationTaint {st st' : SystemState} (h : CacheFlushStep st st') :
    st'.declassificationTaint = st.declassificationTaint := by
  rcases h with rfl | ⟨op, page, offset, bytes, rfl⟩
  · rfl
  · cases op <;> rfl

/-- A flush writes none of the bookkeeping ghosts. -/
theorem ghostsKept {st st' : SystemState} (h : CacheFlushStep st st') :
    SystemState.ghostsKept st' st := by
  rcases h with rfl | ⟨op, page, offset, bytes, rfl⟩
  · ghosts_kept
  · cases op <;> (unfold cacheFlushEffect; ghosts_kept)

/-- **The writes a flush owes**: none, or exactly one — a data range's clean,
its clean and invalidate, or a page's unify — appended to the ledger, and the
instruction-cache ledger untouched. -/
theorem pending {st st' : SystemState} (h : CacheFlushStep st st') :
    st'.pendingIcacheMaintenance = st.pendingIcacheMaintenance ∧
    ∃ ws : List PhysicalWrite, st'.pendingPhysicalWrites = st.pendingPhysicalWrites ++ ws ∧
      ws.length ≤ 1 ∧ ∀ w ∈ ws,
        (∃ b n, w = .cleanDataRange b n) ∨ (∃ b n, w = .cleanInvalidateDataRange b n) ∨
          ∃ p, w = .unifyPage p := by
  rcases h with rfl | ⟨op, page, offset, bytes, rfl⟩
  · exact ⟨rfl, [], by simp, by simp, by simp⟩
  · cases op <;> unfold cacheFlushEffect
    · exact ⟨rfl, _, recordPhysicalWrites_pending _ _, by simp, by simp⟩
    · exact ⟨rfl, _, recordPhysicalWrites_pending _ _, by simp, by simp⟩
    · exact ⟨rfl, _, recordPhysicalWrites_pending _ _, by simp, by simp⟩
    · refine ⟨rfl, [.unifyPage page], ?_, by simp, by simp⟩
      rw [recordPhysicalWrites_pending]
      rfl

/-- **A flush keeps every core's instruction lines coherent**: a data
operation changes no line, and a unify only removes lines; neither touches a
page table. -/
theorem icacheCoherent_perCore {st st' : SystemState} (h : CacheFlushStep st st')
    (hC : icacheCoherent_perCore st) : icacheCoherent_perCore st' := by
  rcases h with rfl | ⟨op, page, offset, bytes, rfl⟩
  · exact hC
  · cases op <;> unfold cacheFlushEffect
    · exact fun c l hl => icacheLineConsistent_of_frame rfl rfl (hC c l hl)
    · exact fun c l hl => icacheLineConsistent_of_frame rfl rfl (hC c l hl)
    · exact fun c l hl => icacheLineConsistent_of_frame rfl rfl (hC c l hl)
    · exact fun c l hl => icacheLineConsistent_of_frame rfl rfl
        (icInvalidateBroadcast_preserves_icacheCoherent_perCore st icBroadcastReach
          (.unifyPage page) hC c l hl)

/-- **A flush keeps every core's TLB consistent**: it frames the per-core TLB,
the page tables and the shootdown state. -/
theorem tlbInvalidationConsistent_perCore {st st' : SystemState} (h : CacheFlushStep st st')
    (hC : tlbInvalidationConsistent_perCore st) : tlbInvalidationConsistent_perCore st' := by
  rcases h with rfl | ⟨op, page, offset, bytes, rfl⟩
  · exact hC
  · cases op <;> unfold cacheFlushEffect
    · exact fun c e he => tlbEntryOk_of_frame_eq rfl rfl rfl (hC c e he)
    · exact fun c e he => tlbEntryOk_of_frame_eq rfl rfl rfl (hC c e he)
    · exact fun c e he => tlbEntryOk_of_frame_eq rfl rfl rfl (hC c e he)
    · exact fun c e he => tlbEntryOk_of_frame_eq rfl rfl rfl
        (icInvalidateBroadcast_preserves_tlbInvalidationConsistent_perCore st icBroadcastReach
          (.unifyPage page) hC c e he)

end CacheFlushStep

end SeLe4n.Kernel.Architecture
