/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReceiveCleanupWritten
import SeLe4n.Kernel.IPC.Invariant.ContextLenderSites
import SeLe4n.Kernel.IPC.Invariant.ContextLenderPops
import SeLe4n.Kernel.IPC.Invariant.HeldContextPop

/-!
# The written no-stack pops carry the chain and the lenders' flow

The held-head pop's no-stack forms (`keepDonatedSchedContextNoStack`,
`returnDonatedSchedContextNoStack`) store a scheduling context, so the
reply-stack write census holds each to the two results every pop carries.
Each is the specification's pop wherever that pop succeeds, so it carries
what the pop carries.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- **The written held pop of a context heading no stack keeps the chain
well formed**, where the specification's pop succeeds. -/
theorem keepDonatedSchedContextNoStack_preserves_donationChainWellFormed {st s : SystemState}
    {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {sc : SchedContext}
    (hObjInv : st.objects.invExt) (hChain : donationChainWellFormed st)
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = none)
    (h : keepDonatedSchedContextResolved st holder scId = .ok s) :
    donationChainWellFormed (keepDonatedSchedContextNoStack st holder scId) := by
  rw [← keepDonatedSchedContextResolved_ok_noStack hSc hH h]
  exact keepDonatedSchedContextResolved_lift h
    fun _ _ hP => keepDonatedSchedContext_preserves_donationChainWellFormed hObjInv hChain hP

/-- **The written held pop of a context heading no stack carries the lenders'
flow**, where the specification's pop succeeds. -/
theorem keepDonatedSchedContextNoStack_preserves_lendingLabelsEqual {ctx : LabelingContext}
    {st s : SystemState} {holder : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {sc : SchedContext} (hObjInv : st.objects.invExt) (hFlow : lendingLabelsEqual ctx st)
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = none)
    (h : keepDonatedSchedContextResolved st holder scId = .ok s) :
    lendingLabelsEqual ctx (keepDonatedSchedContextNoStack st holder scId) := by
  rw [← keepDonatedSchedContextResolved_ok_noStack hSc hH h]
  exact keepDonatedSchedContextResolved_preserves_lendingLabelsEqual hObjInv hFlow h

/-- **The written donation pop of a context heading no stack keeps the chain
well formed**, where the specification's pop succeeds. -/
theorem returnDonatedSchedContextNoStack_preserves_donationChainWellFormed {st s : SystemState}
    {holder owner : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId} {sc : SchedContext}
    (hObjInv : st.objects.invExt) (hChain : donationChainWellFormed st)
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = none) (hNeOH : owner ≠ holder)
    (h : returnDonatedSchedContextResolved st holder scId owner = .ok s) :
    donationChainWellFormed (returnDonatedSchedContextNoStack st holder owner scId) := by
  rw [← returnDonatedSchedContextResolved_ok_noStack hSc hH hNeOH h]
  exact returnDonatedSchedContextResolved_lift h
    fun _ _ hP => returnDonatedSchedContext_preserves_donationChainWellFormed _ _ _ _ _ _
      hObjInv hChain hP

/-- **The written donation pop of a context heading no stack carries the
lenders' flow**, where the specification's pop succeeds and the owner shares
the context's label. -/
theorem returnDonatedSchedContextNoStack_preserves_lendingLabelsEqual {ctx : LabelingContext}
    {st s : SystemState} {holder owner : SeLe4n.ThreadId} {scId : SeLe4n.SchedContextId}
    {sc : SchedContext} (hObjInv : st.objects.invExt) (hFlow : lendingLabelsEqual ctx st)
    (hOwner : ctx.threadLabelOf owner = ctx.objectLabelOf scId.toObjId)
    (hSc : st.getSchedContext? scId = some sc) (hH : sc.scReply = none) (hNeOH : owner ≠ holder)
    (h : returnDonatedSchedContextResolved st holder scId owner = .ok s) :
    lendingLabelsEqual ctx (returnDonatedSchedContextNoStack st holder owner scId) := by
  rw [← returnDonatedSchedContextResolved_ok_noStack hSc hH hNeOH h]
  exact returnDonatedSchedContextResolved_preserves_lendingLabelsEqual hObjInv hFlow hOwner h

end SeLe4n.Kernel
