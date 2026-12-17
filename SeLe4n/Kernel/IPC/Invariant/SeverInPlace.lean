/-
Copyright (C) 2026 seLe4n contributors
SPDX-License-Identifier: GPL-3.0-or-later
-/
import SeLe4n.Kernel.IPC.CrossCore.ReplyPopWritten
import SeLe4n.Kernel.IPC.Invariant.UnheldContextPop
import SeLe4n.Kernel.IPC.Invariant.ContextLenderSites

/-!
# The compiled sever keeps the donation chain and the lenders' flow

`severUnheldSchedContextInPlace` is `reply_pop` at an unheld head whose
recipient holds a context of its own, written in place.  On the states where it
is the specification's sever (`severUnheldSchedContextResolved_eq_inPlace`) it
keeps `donationChainWellFormed` and `lendingLabelsEqual`, as the sever does.
-/

namespace SeLe4n.Kernel
open SeLe4n.Model

/-- **The compiled sever keeps the donation chain** where it is the
specification's sever. -/
theorem severUnheldSchedContextInPlace_preserves_donationChainWellFormed (st : SystemState)
    (scId : SeLe4n.SchedContextId) (hObjInv : st.objects.invExt)
    (hChain : donationChainWellFormed st)
    (hEq : severUnheldSchedContextResolved st scId = .ok (severUnheldSchedContextInPlace st scId)) :
    donationChainWellFormed (severUnheldSchedContextInPlace st scId) := by
  unfold severUnheldSchedContextResolved at hEq
  split at hEq
  · cases hEq
  · exact severUnheldSchedContext_preserves_donationChainWellFormed hObjInv hChain hEq

/-- **The compiled sever keeps the lenders' flow** where it is the
specification's sever. -/
theorem severUnheldSchedContextInPlace_preserves_lendingLabelsEqual {ctx : LabelingContext}
    (st : SystemState) (scId : SeLe4n.SchedContextId) (hObjInv : st.objects.invExt)
    (hFlow : lendingLabelsEqual ctx st)
    (hEq : severUnheldSchedContextResolved st scId = .ok (severUnheldSchedContextInPlace st scId)) :
    lendingLabelsEqual ctx (severUnheldSchedContextInPlace st scId) := by
  unfold severUnheldSchedContextResolved at hEq
  split at hEq
  · cases hEq
  · exact severUnheldSchedContext_preserves_lendingLabelsEqual hObjInv hFlow hEq

end SeLe4n.Kernel
