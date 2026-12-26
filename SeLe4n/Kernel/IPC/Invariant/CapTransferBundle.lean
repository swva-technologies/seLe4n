-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n  - A Lean Microkernel
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

-- WS-RR RR2.14: PRODUCTION.  The whole-bundle statement for the capability
-- transfer leg every `*WithCaps*` IPC transition ends in.  Enters the production
-- import closure through the cross-core `.send` and `.call` bundle theorems.

import SeLe4n.Kernel.IPC.Invariant.Structural
import SeLe4n.Kernel.Capability.Invariant

/-!
# WS-RR RR2.14 — `ipcUnwrapCaps` preserves the whole IPC invariant bundle

Every capability-carrying IPC transition (`endpointSendDualWithCaps{,OnCore}`,
`endpointCallWithCaps{,OnCore}`, `endpointReceiveDualWithCaps`) is its bare
transition followed by `ipcUnwrapCaps`, which installs the transferred
capabilities into the receiver's CSpace.  The per-conjunct preservation lemmas
for that step all existed; what did not exist was the **assembly**, so each
WithCaps bundle theorem re-derived it inline and a per-core WithCaps bundle
would have had to re-derive it again.

Stating it once is what makes the cross-core `.send` and `.call` bundles
(RR2.14, RR2.6) a two-line composition instead of a second copy of the
conjunct-by-conjunct proof.

## Nothing is threaded

Every conjunct is **established** from the pre-state — including
`blockedThreadsPendingMessageConsistent` and both halves of `replyCallerLinkage`,
because the transfer touches no TCB field they read and no Reply object at all.

`badgeWellFormed` needs one side condition, badge validity of the capabilities
carried in the message: a condition on the operation's *input*, which the
transition cannot satisfy for itself, and so a precondition rather than
threading.
-/

namespace SeLe4n.Kernel

open SeLe4n.Model

-- WS-RR RR3.3 / RR3.8: `ipcUnwrapCaps_preserves_blockedThreadsPendingMessageConsistent`,
-- `ipcUnwrapCaps_preserves_replyCallerLinkageReciprocal` and the
-- `ipcUnwrapCaps_reply_backward` transport the second rests on, moved UP to
-- `Structural/PerOperation.lean`, beside the other `ipcUnwrapCaps` conjunct
-- frames.  The `*WithCaps` `ipcInvariantFull` bundles (in
-- `Structural/DualQueueMembership.lean`, upstream of this module) now
-- **establish** both conjuncts instead of threading them, and an establisher
-- has to be reachable from the bundle that calls it.  Both rest only on
-- `IPC/Operations/CapTransfer.lean`'s transport drivers, so the move is a
-- relocation, not a re-proof; every consumer here resolves them through the
-- `Structural` import unchanged.

/-- WS-RR RR2.14: the capability transfer preserves
`blockedThreadTimeoutConsistent` — every post-state TCB is its pre-state self
off its slot links,
and a pre-state SchedContext survives the transfer forward. -/
theorem ipcUnwrapCaps_preserves_blockedThreadTimeoutConsistent
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hObjInv : st.objects.invExt)
    (hInv : blockedThreadTimeoutConsistent st)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st
             = .ok (summary, st')) :
    blockedThreadTimeoutConsistent st' := by
  intro tid tcb scId hTcb' hBudget
  obtain ⟨t0, h0, hw⟩ := ipcUnwrapCaps_tcb_backward caps endpointId rtcb slot?
    st st' summary tid.toObjId tcb hObjInv hStep hTcb'
  obtain ⟨⟨sc, hSc⟩, hBlk⟩ := hInv tid t0 scId h0
    (TCB.of_withoutLinks_eq hw.symm (fun _ => Iff.rfl) hBudget)
  exact ⟨⟨sc, ipcUnwrapCaps_preserves_schedContext_objects caps endpointId rtcb
    slot? st st' summary scId.toObjId sc hSc hObjInv hStep⟩,
    TCB.of_withoutLinks_eq hw (fun _ => Iff.rfl) hBlk⟩

/-- **WS-RR RR2.14 / RR2.6: the capability transfer preserves `ipcInvariantFull`.**

Every conjunct is established from the pre-state.  `badgeWellFormed` needs
one *pre*-state side condition, taken as such:

* `hCaps` — every badge carried in the message is valid.  This is a property of
  the syscall's *argument*, not of the state: `badgeWellFormed` constrains
  badges in CNodes and notifications, and says nothing about an `IpcMessage`.

That is an ordinary precondition on the operation's input, categorically unlike a
threaded post-state conjunct: it cannot be satisfied by the transition it is
supposed to constrain.

WS-RR RR3.11 removed the second side condition this bundle used to carry (`hCn`,
the receiver's CSpace root holding a CNode).  Quantified over the wrapper
transitions above it, that hypothesis read "*every* ObjId is a CNode", which no
state holding the endpoint the step requires satisfies — so the wrappers were
vacuous on their own success path.  The transfer's own frame now covers the
non-CNode case directly (`ipcUnwrapCaps_state_eq_of_root_not_cnode`: it writes
nothing there), so nothing needs to be assumed.

The donation trio falls out of the two donation frames: the transfer writes no
TCB, so `sameSchedContextBindings` holds outright, and `donationOwnerFrame`
carries the SchedContext and owner readings forward. -/
theorem ipcUnwrapCaps_preserves_ipcInvariantFull
    (caps : Array TransferCap) (endpointId : Option SeLe4n.ObjId)
    (rtcb : TCB) (slot? : Option CSpaceAddr)
    (st st' : SystemState) (summary : CapTransferSummary)
    (hInv : ipcInvariantFull st)
    (hObjInv : st.objects.invExt)
    (hCaps : ∀ (i : Nat) (c : TransferCap), caps[i]? = some c →
      ∀ b, c.cap.badge = some b → b.valid)
    (hStep : ipcUnwrapCaps caps endpointId rtcb slot? st
             = .ok (summary, st')) :
    ipcInvariantFull st' := by
  have hBadge' : badgeWellFormed st' :=
    ipcUnwrapCaps_preserves_badgeWellFormed caps endpointId rtcb slot?
      st st' summary hInv.badgeWellFormed hObjInv hCaps hStep
  have hSame := ipcUnwrapCaps_sameSchedContextBindings caps endpointId rtcb
    slot? st st' summary hObjInv hStep
  have hDOV' := donationOwnerValid_of_frames hSame
    (ipcUnwrapCaps_donationOwnerFrame caps endpointId rtcb slot?
      st st' summary hObjInv hStep)
    hInv.donationOwnerValid
  exact ⟨ipcUnwrapCaps_preserves_ipcInvariant caps endpointId rtcb slot?
      st st' summary hInv.ipcInvariant hObjInv hStep,
    ipcUnwrapCaps_preserves_allPendingMessagesBounded caps endpointId rtcb
      slot? st st' summary hObjInv hInv.allPendingMessagesBounded hStep,
    hBadge',
    ipcUnwrapCaps_preserves_blockedThreadsPendingMessageConsistent caps endpointId
      rtcb slot? st st' summary hObjInv hInv.blockedThreadsPendingMessageConsistent hStep,
    ipcUnwrapCaps_preserves_blockedThreadTimeoutConsistent caps endpointId rtcb
      slot? st st' summary hObjInv hInv.blockedThreadTimeoutConsistent hStep,
    donationOwnerValid_implies_donationChainAcyclic st' hDOV', hDOV',
    donationBudgetTransfer_of_sameSchedContextBindings hSame hInv.donationBudgetTransfer,
    ⟨ipcUnwrapCaps_preserves_replyCallerLinkageReciprocal caps endpointId rtcb
        slot? st st' summary hObjInv hInv.replyCallerLinkage.1 hStep,
      ipcUnwrapCaps_preserves_blockedOnReplyHasReplyObject caps endpointId rtcb
        slot? st st' summary hObjInv hInv.replyCallerLinkage.2 hStep⟩,
    ipcUnwrapCaps_preserves_pendingReceiveReplyWellFormed caps endpointId rtcb
      slot? st st' summary hObjInv hInv.pendingReceiveReplyWellFormed hStep,
    donationOwnerUnique_of_sameSchedContextBindings hSame hInv.donationOwnerUnique,
    notificationBindingReciprocal.of_codes
      (ipcUnwrapCaps_sameNotificationBindings caps endpointId rtcb slot? st st'
        summary hObjInv hStep) hInv.notificationBindingReciprocal⟩

end SeLe4n.Kernel
