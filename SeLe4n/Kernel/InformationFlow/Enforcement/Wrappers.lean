-- SPDX-License-Identifier: GPL-3.0-or-later
/-
  seLe4n - A Lean Microkernel
  Copyright (C) 2026 Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
-/

import SeLe4n.Kernel.InformationFlow.Policy
import SeLe4n.Kernel.IPC.EndpointQueue
import SeLe4n.Kernel.Capability.Operations
import SeLe4n.Model.TableReferences
import SeLe4n.Kernel.IPC.Operations.NotificationBind

namespace SeLe4n.Kernel

open SeLe4n.Model

/-- WS-G7/F-P04: Policy-checked endpoint send using the wait ring with
capability transfer.

Verifies that information may flow from the sender's security domain to the
endpoint's security domain, then delegates to `endpointSendWithCaps`.

AH1-A (H-01 fix): Previously delegated to `endpointSend` (no capability
transfer). Now delegates to `endpointSendWithCaps` so that checked `.send`
performs capability transfer on rendezvous, matching the unchecked path.

Returns `flowDenied` when `securityFlowsTo senderLabel endpointLabel = false`. -/
noncomputable def endpointSendChecked
    (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    : Kernel CapTransferSummary :=
  fun st =>
    let senderLabel := ctx.threadLabelOf sender
    let endpointLabel := ctx.endpointLabelOf endpointId
    -- WS-SM SM8.C: the global lattice check AND this endpoint's configured
    -- override. A conjunction, so the override can only narrow.
    if endpointFlowGate ctx endpointId senderLabel endpointLabel then
      endpointSendWithCaps endpointId sender payload st
    else
      .error .flowDenied

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- Policy-checked capability mint: verifies that information may flow from
the source CNode's security domain to the destination CNode's security domain
before delegating to `cspaceMintWithCdt` for CDT-tracked derivation.

Returns `flowDenied` when `securityFlowsTo srcLabel dstLabel = false`. -/
noncomputable def cspaceMintChecked
    (ctx : LabelingContext)
    (src dst : CSpaceAddr)
    (rights : AccessRightSet)
    (badge : Option SeLe4n.Badge := none) : Kernel Unit :=
  fun st =>
    let srcLabel := ctx.objectLabelOf src.cnode
    let dstLabel := ctx.objectLabelOf dst.cnode
    if securityFlowsTo srcLabel dstLabel then
      cspaceMintWithCdt src dst rights badge st
    else
      .error .flowDenied

-- ============================================================================
-- Enforcement correctness theorems
-- ============================================================================

/-- WS-G7/AH1-C-1: When the policy allows flow, the wait-ring checked send
behaves identically to the unchecked WithCaps send (with capability transfer).
AH1: Updated from `endpointSend` to `endpointSendWithCaps` target. -/
theorem endpointSendChecked_eq_endpointSendWithCaps_when_allowed
    (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st : SystemState)
    (hFlow : twoWayLabelGate (ctx.threadLabelOf sender)
               (ctx.endpointLabelOf endpointId) = true)
    -- WS-SM SM8.C: the endpoint's own override must admit the flow too. Not a
    -- free premise: it is exactly what a configured deployment can deny, and
    -- `endpointOverrideAllows_default` discharges it where none is configured.
    (hOverride : endpointOverrideAllows ctx endpointId (ctx.threadLabelOf sender)
               (ctx.endpointLabelOf endpointId) = true) :
    endpointSendChecked ctx endpointId sender payload st =
      endpointSendWithCaps endpointId sender payload st := by
  have hGate := endpointFlowGate_of ctx endpointId _ _ hFlow hOverride
  -- Verified load-bearing: dropping `hGate` leaves the
  -- `if endpointFlowGate … then … else .flowDenied` unreduced, so `hOverride`
  -- is a real premise rather than decoration.
  simp only [endpointSendChecked, hGate, ↓reduceIte]

/-- WS-G7/AH1-C-2: When the policy denies flow, the wait-ring checked send
returns `flowDenied` without modifying state.  WS-ZA ZA4.7: the send carries
no message to bound -- its words are its frame's, cut to at most
`maxMessageRegisters` -- so the flow gate is its first check. -/
theorem endpointSendChecked_flowDenied
    (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st : SystemState)
    (hDeny : securityFlowsTo (ctx.threadLabelOf sender)
               (ctx.endpointLabelOf endpointId) = false) :
    endpointSendChecked ctx endpointId sender payload st =
      .error .flowDenied := by
  unfold endpointSendChecked
  -- WS-SM SM8.C: a denied global flow denies the gate whatever the override
  -- says, so this theorem keeps the hypothesis it had before the gate existed.
  simp [endpointFlowGate_false_of_securityFlowsTo_false ctx endpointId _ _ hDeny]

/-- A send whose endpoint's label does not flow back to the sender's is refused
`flowDenied` before any write: a lower thread sending on a higher endpoint,
which the one-way gate admitted (and whose blocking then wrote the higher
endpoint's queue, observable through the higher receiver's later result). -/
theorem endpointSendChecked_flowDenied_of_endpointAbove
    (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId)
    (payload : SendPayload)
    (st : SystemState)
    (hDeny : securityFlowsTo (ctx.endpointLabelOf endpointId)
               (ctx.threadLabelOf sender) = false) :
    endpointSendChecked ctx endpointId sender payload st =
      .error .flowDenied := by
  unfold endpointSendChecked
  simp [endpointFlowGate_false_of_dstFlowsToSrc_false ctx endpointId _ _ hDeny]

/-- When the policy allows flow, the checked mint behaves identically to the
CDT-tracked mint. -/
theorem cspaceMintChecked_eq_cspaceMintWithCdt_when_allowed
    (ctx : LabelingContext)
    (src dst : CSpaceAddr)
    (rights : AccessRightSet)
    (badge : Option SeLe4n.Badge)
    (st : SystemState)
    (hFlow : securityFlowsTo (ctx.objectLabelOf src.cnode)
               (ctx.objectLabelOf dst.cnode) = true) :
    cspaceMintChecked ctx src dst rights badge st =
      cspaceMintWithCdt src dst rights badge st := by
  unfold cspaceMintChecked
  simp [hFlow]

/-- When the policy denies flow, the checked mint returns `flowDenied`
without modifying state. -/
theorem cspaceMintChecked_flowDenied
    (ctx : LabelingContext)
    (src dst : CSpaceAddr)
    (rights : AccessRightSet)
    (badge : Option SeLe4n.Badge)
    (st : SystemState)
    (hDeny : securityFlowsTo (ctx.objectLabelOf src.cnode)
               (ctx.objectLabelOf dst.cnode) = false) :
    cspaceMintChecked ctx src dst rights badge st =
      .error .flowDenied := by
  unfold cspaceMintChecked
  simp [hDeny]

-- ============================================================================
-- WS-E5/M-07: Enforcement boundary specification
-- ============================================================================

/-! ## M-07 — Enforcement Boundary Specification

This section formally classifies all kernel operations into enforcement categories
and proves that the policy-checked wrappers are sufficient for the enforcement
boundary.

**Canonical classification (17 operations):**

| Category | Operations |
|---|---|
| **Policy-gated** (10) | `endpointSendChecked`, `endpointReceiveChecked`, `endpointCallChecked` (U5-B), `endpointReplyChecked` (U5-C), `cspaceMintChecked`, `cspaceCopyChecked`, `cspaceMoveChecked`, `notificationSignalChecked`, `notificationWaitChecked` (V2-A), `endpointReplyRecvChecked` (V2-C) |
| **Capability-only** (5) | `cspaceLookupSlot`, `cspaceInsertSlot`, `cspaceDeleteSlot`, `cspaceRevoke`, `storeObject` |
| **Read-only** (2) | `chooseThreadEffectiveOnCore`, `cspaceResolvePath` |

Policy-gated operations cross domain boundaries and carry explicit information-flow
risk. Capability-only operations derive authority entirely from capability
possession. Read-only operations produce no state mutation. Internal operations
are building blocks used by the public API under capability-guarded contexts.

The `*_denied_preserves_state` theorems prove that when a policy-gated operation
denies a flow, no state change occurs. The `enforcement_sufficiency_*` theorems
prove the complete disjunction: each checked operation either delegates to the
unchecked version or returns `flowDenied`, covering all cases. -/

/-- WS-E5/M-07: Classification of kernel operations for enforcement purposes. -/
inductive EnforcementClass where
  | policyGated (name : String)
  | capabilityOnly (name : String)
  | readOnly (name : String)

/-- WS-E5/M-07/Q1-D/U5-B/U5-C/V2-B/C/Z8-M/D1/D2: Canonical enforcement boundary
classification table.

The entry count is **not** restated here: it is pinned by
`enforcementBoundaryExtended_count` (`Enforcement/Soundness.lean`), which is the
authority, and a number repeated in prose goes stale the first time an entry
lands without a docstring edit — as this one did, having read "33 entries"
across six subsequent expansions. Read the theorem.

Operations with both policy-gated and capability-only variants are classified
under their policy-gated variant here (the checked dispatch path uses the
policy-gated variant; the unchecked dispatch path uses the capability-only
variant). -/
noncomputable def enforcementBoundary : List EnforcementClass :=
  [ -- Policy-gated: cross-domain operations checked via securityFlowsTo
    .policyGated "endpointSendChecked"
  , .policyGated "endpointReceiveChecked"
  , .policyGated "endpointCallChecked" -- U5-B: previously inline check
  , .policyGated "endpointReplyChecked" -- U5-C: defense-in-depth
  , .policyGated "cspaceMintChecked"
  , .policyGated "cspaceCopyChecked"
  , .policyGated "cspaceMoveChecked"
  , .policyGated "notificationSignalChecked"
  , .policyGated "notificationWaitChecked" -- V2-A: notification wait IF check
  , .policyGated "endpointReplyRecvChecked" -- V2-C: compound reply+recv IF check
  , .policyGated "bindNotificationChecked" -- notification bind: two-way label check
  -- Capability-only: authority derived from capability possession
  , .capabilityOnly "cspaceLookupSlot"
  , .capabilityOnly "cspaceInsertSlot"
  , .capabilityOnly "cspaceDeleteSlot"
  , .capabilityOnly "cspaceRevoke"
  -- **WS-BP BP7.1 (`v0.36.7`)**: the two destroying arms' live transitions —
  -- the delete and the CDT revocation, each followed by the removal of every
  -- mapping a destroyed frame capability recorded (seL4's `finaliseCap`).
  -- Capability-only: the authority is the CNode capability the delete and the
  -- revocation already demand; what the teardown removes is mappings whose
  -- capabilities the caller is destroying, so no principal loses access it
  -- still holds authority for.  The inner `cspaceDeleteSlot` entry stays, as
  -- the internal step other composites reach.  (WS-RR RR8.16's
  -- `cspaceRevokeCdt` entry left with the general revocation it named, at
  -- WS-ZA ZA5.3 part 8, `v0.36.111`: the revoke arm's live transition is the
  -- finalising loop below.)
  , .capabilityOnly "cspaceDeleteSlotZombie"
  , .capabilityOnly "cspaceRevokeCdtFinalising"
  -- **WS-BP BP7.1 (`v0.36.5`)**: the untyped carve, named at the transition the
  -- live `.untypedRetype` arm calls — the decode, the two slot resolutions and
  -- `untypedRetypeObject` behind them.  Capability-only: the authority is the
  -- untyped capability (no right asked of it, as seL4) and a writable capability to the
  -- destination CNode, and nothing flows between labelled principals — the
  -- carved memory is fresh and a RAM page is zeroed before any capability to it
  -- exists.
  , .capabilityOnly "untypedRetypeFromCap"
  -- Read-only: no state mutation
  , .readOnly "chooseThreadEffectiveOnCore"
  , .readOnly "cspaceResolvePath"
  -- Internal/lifecycle: building blocks used under capability-guarded contexts
  , .capabilityOnly "storeObject"
  -- Z8-M: SchedContext capability-only operations (authority from cap possession)
  , .capabilityOnly "schedControlConfigure"
  , .capabilityOnly "schedContextBind"
  , .capabilityOnly "schedContextUnbind"
  -- D1: Thread lifecycle capability-only operations (authority from cap possession)
  , .capabilityOnly "suspendThread"
  , .capabilityOnly "resumeThread"
  -- D2: Priority management capability-only operations (authority from cap + MCP)
  , .capabilityOnly "setPriority"
  , .capabilityOnly "setMCPriority"
  -- D3: IPC buffer configuration capability-only operation
  , .capabilityOnly "setIPCBuffer"
  -- WS-SM SM5.H.4: CPU-affinity configuration capability-only operation
  , .capabilityOnly "setThreadCpuAffinity"
  -- **WS-BP BP7.1 (`v0.36.11`)**: `seL4_TCB_SetSpace`'s roots.  Capability-only:
  -- the authority is the TCB capability's write right plus the caller's own
  -- capabilities to the two roots and the fault endpoint, extra capabilities
  -- 1, 2 and 0 (`resolveSetSpace`: a CNode capability and a VSpace-root
  -- capability, no right asked of either as seL4 asks none, the installed copy
  -- keeping only the source's rights; a null or send-and-grant endpoint
  -- capability for the fault slot), and the write touches one suspended TCB's CSpace, VSpace and
  -- fault-handler slots and the derivation links of those slots, their sources
  -- and neighbours — no data crosses a label boundary until the thread faults,
  -- and that delivery is policy-gated by `faultDeliverOnCoreChecked`.  WS-ZA ZA5.4
  -- part 26: named at the transition the live arm calls, which deletes an old
  -- CSpace root that is the last capability to a populated CNode through the
  -- zombie loop first, under the same authority as the delete's.
  , .capabilityOnly "copyThreadSpacesZombie"
  -- WS-SX SX68.1: the timeout-endpoint change (seL4-MCS's
  -- `TCB_SetTimeoutEndpoint`).  Capability-only, as the space change's fault
  -- slot is: the authority is the TCB capability's write right and a valid
  -- handler capability the caller holds, and the write touches one TCB's
  -- timeout-handler slot and its derivation links; the timeout fault it later
  -- delivers is policy-gated as every fault delivery is.
  , .capabilityOnly "setTimeoutEndpoint"
  -- **WS-BP BP7.1 (`v0.36.12`)**: intermediate page tables.  Capability-only:
  -- the authority is the table capability's write right plus, for the install,
  -- the caller's own `.write` capability to the address space — and what moves
  -- is which page an address space's walk passes through, never data.
  , .capabilityOnly "pageTableMap"
  , .capabilityOnly "pageTableUnmap"
  -- **WS-ZA ZA4.3**: the yield (`seL4_Yield` under MCS).  It invokes no
  -- capability at all: its authority is being the thread current on the
  -- executing core, which the dispatcher checks first.  Listed with the
  -- capability-only operations because, like them, it needs no flow check — it
  -- writes the caller's own allotment and the executing core's queues, the
  -- writes the timer tick makes when that allotment runs out, and carries no
  -- data across a label boundary.
  , .capabilityOnly "yieldOnCore"
  -- WS-ZA ZA6.9: the Consumed invocation, a SchedContext capability's.  It
  -- answers the context's consumed time to the caller and resets it, so it
  -- moves data both ways: the checked dispatch gates it by the context's label
  -- and the caller's flowing both ways (`objectReadWriteLabelGate`), before
  -- any read or write of the context.
  , .capabilityOnly "schedContextConsumedOnCore"
  -- WS-ZA ZA6.29: the yieldTo invocation, a SchedContext capability's, gated
  -- as the Consumed invocation: it answers the same time, reads the bound
  -- thread to decide whether the caller keeps its core, requeues that thread
  -- and sets the caller's yield link.
  , .capabilityOnly "schedContextYieldToOnCore"
  -- WS-SX SX8.3: the unbind-object invocation, a SchedContext capability's.
  , .capabilityOnly "schedContextUnbindThreadObjectOnCore"
  -- WS-ZA ZA6.32: the acknowledge, an interrupt-handler capability's.
  , .capabilityOnly "irqHandlerAck"
  -- WS-ZA ZA6.32: the handler issue, the interrupt-control capability's, and
  -- the bind and unbind, the handler capability's.  Each is authorised by the
  -- capability alone, as seL4's are: the issue installs into a CNode the caller
  -- can write, the bind copies a notification capability the caller holds into
  -- the line's own node, and the unbind empties that node's slot.
  , .capabilityOnly "irqControlGetFromCap"
  -- WS-SX SX53.2 part 3: the ASID pool's assign, a pool capability's.
  , .capabilityOnly "asidPoolAssignFromCap"
  -- WS-SX SX53.2 part 6: the ASID control's MakePool, the ASID-control
  -- capability's, as the retype is the untyped capability's.
  , .capabilityOnly "asidControlMakePoolFromCap"
  , .capabilityOnly "irqHandlerSetNotificationFromCap"
  , .capabilityOnly "irqHandlerClear"
  -- WS-SM SM6.B: the notification unbind (seL4 UnbindNotification) — removes the
  -- boundTCB ⇄ boundNotification relation; gated by the TCB capability.  The
  -- bind is policy-gated (`bindNotificationChecked`, above).
  , .capabilityOnly "unbindNotification"
  -- WS-SM SM6.D / PR #822 Phase H: mint a reply cap from an `.object`-to-Reply cap
  -- (authority from holding the object cap to the Reply; no information-flow policy —
  -- a local CSpace cap derivation, CDT-tracked like the other mint paths).
  , .capabilityOnly "mintReplyCapWithCdt"
  -- AC4-D: VSpace operations (capability-only; internally delegate to storeObject)
  , .capabilityOnly "vspaceMapPageCheckedWithShootdownFromState"
  , .capabilityOnly "vspaceUnmapPageWithShootdown"
  -- WS-SX SX77.1: seL4's cache maintenance, on an address space's range
  -- (VSpace Clean/Invalidate/CleanInvalidate_Data, Unify_Instruction) and on a
  -- frame's (the page's four and GetAddress). Capability-only: a flush modifies
  -- no page table and carries no message payload. As in seL4 no capability
  -- right is asked; Invalidate asks the mapping's write right, because it can
  -- discard stores. GetAddress answers the frame's physical base, which
  -- reflects where its untyped placed it, so the checked dispatch gates it by
  -- the frame's label flowing to the caller's (`objectReadLabelGate`).
  , .capabilityOnly "vspaceFlush"
  , .capabilityOnly "pageFlush"
  , .capabilityOnly "pageGetAddressOnCore"
  -- WS-SX SX74.1: seL4's TCB register access (ReadRegisters, WriteRegisters,
  -- CopyRegisters). Capability-only in seL4's sense, as the TCB's other
  -- invocations: the authority over a thread's registers is the capability to
  -- its TCB (read asks its read right, write and copy its write right).  Each
  -- moves a thread's registers across threads, so the checked dispatch also
  -- gates the direction it moves them by the labels
  -- (`tcbRegistersLabelGate`, after the decode, before any check of the
  -- threads, any write or any remote stall), as it gates the context bind
  -- and the pool assign listed here: target to caller for a read, caller to
  -- target for a write, source to destination for a copy, refused
  -- `flowDenied`.
  , .capabilityOnly "readRegistersOnCore"
  , .capabilityOnly "writeRegistersOnCore"
  , .capabilityOnly "copyRegistersOnCore"
  -- WS-SX SX77.2: the untyped's description and the slot query, seLe4n
  -- extensions.  Capability-only as the untyped's and the CNode's other
  -- invocations; each moves the invoked object's state to its caller, so the
  -- checked dispatch gates it by the object's label flowing to the caller's
  -- (`objectReadLabelGate`, the slot query's after its decode), refused
  -- `flowDenied`.
  , .capabilityOnly "untypedDescribeOnCore"
  , .capabilityOnly "cnodeSlotOccupiedOnCore"
  -- WS-SM SM8.C.9: the live declassification. **Policy-gated**, and it is the
  -- one entry whose gate is not `securityFlowsTo`: it runs the two-check
  -- `declassificationDecision` (base policy must *deny*, declassification policy
  -- must permit), which is the only way a flow the lattice forbids is ever
  -- admitted. Classifying it capability-only would say the capability alone
  -- authorizes the downgrade, which is exactly what it does not.
  , .policyGated "declassifyObjectFromCore"
  -- WS-SM SM9.C.8: the *data-carrying* declassification. **Policy-gated**, and
  -- for the same reason as its sibling above — it runs
  -- `declassificationDecision` at each hop, so a flow the lattice forbids is
  -- admitted only where the declassification policy says so.
  --
  -- What makes this entry different from `declassifyObjectFromCore` is that it
  -- gates **two** hops: the signaller into the notification, and the
  -- notification onward into the *resolved receiver*. A classification naming
  -- only the first would be the badge-leak class SM6.B closed at v0.31.73 —
  -- an authorized signaller aimed at a sink the policy never authorized — so
  -- the boundary entry names the transition that performs both checks, not the
  -- ordinary `notificationSignalBoundOnCore` it wraps.
  --
  -- The label is the LIVE entry the `.declassifySignal` arm calls (the PR #870
  -- round-5 rule): the executing core, and hence both the actor identity the
  -- audit records and the wake target, are read from the state inside it.
  , .policyGated "notificationSignalDeclassifiedCrossCoreDispatch"
  -- WS-SM SM9.A.11: the declassification audit trail's reader and drain.
  -- **Capability-only**, and the classification is the honest one rather than
  -- the flattering one. Neither consults an information-flow *policy* the way
  -- `declassifyObjectFromCore` does: what they consult is the caller's own
  -- clearance, and they use it to *filter* what is returned rather than to
  -- admit or deny a flow the lattice forbids. A `.policyGated` classification
  -- would claim a policy decision they do not make; `.readOnly` would claim the
  -- drain changes nothing, which is false of a transition that removes entries
  -- and advances the epoch.
  --
  -- The authority is a dedicated `CapTarget.auditTrail` capability
  -- (`extractAuditAuthority`), *not* a right on an arbitrary capability — the
  -- v0.32.97 confused-deputy class — with `.read` and `.write` as the second
  -- gate so a monitoring deployment can hand out a reader that cannot drain.
  --
  -- PR #870 review (P2): the reader's entry is `auditReadFromCore` — the LIVE
  -- entry point the `.auditRead` arm calls, whose subject-resolution seam
  -- (the reader's clearance read off the running thread, never off an operand)
  -- is precisely what the boundary exists to audit. Its first cut named the
  -- inner query `auditReadWord`, which takes a caller-supplied reader domain —
  -- so the coverage checks would have stayed green had the live seam drifted
  -- onto exactly the confused-clearance shape the entry point exists to
  -- prevent. The drain's label was the live entry from the start.
  , .capabilityOnly "auditReadFromCore"
  , .capabilityOnly "auditDrainVisiblePrefix"
  -- WS-SM SM8.E.3: the SM3 two-phase-locking bracket, promoted here from the
  -- separate per-core list SM8.B introduced. **Capability-only**, and for the
  -- same reason as `storeObject`'s: it is an
  -- internal building block invoked under an already-capability-guarded
  -- context, and it consults no information-flow policy — the bracket cannot
  -- admit a flow the guarded transition would not admit, because it carries no
  -- data across a label boundary at all (`withLockSet_preserves_projection`,
  -- which holds *unconditionally* once SM8.B.4 erased the per-object `lock`
  -- from the projection). What it does add is the lock-contention timing
  -- channel the covert-channel inventory registers as CC-5, bounded rather
  -- than closed by SM8.D (`lockContention_delay_bounded`).
  --
  -- Appended **last** deliberately: it makes the per-core boundary
  -- (`enforcementBoundaryPerCore`, which was this list plus the bracket plus
  -- the cross-core wrappers) the identical list it already was, so the
  -- promotion moves one entry between two definitions and changes no third
  -- thing. `enforcementBoundary_classifies_withLockSet` is where that is
  -- checked rather than argued.
  , .capabilityOnly "withLockSet"
  ]

-- ============================================================================
-- AC4-D/IF-01: Enforcement boundary completeness witness
-- ============================================================================

/-- AC4-D: Map each `OperationId` to the name of its corresponding enforcement
    boundary entry. This bridges the typed `OperationId` inductive to the
    string-based `EnforcementClass` list, enabling compile-time completeness
    verification. -/
noncomputable def operationEnforcementName : OperationId → String
  | .send => "endpointSendChecked"
  | .receive => "endpointReceiveChecked"
  | .call => "endpointCallChecked"
  | .reply => "endpointReplyChecked"
  | .cspaceMint => "cspaceMintChecked"
  | .cspaceCopy => "cspaceCopyChecked"
  | .cspaceMove => "cspaceMoveChecked"
  | .cspaceDelete => "cspaceDeleteSlotZombie"
  | .cspaceRevoke => "cspaceRevokeCdtFinalising"
  | .untypedRetype => "untypedRetypeFromCap"
  | .vspaceMap => "vspaceMapPageCheckedWithShootdownFromState"
  | .vspaceUnmap => "vspaceUnmapPageWithShootdown"
  | .notificationSignal => "notificationSignalChecked"
  | .notificationWait => "notificationWaitChecked"
  | .replyRecv => "endpointReplyRecvChecked"
  | .schedContextConfigure => "schedControlConfigure"
  | .schedContextBind => "schedContextBind"
  | .schedContextUnbind => "schedContextUnbind"
  | .schedContextUnbindObject => "schedContextUnbindThreadObjectOnCore"
  | .tcbSuspend => "suspendThread"
  | .tcbResume => "resumeThread"
  | .tcbSetPriority => "setPriority"
  | .tcbSetMCPriority => "setMCPriority"
  | .tcbSetIPCBuffer => "setIPCBuffer"
  | .tcbSetAffinity => "setThreadCpuAffinity"
  | .tcbSetSpace => "copyThreadSpacesZombie"
  | .tcbSetTimeoutEndpoint => "setTimeoutEndpoint"
  | .pageTableMap => "pageTableMap"
  | .pageTableUnmap => "pageTableUnmap"
  | .yield => "yieldOnCore"
  | .schedContextConsumed => "schedContextConsumedOnCore"
  | .schedContextYieldTo => "schedContextYieldToOnCore"
  | .irqHandlerAck => "irqHandlerAck"
  | .irqControlGet => "irqControlGetFromCap"
  | .asidPoolAssign => "asidPoolAssignFromCap"
  | .asidControlMakePool => "asidControlMakePoolFromCap"
  | .irqHandlerSetNotification => "irqHandlerSetNotificationFromCap"
  | .irqHandlerClear => "irqHandlerClear"
  | .tcbBindNotification => "bindNotificationChecked"
  | .tcbUnbindNotification => "unbindNotification"
  | .mintReplyCap => "mintReplyCapWithCdt"
  | .vspaceUnifyInstruction | .vspaceCleanData | .vspaceInvalidateData
  | .vspaceCleanInvalidateData => "vspaceFlush"
  | .pageCleanData | .pageInvalidateData | .pageCleanInvalidateData
  | .pageUnifyInstruction => "pageFlush"
  | .pageGetAddress => "pageGetAddressOnCore"
  | .tcbReadRegisters => "readRegistersOnCore"
  | .tcbWriteRegisters => "writeRegistersOnCore"
  | .tcbCopyRegisters => "copyRegistersOnCore"
  | .untypedDescribe => "untypedDescribeOnCore"
  | .cnodeSlotOccupied => "cnodeSlotOccupiedOnCore"
  | .declassify => "declassifyObjectFromCore"
  | .declassifySignal => "notificationSignalDeclassifiedCrossCoreDispatch"
  | .auditRead => "auditReadFromCore"
  | .auditDrain => "auditDrainVisiblePrefix"

/-- AC4-D: Check whether every OperationId maps to an operation name present in
    the enforcement boundary list. Returns `true` iff every syscall is covered. -/
noncomputable def enforcementBoundaryComplete : Bool :=
  OperationId.all.all (fun sid =>
    let name := operationEnforcementName sid
    enforcementBoundary.any (fun ec =>
      match ec with
      | .policyGated n | .capabilityOnly n | .readOnly n => n == name))

/-- AC4-D/IF-01: **Compile-time completeness theorem** — every `OperationId` variant
    maps to an operation present in the enforcement boundary.

    This theorem fails at compile time if:
    - A new `OperationId` variant is added without updating `operationEnforcementName`.
    - A `operationEnforcementName` mapping references a name absent from
      `enforcementBoundary`.
    - An `enforcementBoundary` entry is removed that was the sole coverage for
      a `OperationId` variant. -/
-- AF4-A: Replaced `native_decide` with `decide` to remove Lean runtime
-- evaluator from the TCB. The 26-element OperationId enumeration is small enough
-- for the kernel-checked `decide` tactic (may increase compile time slightly).
theorem enforcementBoundary_is_complete :
    enforcementBoundaryComplete = true := by decide

-- ============================================================================
-- WS-E5/M-07: Denied-preserves-state theorems
-- ============================================================================

/-- AH1-C-3: When the policy denies flow, `endpointSendChecked` produces no
state change. WS-H12d: Bounds checks precede the flow check but also produce
errors, so the conclusion ¬∃ r st' still holds unconditionally. -/
theorem endpointSendChecked_denied_preserves_state
    (ctx : LabelingContext) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (st : SystemState)
    (hDeny : securityFlowsTo (ctx.threadLabelOf sender)
               (ctx.endpointLabelOf endpointId) = false) :
    ¬∃ (r : CapTransferSummary) (st' : SystemState),
        endpointSendChecked ctx endpointId sender payload st =
        .ok (r, st') := by
  intro ⟨r, st', h⟩
  rw [endpointSendChecked_flowDenied ctx endpointId sender payload st
    hDeny] at h
  cases h

/-- When the policy denies flow, `cspaceMintChecked` produces no state change. -/
theorem cspaceMintChecked_denied_preserves_state
    (ctx : LabelingContext) (src dst : CSpaceAddr)
    (rights : AccessRightSet) (badge : Option SeLe4n.Badge)
    (st : SystemState)
    (hDeny : securityFlowsTo (ctx.objectLabelOf src.cnode)
               (ctx.objectLabelOf dst.cnode) = false) :
    ¬∃ st', cspaceMintChecked ctx src dst rights badge st = .ok ((), st') := by
  intro ⟨st', h⟩
  simp [cspaceMintChecked, hDeny] at h

/-- AH1: `endpointSendChecked` either delegates to WithCaps (when flow
allowed) or returns `flowDenied` (when denied).  This is the complete
disjunction of enforcement outcomes; WS-ZA ZA4.7 retired the two bounds
outcomes with the message argument they checked. -/
theorem enforcement_sufficiency_endpointSend
    (ctx : LabelingContext) (endpointId : SeLe4n.ObjId)
    (sender : SeLe4n.ThreadId) (payload : SendPayload)
    (st : SystemState) :
    -- WS-SM SM8.C: the two flow disjuncts are stated against `endpointFlowGate`,
    -- the predicate the wrapper actually branches on.
    (endpointFlowGate ctx endpointId (ctx.threadLabelOf sender)
        (ctx.endpointLabelOf endpointId) = true ∧
       endpointSendChecked ctx endpointId sender payload st =
       endpointSendWithCaps endpointId sender payload st) ∨
    (endpointFlowGate ctx endpointId (ctx.threadLabelOf sender)
        (ctx.endpointLabelOf endpointId) = false ∧
       endpointSendChecked ctx endpointId sender payload st =
         .error .flowDenied) := by
  unfold endpointSendChecked
  cases hFlow : endpointFlowGate ctx endpointId (ctx.threadLabelOf sender)
      (ctx.endpointLabelOf endpointId) with
  | true => left; exact ⟨rfl, by simp [hFlow]⟩
  | false => right; exact ⟨rfl, by simp [hFlow]⟩

/-- `cspaceMintChecked` either delegates to CDT-tracked mint or returns `flowDenied`. -/
theorem enforcement_sufficiency_cspaceMint
    (ctx : LabelingContext) (src dst : CSpaceAddr)
    (rights : AccessRightSet) (badge : Option SeLe4n.Badge)
    (st : SystemState) :
    (securityFlowsTo (ctx.objectLabelOf src.cnode) (ctx.objectLabelOf dst.cnode) = true ∧
       cspaceMintChecked ctx src dst rights badge st = cspaceMintWithCdt src dst rights badge st) ∨
    (securityFlowsTo (ctx.objectLabelOf src.cnode) (ctx.objectLabelOf dst.cnode) = false ∧
       cspaceMintChecked ctx src dst rights badge st = .error .flowDenied) := by
  cases hFlow : securityFlowsTo (ctx.objectLabelOf src.cnode) (ctx.objectLabelOf dst.cnode) with
  | true => left; exact ⟨rfl, by simp [cspaceMintChecked, hFlow]⟩
  | false => right; exact ⟨rfl, by simp [cspaceMintChecked, hFlow]⟩

-- ============================================================================
-- WS-H8: Missing enforcement wrappers (A-35/H-07)
-- ============================================================================

/-! ## WS-H8 — Enforcement-NI Bridge & Missing Wrappers

Findings addressed:
- **A-35 / H-07** (CRITICAL): Enforcement-NI bridge is disconnected — no theorem
  connects `securityFlowsTo` checks to domain-separation guarantees.
- **H-07** (HIGH): `notificationSignal`, `cspaceCopy`, `cspaceMove`,
  `endpointReceive` lack information-flow enforcement wrappers.
- **A-36 / A-37 / H-11** (HIGH): Domain timing metadata not projected.

This section adds 4 new policy-checked wrappers and their correctness theorems,
extending the enforcement boundary from 3 to 7 policy-gated operations. -/

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-H8/H-07: Policy-checked notification signal: verifies that information
may flow from the signaler's security domain to the notification object's
security domain before delegating to `notificationSignal`.

A high-domain thread signaling a low-domain notification leaks one bit of
information; the wrapper gates on `securityFlowsTo` to prevent this.

Returns `flowDenied` when `securityFlowsTo signalerLabel notificationLabel = false`. -/
noncomputable def notificationSignalChecked
    (ctx : LabelingContext)
    (notificationId : SeLe4n.ObjId)
    (signaler : SeLe4n.ThreadId)
    (badge : SeLe4n.Badge) : Kernel Unit :=
  fun st =>
    let signalerLabel := ctx.threadLabelOf signaler
    let notificationLabel := ctx.objectLabelOf notificationId
    if securityFlowsTo signalerLabel notificationLabel then
      notificationSignal notificationId badge st
    else
      .error .flowDenied

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-H8/H-07: Policy-checked capability copy: verifies that information may
flow from the source CNode's domain to the destination CNode's domain before
delegating to `cspaceCopy`.

Cross-domain capability copy could transfer authority from a restricted domain
to an unrestricted domain; the wrapper gates on `securityFlowsTo`.

Returns `flowDenied` when `securityFlowsTo srcLabel dstLabel = false`. -/
noncomputable def cspaceCopyChecked
    (ctx : LabelingContext)
    (src dst : CSpaceAddr) (mask : AccessRightSet) : Kernel Unit :=
  fun st =>
    let srcLabel := ctx.objectLabelOf src.cnode
    let dstLabel := ctx.objectLabelOf dst.cnode
    if securityFlowsTo srcLabel dstLabel then
      cspaceCopy src dst mask st
    else
      .error .flowDenied

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- WS-H8/H-07: Policy-checked capability move: verifies that information may
flow from the source CNode's domain to the destination CNode's domain before
delegating to `cspaceMove`.

Returns `flowDenied` when `securityFlowsTo srcLabel dstLabel = false`. -/
noncomputable def cspaceMoveChecked
    (ctx : LabelingContext)
    (src dst : CSpaceAddr) : Kernel Unit :=
  fun st =>
    let srcLabel := ctx.objectLabelOf src.cnode
    let dstLabel := ctx.objectLabelOf dst.cnode
    if securityFlowsTo srcLabel dstLabel then
      cspaceMove src dst st
    else
      .error .flowDenied

/-- WS-H8/H-07: Policy-checked endpoint receive (dual-queue): verifies that
information may flow both ways between the endpoint's domain and the receiver's
before delegating to `endpointReceive`.

The receiver learns about the sender's presence and message content, and a
blocking receive writes the receiver into the endpoint's queue; the wrapper
gates on the two-way `endpointFlowGate`.

Returns `flowDenied` unless the endpoint's and the receiver's labels flow both
ways and the endpoint's override admits the flow. -/
noncomputable def endpointReceiveChecked
    (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId)
    (replyId : Option SeLe4n.ReplyId) : Kernel SeLe4n.ThreadId :=
  fun st =>
    let endpointLabel := ctx.endpointLabelOf endpointId
    let receiverLabel := ctx.threadLabelOf receiver
    -- WS-SM SM8.C: the label check ∧ this endpoint's override; the label check
    -- is two-way, since a blocking receive joins the endpoint's queue.
    if endpointFlowGate ctx endpointId endpointLabel receiverLabel then
      endpointReceive endpointId receiver replyId st
    else
      .error .flowDenied

-- ============================================================================
-- WS-Q1: Service registration enforcement wrapper
-- ============================================================================

-- ============================================================================
-- U5-B/U-M01: endpointCall enforcement wrapper
-- ============================================================================

/-- U5-B/U-M01: Policy-checked endpoint call using the WithCaps path.
Verifies that information may flow from the caller's security domain to the
endpoint's security domain, then delegates to `endpointCallWithCaps`.

Previously, `dispatchWithCapChecked` performed this check inline with a
raw `securityFlowsTo` guard. This wrapper centralizes the enforcement in
the same layer as all other policy-gated operations.

Returns `flowDenied` when `securityFlowsTo callerLabel endpointLabel = false`. -/
noncomputable def endpointCallChecked
    (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId)
    (caller : SeLe4n.ThreadId)
    (payload : SendPayload)
    : Kernel CapTransferSummary :=
  fun st =>
    let callerLabel := ctx.threadLabelOf caller
    let endpointLabel := ctx.endpointLabelOf endpointId
    -- WS-SM SM8.C: global check ∧ this endpoint's override.
    if endpointFlowGate ctx endpointId callerLabel endpointLabel then
      endpointCallWithCaps endpointId caller payload st
    else
      .error .flowDenied

-- ============================================================================
-- U5-C/U-M04: Reply enforcement wrapper
-- ============================================================================

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- U5-C/U-M04: Policy-checked endpoint reply.
Verifies that information may flow from the replier's security domain to the
target thread's security domain before delegating to `endpointReply`.

**Design rationale**: In seL4, the reply capability is single-use authority
that is consumed upon use. The flow check here is a defense-in-depth measure:
reply caps inherently limit the scope of information flow to the original
call chain. However, routing through the enforcement layer ensures the
reply path is auditable and consistent with all other cross-domain operations.

Returns `flowDenied` when `securityFlowsTo replierLabel targetLabel = false`. -/
noncomputable def endpointReplyChecked
    (ctx : LabelingContext)
    (replier : SeLe4n.ThreadId)
    (target : SeLe4n.ThreadId)
    (msg : IpcMessage) : Kernel Unit :=
  fun st =>
    let replierLabel := ctx.threadLabelOf replier
    let targetLabel := ctx.threadLabelOf target
    if securityFlowsTo replierLabel targetLabel then
      endpointReply replier target msg st
    else
      .error .flowDenied

/-- V2-A: Policy-checked notification wait: verifies that information may flow
from the notification's domain to the waiter's domain before delegating to
`notificationWait`.

The waiter learns about the notification state (badge value or blocking), and
a blocking wait writes the waiter into the notification's queue; the wrapper
gates on the two-way `notificationFlowGate`.

Returns `flowDenied` unless the notification's and the waiter's labels flow
both ways. -/
noncomputable def notificationWaitChecked
    (ctx : LabelingContext)
    (notificationId : SeLe4n.ObjId)
    (waiter : SeLe4n.ThreadId) : Kernel (Option SeLe4n.Badge) :=
  fun st =>
    -- Two-way: a waiter joins the notification's queue, which a lower domain
    -- observing the notification would see (`notificationFlowGate`).
    if notificationFlowGate ctx notificationId waiter then
      notificationWait notificationId waiter st
    else
      .error .flowDenied

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- **Policy-checked notification bind**: binds `notificationId` to the thread
`tcbId` only when their labels flow both ways (`notificationFlowGate`).

A bind writes the notification's bound-thread field, which an observer of the
notification sees, and makes every later `Signal` on it deliver to that thread
when it is blocked receiving — so a later lower `Signal`'s effect on the
notification would depend on a higher thread's state.  The capabilities the
caller holds do not admit a flow its label does not.  Refused `flowDenied`
before any write. -/
noncomputable def bindNotificationChecked (ctx : LabelingContext) (notificationId : SeLe4n.ObjId)
    (tcbId : SeLe4n.ThreadId) : Kernel Unit :=
  fun st =>
    if notificationFlowGate ctx notificationId tcbId then
      bindNotification notificationId tcbId st
    else
      .error .flowDenied

/-! ### WS-SM SM8.C — the gates the endpoint policy does *not* govern

`endpointPolicy` is per-**endpoint**, so it governs flows crossing an endpoint.
Three live gates are deliberately outside it: both notification gates (a
notification is not an endpoint) and the reply *leg* of `replyRecv` (which
carries `replier → prevCaller`, a thread-to-thread flow that crosses no
endpoint).

Left as prose in the SM8.C landing cut, which made the boundary a reading of the
code rather than a checked fact. These three theorems state it: each gate's
verdict is independent of the context's `endpointPolicy` field, so an operator
cannot configure one and expect it to reach these paths, and a future cut that
routes one of them through `endpointFlowGate` breaks the corresponding theorem
rather than silently changing what an override means. -/

/-- WS-SM SM8.C: the notification **signal** gate ignores `endpointPolicy` — a
notification is not an endpoint, so no per-endpoint override governs it. -/
theorem notificationSignalChecked_endpointPolicy_independent
    (ctx : LabelingContext) (epPolicy : EndpointFlowPolicy)
    (notificationId : SeLe4n.ObjId) (signaler : SeLe4n.ThreadId) (badge : SeLe4n.Badge) :
    notificationSignalChecked { ctx with endpointPolicy := epPolicy } notificationId
        signaler badge =
      notificationSignalChecked ctx notificationId signaler badge := rfl

/-- WS-SM SM8.C: and the notification **wait** gate, for the same reason. -/
theorem notificationWaitChecked_endpointPolicy_independent
    (ctx : LabelingContext) (epPolicy : EndpointFlowPolicy)
    (notificationId : SeLe4n.ObjId) (waiter : SeLe4n.ThreadId) :
    notificationWaitChecked { ctx with endpointPolicy := epPolicy } notificationId waiter =
      notificationWaitChecked ctx notificationId waiter := rfl

/-- WS-SM SM8.C: the **reply** gate ignores `endpointPolicy` — a reply carries
`replier → target`, a thread-to-thread flow that crosses no endpoint.

This is the theorem behind the `endpointReplyRecvChecked` comment that says the
override governs the receive leg and not the reply leg: the reply leg's gate is
this one, and it cannot see the field. -/
theorem endpointReplyChecked_endpointPolicy_independent
    (ctx : LabelingContext) (epPolicy : EndpointFlowPolicy)
    (replier target : SeLe4n.ThreadId) (msg : IpcMessage) :
    endpointReplyChecked { ctx with endpointPolicy := epPolicy } replier target msg =
      endpointReplyChecked ctx replier target msg := rfl

/-- WS-SM SM8.C (**the load-bearing contrast**): the send gate is *not*
independent of `endpointPolicy`.

Without this the three theorems above would be consistent with a wiring in which
no gate reads the field at all — which is the state the SM8.B debt described. -/
theorem endpointSendChecked_endpointPolicy_dependent :
    ∃ (ctx : LabelingContext) (epPolicy : EndpointFlowPolicy) (endpointId : SeLe4n.ObjId)
      (senderLabel endpointLabel : SecurityLabel),
      endpointFlowGate { ctx with endpointPolicy := epPolicy } endpointId senderLabel
          endpointLabel ≠
        endpointFlowGate ctx endpointId senderLabel endpointLabel := by
  refine ⟨{ objectLabels := LabelMap.const <| SecurityLabel.publicLabel
            threadLabels := LabelMap.const <| SecurityLabel.publicLabel
            endpointLabels := LabelMap.const <| SecurityLabel.publicLabel },
          EndpointFlowPolicy.uniform (some { canFlow := fun _ _ => false }),
          ⟨0⟩, SecurityLabel.publicLabel, SecurityLabel.publicLabel, by decide⟩

-- Else the module initializer holds its closed terms, though the image never runs it.
set_option compiler.extract_closed false in
/-- V2-C: Policy-checked endpointReplyRecv: verifies that information may flow
from the replier's domain to the reply target's domain (for the reply leg),
and both ways between the endpoint's domain and the receiver's (for the receive leg).

This is a compound operation (reply + receive). Both legs must satisfy their
respective flow checks.

Returns `flowDenied` if either flow check fails. -/
noncomputable def endpointReplyRecvChecked
    (ctx : LabelingContext)
    (endpointId : SeLe4n.ObjId)
    (receiver : SeLe4n.ThreadId)
    (replyTarget : SeLe4n.ThreadId)
    (msg : IpcMessage)
    (replyId : Option SeLe4n.ReplyId) : Kernel Unit :=
  fun st =>
    let receiverLabel := ctx.threadLabelOf receiver
    let targetLabel := ctx.threadLabelOf replyTarget
    let endpointLabel := ctx.endpointLabelOf endpointId
    -- Reply leg: receiver → replyTarget.
    -- WS-SM SM8.C: the endpoint override is deliberately **not** consulted here.
    -- It governs flows that cross this endpoint, and the reply leg's pair names
    -- neither the endpoint's own label nor a flow through it — the reply travels
    -- to the caller the endpoint already admitted on the way in, which the
    -- receive leg below gates.
    if securityFlowsTo receiverLabel targetLabel then
      -- Receive leg: endpoint ↔ receiver, two-way, ∧ the override.
      if endpointFlowGate ctx endpointId endpointLabel receiverLabel then
        endpointReplyRecv endpointId receiver replyTarget msg replyId st
      else
        .error .flowDenied
    else
      .error .flowDenied

