# WS-SX — seL4 ABI fidelity

> **Workstream**: WS-SX (the syscall and invocation ABI made seL4's).
> **Status**: **ACTIVE** — registered at `v0.37.19`. SX1–SX52 landed
> (`v0.37.20`–`v0.37.84`), SX53.1 at `v0.37.97`, SX53.2 at `v0.37.105`; SX53.3
> (seL4's bounded delete, with the zero-target pins it carries) is in progress;
> SX78 was done inside SX53.2. The rows' renumbering history and each landed
> row's record are in `CHANGELOG.md`; §4 keeps a table of the landed rows.
> **Next**: SX53.3's remainder, then WS-UC's UC6–UC12 (D100; UC6 and UC7 run
> beside the queue work), then SX53.4 onward.
> **Baseline**: rows below SX53 were written against `v0.37.18`–`v0.37.84`;
> each row re-reads its citations and re-measures its estimate at its start
> (the owner's rule, 2026-12-06).
> **Rows**: SX1–SX86, numbered in the order they are implemented, one PR each.
> Each row consumes only lower-numbered rows. A row that changes a transition
> carries the proofs that cover it. No two rows run in parallel. SX61–SX65
> and SX72 rewrite thread states, run queues or endpoint queues, so
> they start only after WS-WQ closes.
> **Decisions**: D1–D32, D34, D36–D101 (§3). D1–D17 are defaults taken (their
> owner cards were never answered); the rest are the owner's or follow the
> owner's standing rules, each dated in §3.
> **Supersedes**: the "Next PR" scope in
> `docs/agent_guide/WORKSTREAM_CONTEXT.md` (the root task's boot IPC buffer
> and the guard in the capability with `CNode_Mutate`). Both are rows here
> (SX5, SX2 and SX70). Neither was debt, and neither is now.

## 1. The problem

The kernel's transitions follow seL4. Its ABI does not, in seven places.

- **Errors carry no data.** `KernelError` is a 61-code enum
  (`SeLe4n/Model/KernelError.lean:54`). An error frame is the label alone,
  with length 0 (`SeLe4n/Kernel/Architecture/SyscallReturn.lean:1514`). seL4
  returns a payload in the message registers (`setMRs_syscall_error`,
  `src/object/tcb.c:2091`; `setMRs_lookup_failure`, `src/api/faults.c:29`).
- **Lookups report no lookup fault.**
  - The resolver (`resolveCapAddress`, `SeLe4n/Kernel/Capability/Operations.lean:197`)
    answers `illegalState`, `invalidCapability` or `objectNotFound`.
  - It never stops at a non-CNode capability.
  - It resolves at the root CNode's `depth`, not at 64 (`SeLe4n/Platform/FFI.lean:3085`).
  - UC4 added a second, CNode-only walk beside it (`resolveCNodeOpAddress`, `:328`).
  - seL4 has one resolver: `resolveAddressBits` (`src/kernel/cspace.c:126`).
- **The guard is in the object.** `CNode` holds `guardWidth`, `guardValue` and
  `depth` (`SeLe4n/Model/Object/Types.lean:4210`). seL4's `cnode_cap` holds the
  guard (`include/object/structures_64.bf:71`).
- **The syscall set is not seL4's.**
  - The tree has 47 syscall numbers, one per operation (`Types.lean:4683`).
  - seL4-MCS has 11 (`libsel4/include/api/syscall.xml`, `api-mcs`).
  - seL4 selects an object operation by the invoked capability's type and the
    message label.
  - The tree reads `Recv`'s reply capability from message register 0
    (`SeLe4n/Kernel/Architecture/RegisterDecode.lean:1190`). seL4 reads it
    from `replyRegister` = x6 (`include/arch/arm/arch/64/mode/machine/registerset.h:112`).
- **Capability arguments are words.** Invocations take CPtr words
  (`SeLe4n/Kernel/Architecture/SyscallArgDecode.lean:216`, `:276`, `:300`,
  `:1428`, `:1455`, `:1554`, `:1575`, `:1593`, `:2012`, `:2110`, `:2142`).
  seL4 passes them as extra capabilities, looked up at decode
  (`lookupExtraCaps`, `tcb.c:386`).
- **The thread state model has no Restart, and timeouts unblock blocked IPC.**
  - A cancelled IPC returns `ipcCancelled`.
  - A blocked thread whose budget expires is taken off its queue with
    `ipcTimeout` (`timeoutThread`).  Removed at `v0.37.219`: the pass could
    not fire in a reachable state, and the `ipcTimeout` error code stays.
  - seL4 restarts the syscall (`ThreadState_Restart`) and raises a timeout
    fault to the thread's timeout handler (`SetTimeoutEndpoint`). Neither
    exists here, and neither does `SetSchedParams`.
- **The root task's IPC buffer is not built by the boot.**
  - The QEMU exerciser gets one from nine kernel invocations after boot
    (`qemuVirtExerciserRootInvoke`, `SeLe4n/Platform/QemuVirt/Exerciser.lean:289`).
    No bundle proof covers them.
  - seL4's boot builds it (`create_ipcbuf_frame_cap`, `src/kernel/boot.c:303`).
- **The CNode invocation set is short.**
  - Missing: Mutate, Rotate and CancelBadgedSends.
  - Delete and Revoke take a bare slot word (`SyscallArgDecode.lean:254`), not seL4's
    index and depth (`decodeCNodeInvocation`, `src/object/cnode.c:42`).
  - Mint overwrites any badge and never sets a CNode capability's guard
    (`mintDerivedCap`, `Operations.lean:1327`). seL4 uses `updateCapData`
    (`src/object/objecttype.c:395`).

The design read behind this plan is at
`/mnt/project-files/za/sel4-error-abi/design.md` (not in the tree). The
facts it rests on are restated here.

## 2. Facts the rows rest on

- **F1. Errors reach only a Call.**
  - `handleInvocation` replies with an error only when `isCall`
    (`src/api/syscall.c:371`).
  - `handleRecv` answers every failure with a capability fault: a failed lookup,
    a capability of the wrong kind, a missing receive right, a notification bound
    to another thread, and a failed `lookupReply` (`syscall.c:387`–`:513`).
  - A cancelled IPC restarts.
  - A budget overrun raises a timeout fault.
  - So no receive ever returns an error frame.
- **F2. D1 resolved by F1.**
  - Today the label carries `errorLabelBase + code` so that a receive's fault tag
    (1–6) or delivered label is never read as an error
    (`ofErrorLabel?_none_of_lt_base`, `faultLabel_lt_errorLabelBase`).
  - Once SX3, SX4, SX7 and SX69 make F1 true here, a receive never yields an error
    frame. seL4's codes 1–10 can then sit in the label with no receive-side collision.
  - One overlap remains, and it is seL4's own: a Call on an endpoint can answer
    `seL4_InvalidCapability` (a capability without the send right,
    `decodeInvocation`, `objecttype.c`) or the server's reply, whose label the
    server chooses.
  - SX73 makes the switch and proves the receive half as a theorem.
- **F3. Extra capabilities need an IPC buffer.** `lookupExtraCaps` with no
  buffer finds none (`tcb.c:392`). So the exerciser's boot-time invocations
  must be gone (SX5) before invocations take extra capabilities (SX6).
- **F4. The heap gate holds every non-carve kernel entry at 0 cells**
  (WS-UC, `scripts/qemu_exerciser_lib.sh`).
  - A nullary `KernelError` is a boxed scalar.
  - A constructor with fields allocates.
  - So a refusal that carries data allocates unless its compiled arm passes the
    data unboxed (D2b).

## 3. Owner decisions

D1–D17 are each **default taken; owner card open**; D18–D32, D34 and D36–D42 are the owner's.
A different answer changes only the rows that cite it.

- **D1. The error label.** *Default:* **seL4's error codes (1–10) in the
  label** (SX71), and the payload in seL4's MR layout (SX1).
  - Every model-only code maps to the seL4 code that shares its meaning, by
    `KernelError.sel4Error`:
    - `objectStoreCapacityExceeded` and `resourceExhausted` map to NotEnoughMemory;
    - `alignmentError` and `mmioUnaligned` map to AlignmentError;
    - every other model-only refusal maps to IllegalOperation.
  - The model code stays in the kernel's own error type; nothing records it
    (the refusal log is gone with declassification, as in seL4).
  - `errorLabelBase` retires. This is F2.
- **D2. Payload codes.** *Default:* all five seL4 payload codes carry their data:
  - `invalidArgument (argNumber)`;
  - `invalidCapability (capNumber)`;
  - `rangeError (min max)`;
  - `failedLookup (wasSource) (LookupFault)`, replacing `depthMismatch`;
  - `untypedRegionExhausted (memoryLeft)`.

  Each site picks its number (`invalidCapability` 558 sites, `invalidArgument` 330).
- **D2b. Heap cost.** *Default:* compiled refusal arms pass the payload as
  unboxed words through their `onErr` continuations, joined to the
  specification by `@[csimp]`, so every refusal reading stays 0 (F4).
- **D3. The fifth FailedLookup word** (a guard mismatch is 5 MRs). *Default:*
  seL4. MR4 is written to the caller's IPC buffer `msg[4]` when the buffer
  resolves, and the length clamps to 4 when it does not.
- **D4. The resolver.** *Default:* `resolveAddressBits`, under seL4's name.
  Lookups are at 64 bits, and the CNode `depth` field retires.
- **D5. Root guards.** *Default:* each deployment keeps its guard, moved into
  the root capability: `virt` 2^58 (the heap gate's large-CPtr reading),
  RPi5 0.
- **D6. Page_Map.** *Default:* seL4. Invoked on the **frame** capability; the
  address space is extra capability 0; the words are vaddr, rights and attr.
  The ASID word goes.
- **D7. SetIPCBuffer.** *Decided by the owner's standing rule:* seL4.
  - The frame capability is extra capability 0, derived into a TCB buffer slot.
  - The kernel reads the buffer through that capability (`lookupIPCBuffer`).
  - The page-table-walk read (`ipcBufferWordPAddr?`, `tlbFillIpcBufferOnCore`)
    retires.
- **D8. Fault handler.** *Default:* MCS.
  - A capability in a TCB slot, set by SetSpace's extra capability 0
    (`tcb.c:1539`).
  - `tcbSetFaultHandler` retires, and fault delivery looks nothing up.
- **D9. Untyped_Retype.** *Default:* seL4's operands.
  - The root is extra capability 0.
  - The words are node_index, node_depth, node_offset and num_objects.
  - num_objects is checked against RangeError(1, the fan-out limit), and the carve loops.
  - The model's caller-chosen object id stays as one word after seL4's six, a
    stated model-only operand.
- **D10. IRQControl_Get.** *Default:* the root is extra capability 0, with
  index and depth.
- **D11. SetPriority / SetMCPriority.** *Default:* the authority TCB is extra
  capability 0 (`tcb.c:1217`).
- **D12. CNode words.** *Default:* seL4's separate words, and `CNodeOpWord`
  retires.
- **D13. Boot buffer placement.** *Default:* a root-server reservation in RAM.
  It is cut from the extension below the region map and subtracted by
  `untypedExtentOf`, as seL4 cuts its rootserver region before making
  untypeds.
- **D14. Boot buffer owners.** *Default:* the root task only (seL4's initial
  thread). The second initial thread is unchanged.
- **D15. Boot-owed writes.** *Default:* the boot entry performs and drains the
  page zeroing and descriptor stores before the first schedule. The base case
  is stated on the drained state.
- **D16. CancelBadgedSends wake.** *Default:* Restart, as seL4 does (SX4
  supplies it).
- **D17. Mint and Mutate data.** *Default:* seL4's `updateCapData`.
  - Re-badging a badged endpoint or notification is IllegalOperation.
  - A CNode capability's data word sets its guard.
- **D18. SchedContext_Unbind of the running thread's context.** *Decided by
  the owner (2026-11-19, "Match seL4"):* refused `IllegalOperation`
  (`illegalState`), as seL4's decode refuses `sc->scTcb == ksCurThread`; the
  model's unbind-and-reschedule path for that case is deleted.
- **D19. A context donated through a notification.** *Decided by the owner
  (2026-11-19, "Map to bound"):* recorded as the receiving thread's `.bound`
  binding, with the notification link kept on the context. seLe4n's
  `.donated scId owner` needs an owner blocked on a reply
  (`donationOwnerValid`), which a notification donation does not have.
- **D20. SX7's remainder.** *Decided by the owner (2026-11-19, "Close and
  split"):* SX7 closes at `v0.37.33` and adds no further behaviour; context
  donation through a notification (SX8), PageTable_Unmap's teardown and
  per-frame W^X (SX42), per-invocation rights (SX43), the Running state per
  core (SX44) and the compound syscalls' invoke phase (SX45) are rows of
  their own.
- **D21. The seL4 conformance table.** *Approved by the owner
  (2026-11-19):* one row per invocation label, sourced from the seL4 source,
  held in code or test data and checked by a test against the decode and the
  return code (SX8.1).
- **D22. SchedContext_Unbind of a context donated through a reply.** *Decided
  by the owner (2026-11-19, "Match seL4"):* Unbind succeeds on a donated
  context, as seL4-MCS's `schedContext_unbindTCB` with `unbindReply` does: the
  context's reply link is cleared, and `donationOwnerValid` is restated so that
  a donation chain may be cut (SX8.3).
- **D23. The seL4 invocations seLe4n lacks.** *Decided by the owner
  (2026-11-20, "New row"):* every invocation label SX8.1's table marks absent
  that no earlier row owns gets a row, now SX72–SX78 (D74, D75), landed before the
  closure (now SX80). `ARM_SMC_Call` stays absent, as in seL4's default build.
- **D24. A thread with no scheduling context.** *Decided by the owner
  (2026-11-20, "Match in SX11", the rows now numbered SX61, SX64 and SX65, D74, D75):* in those rows a thread
  with no scheduling context (`.unbound`, including one whose context SX8.2's
  `maybeReturnSchedContext` returned) becomes unschedulable, as in seL4-MCS,
  which never runs a thread without one. SX8 leaves the scheduler's run rule
  unchanged (SX61.1).
- **D25. SchedContext_Bind of a context heading a reply stack.** *Decided by
  the owner during SX8 ("Flow-checked Bind"):* the two refusals seL4 does not
  make (a context heading a stack, a thread whose frame is on a live stack)
  are lifted, and the checked dispatch admits a bind of a stack's head only
  where every lender on that stack flows to the bound thread. D27 gives the
  rule its static form: the context's label flows to the thread
  (`schedContextBindLabelGate`).
- **D26. The notification lend's lender.** *Decided by the owner during SX8
  ("flow-checked donation"):* a notification lends a context heading another
  thread's reply stack only where that stack's lenders flow to the woken
  thread; otherwise it donates nothing, seL4's "do nothing" branch.
- **D27. The lenders' flow as an invariant.** *Decided by the owner during SX8
  ("Adopt A*"):* every lender on a context's stack flows to the context's label
  (`contextLendersFlow`), carried by every kernel entry, so the lend and bind
  checks read two static labels and no reply object (D25 and D26 in their
  static form).
- **D28. A refused lend.** *Decided by the owner during SX8 ("Donate
  nothing"):* a Call, a received Call or a fault whose lend the label check
  refuses proceeds and lends nothing (`callLendAdmits`, `receiveLendAdmits`).
- **D29. Carrying the reachable pack across a trace.** *Decided by the owner
  during SX8 ("Register and follow"):* the per-entry lender theorems take the
  chain facts as entry premises; carrying `ipcReachable` across a trace is
  registered (`docs/REGISTERED_DEBT.md` table C, two rows) and owned by WS-PK,
  which opens right after WS-SX closes.
- **D30. The notification lend's label rule.** *Decided by the owner
  (2026-11-23, "Equal labels"):* a notification lends its context only where the
  context's label and the woken thread's are equal (each flows to the other).
  The lend is decided by the thread's own binding and writes the context's
  thread end, so a context below the thread would show its domain one bit of
  the thread's state.
- **D31. The donation-origin redirect.** *Decided by the owner (2026-11-23,
  "Match seL4"):* reply_pop gives a context back to the answered frame's own
  caller, as seL4-MCS does; the origin redirect
  (`donationOriginRecipient?`, `SchedContext.donationOrigin`) is deleted (SX12).
- **D32. SX8's close.** *Decided by the owner (2026-11-23, "Wrap up SX8"):*
  SX8 closes at `v0.37.36` with no further kernel work; its remainder becomes
  SX9 (notification-lend assurance), SX12 (D31) and SX25 (one composed
  in-place ReplyRecv path), and the rows after them are renumbered.
- **D34. The cleared observer of the notification lend.** *Decided by the
  owner (2026-11-23, "Finer projection"):* for an observer the context's label
  flows to (and so, under D30, the woken thread's), the projection shows the
  words that decide the lend: the notification's context word
  (`Notification.schedContextCode`), the thread's binding words
  (`TCB.scBindingScCode`, `scBindingOwnerCode`) and the context's thread word
  (`SchedContext.boundThreadCode`).  SX9.1's two-run theorem is stated over
  that projection, not over premises that the two runs agree on those words.
- **D36. The holder-flow invariant.** *Decided by the owner (2026-11-23,
  "New row"):* the invariant that every binding pair (a thread holding a
  context, bound or lent) has the holder's label at or below the context's,
  `L(holder) ⊑ L(context)`, does not land in SX9. It measured as all of SX8's
  context-lender cut again plus about 33 more per-writer proofs (SX10's
  scope). SX9 ships the one receive step that needs it with an explicit
  per-step premise, `receiveLoanReturnHidden`, registered in
  `docs/REGISTERED_DEBT.md`; the new row SX10 holds the invariant and its
  acceptance is that premise's removal. SX10 runs next, so the rows after it
  are renumbered (SX10–SX20 became SX11–SX21). D37 replaces the one-way
  relation with equality and the premise with `bindingLabelsEqual`.
- **D37. Equal binding labels.** *Owner's decision (2026-11-23,
  "Equal labels"):* SX9.1's two-run theorem showed that the one-way relation
  of D36 is too weak. The lend's admission reads the context's thread word and
  the waiting thread's own binding word, and D34 shows each only where the
  object it names is visible. A pair of runs in which a visible thread is bound
  to a hidden context in one run and unbound in the other is low-equivalent,
  satisfies `L(holder) ⊑ L(context)`, and diverges at the lend. So the
  relation is equality: every binding pair (a thread holding a context, bound
  or lent; a context's thread word; a notification bound to a context) has
  equal labels (`bindingLabelsEqual`, read through `twoWayLabelGate_iff_eq`).
  SX9 replaces `receiveLoanReturnHidden` as the receive steps' premise with
  this one predicate, from which the loan-return shape is derived
  (`receiveLoanReturnHidden_of_bindingLabelsEqual`), and the two-run theorem
  takes it of both runs. Still one premise. SX10's invariant (completed in SX13–SX18,
  D38, D40) becomes this equality.  Two consequences recorded in SX10, following from D37 with no new owner
  decision: the return of a lent context to its owner binds the owner, so the
  invariant also says a lent binding's owner has the context's label; and the
  owner and each later owner come off the context's reply stack, so SX8's
  `contextLendersFlow` (D27: every lender on a context's stack flows to the
  context's label) is strengthened in place to label equality, which its
  creating sites discharge from the two-way gates (D33, D35, D30) and the
  invariant at the lend.  The one-way D27 predicate is superseded.
- **D38. SX10's wrap.** *Decided by the owner (2026-11-24, "Wrap, new rows"):*
  SX10 closes at `v0.37.39` at its validated point: the boot base case
  (SX10.1), the owner clause of `bindingLabelsEqual` and the slot-by-slot
  toolkit of its binding words. The rest of the invariant does not land in
  SX10, because one creating site cannot be discharged from the carried
  invariant. A Call lend gives the receiver the caller's context, so its
  thread clause needs `L(receiver) = L(context)`. The Call's gate is two-way
  but checks the caller against the endpoint only at the Call. The receiver
  passed its gate at its own earlier receive, and the state keeps no trace of
  that. The receive-take lend has the same gap the other way round. The only
  state facts are `blockedSenderFlowsToEndpoint` and
  `blockedReceiverFlowsFromEndpoint` (`InformationFlow/Invariant/Composition.lean`).
  Both are one-way and neither is carried across a trace (`ipcReachableUnder`,
  `docs/REGISTERED_DEBT.md` table C, owner WS-PK). So D37's "the step's gates
  make the receiver's label the lender's" needs a state invariant first. SX11
  makes it: every thread blocked on an endpoint carries the endpoint's label,
  as a per-entry stage. SX13 completes the equal-binding-labels invariant on
  it: the rest of the invariant as SX10 first stated it (its preservation, the
  premise moved, the refusals deleted), now SX13–SX18 (D40). The rows after
  SX10 are renumbered (SX11–SX21 became SX13–SX23). No live path was found
  that admits a donating Call or a receive take without the gate on both
  sides; the gap is in the proof, not the kernel.
- **D39. The redirect first.** *Decided by the owner (2026-11-24, "Redirect first").* The
  binding-invariant row (then SX12) stopped at its reply path: the reply's pop
  hands a lent context to `replyDonationRecipient`, which at the bottom of a
  depth-2 out-of-order stack is the context's recorded `donationOrigin` (the
  origin redirect, D31), and no clause of `bindingLabelsEqual` or
  `contextLendersLabelsEqual` names the origin or its back-link
  (`TCB.originScCode`), so the new owner's label cannot be shown to be the
  context's. Not a vulnerability: the back-link is written only on a first push,
  where the donor owns the context, and labels are static; the gap is in the
  invariant. The default deletes the redirect first, as D31 already decided, so
  the reply's recipient is always the answered caller. The two rows swap: the
  redirect deleted becomes SX12 and the binding invariant completed becomes
  SX13. The alternative, a fifth clause naming the origin, would be deleted with
  the field one row later.
- **D40. SX13's wrap.** *The owner's ("Wrap, new rows"; default taken
  2026-11-24, confirmed by the owner's merge of PR #1101).* SX13 closes at `v0.37.42` at its validated point: the binding
  grow and the binding-words leaf lemmas. Its first cut, measured by stubbing
  every failing lender declaration to a fixpoint, needs 37 declarations in 9
  files and a census witness, about 10 sibling lemmas for the summaries that
  forget the binding words, and, uncounted by the stubs, the restatement of 30
  `LendersFrame` theorems: the pops grow the binding views, so they are no
  longer links shrinks. That is well over 1.5 times the row's estimate (owner
  rule D32). The remainder becomes three rows: SX14 (the frame family threaded,
  the pops as labelled steps), SX17 (the creating sites and preservation over
  every writer) and SX18 (the premise moved and the refusals deleted, SX13.2
  and SX13.3 as first stated). The rows after SX13 are renumbered (SX14–SX23
  became SX17–SX26). No live path lends a context across unequal labels; the
  gap is in the proof, not the kernel.
- **D41. The cancel's pop returns to the frame's recorded caller ("Match
  seL4").** *The owner's (default taken 2026-11-24, confirmed by the owner
  the same day).* The cancel's
  donation return (`returnDonationToCancelledCaller`) popped to the cancelled
  thread itself, read from the thread's own reply link, and nothing in the
  pop's pre-state tied that thread to the frame it pops: the labelled pop's
  owner obligation (the recipient's label equals the context's) was not
  dischargeable from the carried invariant, since `contextLendersLabelsEqual`
  names the frame's recorded caller and the owner word, not the cancelled
  thread. seL4's `reply_pop` donates to `reply->replyTCB`, the frame's
  recorded caller. So the cancel's resolver (`cancelledCallerDonation?`) also
  requires the frame to record the cancelled thread as its caller
  (`replyRecordsCaller`, a word compare, allocation-free), and declines
  otherwise; the compiled head cancel (`headReplyCancelInPlace`) reads the same
  word. On every state where the reply linkage holds the two readings agree
  (`cancelledCallerDonation?_eq_unguarded_of_linkage`), as OD1.4's guard did;
  `cancelledCallerDonation?_independent_of_victim` is retired. The other pops
  already pop to a word their own pre-state names: the finalisation's unheld
  pop and head cancel to the reply's recorded caller (`finaliseReply` reads
  `c` off the reply), the pre-receive cleanup to the owner word, and the reply
  to the answered caller, whose obligation the dispatch premise pack's linkage
  discharges with the carry lemma across the reply leg. Alternatives not taken:
  a linkage premise at each cancel's pre-state (unnameable inside the
  finalisation fold, and the row's acceptance allows label equations only), or
  carrying the reply linkage in the lenders stage (its preservation over every
  writer).
- **D42. SX14's remainder split ("Split A then B").** *The owner's (default
  taken 2026-11-24, confirmed by the owner the same day).* SX14 lands SX14.1 at
  `v0.37.43` and wraps there (D32). Its remainder (SX14.2, the frame family
  threaded; SX14.3, the pops as labelled steps), measured on the landed guard at
  45 failing lender declarations in 10 files, a census witness, about 24 pops
  still stated as frames and the creating sites' hypotheses, splits into two
  rows: SX15, the additive part that lands alone on the committed base (the
  sibling lemmas for the summaries that forget the binding words, the
  finalisation steps' binding shrink kept separate from `finaliseWrite`, and the
  one-slot grow toolkit), and SX16, the frame family threaded and the pops as
  labelled steps, one unit because every lender module after Cancel consumes
  the frame family it changes. The rows after SX14 are renumbered (SX15–SX26
  became SX17–SX28). The alternative, one row holding both, would land nothing
  until all of it builds.
- **D43. The notification lend's check stays until coherence is carried
  ("Prove first").** *The owner's (2026-11-24).* SX18.2 first named the
  notification lend's label check (`donationContextFlows`, D30) among the
  refusals the completed invariant makes unreachable. It does not, under the
  carried invariants. The lend goes to the thread the signal wakes
  (`signalWokenThread?`: the notification's bound thread blocked receiving, or
  its wait-queue head), and the step needs that thread's label equal to the
  context's. `bindingLabelsEqual` gives the notification the context's label;
  the thread's equality with the notification is `notificationLabelsCoherent`
  (`IPC/CrossCore/NotificationBindDispatch.lean`), which the boot checks and no
  entry carries (the queue-label-uniformity row of `docs/REGISTERED_DEBT.md`);
  SX11's waiters leave `.blockedOnNotification` out. The live kernel never
  reaches the refusal (the wait and bind gates are two-way and the boot refuses
  an incoherent image); the gap is in the proof. So the check stays until a row
  carries coherence (SX21), and the row after it deletes it at its three sites,
  the signal arm, the declassified signal and the interrupt delivery (SX22).
  The alternatives, deleting it now with coherence as a premise of the three
  signal entries (as the declassified signal's second hop was, gate PR #1096)
  or keeping it for good, were not taken. The Call lend's refusal (D28) is
  unreachable under the carried invariant: the admission asks whether the
  caller flows to the context it holds, and `bindingLabelsEqual` makes them
  equal.
- **D44. SX18's wrap.** *The owner's D32 rule (2026-11-24, "Wrap at
  SX18.1").* SX18 closes at `v0.37.47` at SX18.1, the premise moved. The Call
  lend's refusal (D28), measured before any edit, cannot be deleted as one
  definition: the admission's answer is threaded as a `lend : Bool` argument
  through the gated donation (`applyCallDonationOnCoreWhen`), the gated
  resolver (`callLendSchedContext?`), the in-place unlent arms
  (`callWakesUnlentInPlace`, `receiveCallTakesUnlentInPlace`, the ReplyRecv
  unlent arms) and the Call, fault, receive and ReplyRecv legs, so retiring it
  restates 219 declarations in 57 files that take the argument, well over 1.5
  times the row's estimate. The remainder becomes three rows: SX19 (D28
  deleted, the lend parameter retired), SX20 (notification label coherence
  carried, D43) and SX21 (D30 deleted, D43). The rows after SX18 are
  renumbered (SX19–SX28 became SX22–SX31).
- **D45. Extend the records view, then the coherence stage.** *The owner's
  (2026-11-24, "Extend records view").* Measured when SX20 started:
  `notificationLabelsCoherent` reads a thread's two notification-queue links
  and a notification's bound thread and queue ends, and no frame carried
  per entry keeps them. The records view held a thread's reply view, IPC
  state, thread state and fault flag, and nothing of a notification, so none
  of the 228 records frames that SX11's waiters reused for free keeps
  coherence's reads (a coherence stage over them would be about 380
  theorems, some 2.5 times SX11). The records view gains those fields
  instead, so every records frame keeps them, and the writes of them (the
  bind and the unbind, the notification stores of the signal and the wait,
  the waiter's link, the head's detach and the link-only rewrites) are
  restated as core frames (`RecordsCoreFrame`), which keep the kernel
  records only. That is SX20; the stage is SX21 and the D30 deletion SX22.
  The alternatives, a separate coherence frame proved for every arm (a twin
  of the records family) or a smaller invariant whose queue-head clause is
  an entry premise, were not taken.
- **D46. The label part carried; the queue shape stays with `ipcReachable`.**
  *Default taken (2026-11-25).* Measured when SX21 started:
  `notificationLabelsCoherent` also asks that a thread blocked on no
  notification hold no notification-queue links, and that clause is not
  carriable with no added hypothesis: the send pops the receive queue's head
  and stores it `.ready` without reading its state
  (`endpointSendOnCore`), so "it held no links" needs the queues' shape,
  which `ipcReachable` owns (D29, WS-PK). Every consumer reads only the label
  clauses, so the stage carries `notificationLabelsAgree`: a notification's
  bound thread and queue ends pass its two-way gate, a thread blocked on a
  notification passes it, and a thread's queue links name threads of its own
  label. The boot keeps the full check, which implies the carried form
  (`notificationLabelsCoherent_agree`). The structural clause is a table C row
  of `docs/REGISTERED_DEBT.md`, owned by WS-PK beside `ipcReachable`.
- **D47. SX22's wrap.** *The owner's D32 rule (2026-11-25, "Land SX22.1
  alone").* SX22 closes at `v0.37.51` at SX22.1. The check was proved true at
  every site before any edit: the woken thread has its notification's label
  (`notificationLabelsAgree`, carried since SX21) and the notification its
  context's (`bindingLabelsEqual`), and the check is the two-way gate between
  those two labels. The measurement found a fourth site the row did not name:
  the completed-signal arm of a receive (`completeSignalArm`, and the ReplyRecv
  arm that completes a signal), whose lend runs after the checked wait, and
  the wait's two-way gate gives the same equality; the check is deleted there
  too. SX22.2, measured next, does not fit beside it: the records view keeps
  no endpoint queue link (`TcbRecordView`), so no carried frame keeps the
  neighbours' labels the teardown reads, and carrying them is the SX20 and
  SX21 pattern again (the view extended, its writers restated as core frames,
  then a stage), well over 1.5 times the row's estimate. The remainder becomes
  two rows: SX23 (the records view extended with the endpoint queue links,
  as D45 extended it with the notification fields) and SX24 (the endpoint
  queue links' labels carried, the queue arms' `hTeardownProj` discharged).
  The rows after SX22 are renumbered (SX23–SX32 became SX25–SX34).
- **D48. SX25's wrap.** *The owner's D32 rule (2026-11-25), applied before
  the bulk was written.* Measured before any edit: a reply-receive has five
  reply arms (no pop, donated, held, unheld, unlinked), three receive legs
  (block, Send take, Call take), three answers (message, capabilities, fault)
  and two lengths, 90 shapes in all; 37 are in place under 46 per-shape
  functions (16,891 lines across the thirteen modules, `RefusalCarryingReplyRecv`
  and the four modules that build on them), and 11 of the 15 guards the
  receive legs read across the reply arms exist, each written for its shape.
  One composed path over all 90 measured at 6–8 sessions against the row's 3.
  SX25 keeps the reply leg over all five arms, its guard family (the four
  missing guards filled), and the composed blocking receive for every answer
  and length under one `_eq`, and retires the blocking modules. The remainder
  becomes two rows: SX26 (the Send-take leg composed) and SX27 (the Call take
  with its donation and holder deschedule, and the row's final acceptance).
  The rows after SX25 are renumbered (SX26–SX34 became SX28–SX36). The
  narrowed row ran about twice its estimate (one QEMU run found the held arm's
  guard unreachable, and the retirement moved what surviving files read
  first); the coordinator ruled it finished whole rather than split again,
  because the superseded per-arm modules must be deleted in the cut that
  supersedes them.
- **D49. SX27's wrap.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator during the row.* Measured before the bulk: the Call take still
  had 27 shapes to bring in, about 4.5–5.5 sessions against the row's 2–3.
  SX27 keeps the Call take composed for the five reply arms, the three answers
  and both lengths under one `_eq`, the Call-take arms of
  `RefusalCarryingReplyRecv.lean` restated over one out-of-line selector, the
  three Call-take modules retired, the store-reader hygiene rows regenerated,
  the final C size and compile-time acceptance, and the QEMU steps of the
  Call-take shapes with a scenario to build on. The remainder becomes one
  new row, SX28: QEMU scenarios for the remaining Call takes and the eight
  Send-take shapes carried from SX26.1, and a measurement of a server
  holding its own scheduling context taking a Call on any arm (brought in
  place if it is reachable and allocates). The rows after SX27 are
  renumbered (SX28–SX37 became SX29–SX38). During the row, the fault-answer
  Call takes were found to have no lane to build on: the fault lane's root
  task holds its own context, so a Call queued there is not lent, and a lane
  whose server holds none is new work. Their steps moved to SX28.1 with the
  other new scenarios. Before SX27 merged, the `queued-caller-*` scenarios
  its steps were built on were found to run the rendezvous arm, not the
  donated arm (the partner they answer holds no context, so its `Call` lent
  nothing; a debug-only build whose selector refuses the rendezvous arm
  confirmed it): SX27's QEMU steps are the rendezvous and unlinked arms'
  Call takes at 120 words, granting a capability and both (six shapes), and
  the donated arm's six Call-take shapes moved to SX28.1.
- **D50. SX28's wrap.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator before the bulk.* SX28.2's measurement was run first: a server
  bound to its own scheduling context whose reply-receive takes a queued
  `Call` on the rendezvous arm read 141 heap cells (3,168,520 bytes) at the
  first call and at steady state, on both lanes; three of the cells (1 MB
  each) are the object store's table copied on the general path, which
  writes the store while it still shares it (twice under `storeObject`, once
  under `enqueueRunnableOnCore`'s `modifyObject`). On the rendezvous and
  unlinked arms the Call-take guard admits a server holding no context, or
  one whose context the receive returns, and on the unheld arm a server
  holding none; a server bound to its own falls to the specification's
  general path. The donated arm never meets one: its pop's guard
  (`replyPopsInPlace`) needs the context the reply heads bound to the
  server, so the server holds the lent context and the pop unbinds it. So
  18 shapes reach the general path (three arms, three answers, two lengths).
  The row measured at 3.25–4.25 sessions against 2. The coordinator kept it
  whole, because the guard split, the lend flag and the selector are shared
  by the three arms. SX28 keeps the context-holding server's Call take in
  place on the rendezvous, unlinked and unheld arms (no lend, as the held arm
  takes it), its equality over the arm, the restated selector and arms, and
  its QEMU steps.
  The remaining QEMU scenarios (SX28.1, including the donated arm's six Call
  takes) become one new row, SX29. The rows after SX28 are renumbered
  (SX29–SX38 became SX30–SX39).
  *The owner's ruling (2026-11-26).* During the row the general path's three
  1 MB copies were traced to their cause: the refusal-carrying wrapper keeps
  the pre-state live for its error arm across an `Except`-returning operation
  that writes (`replyRecvRendezvousR`, `match replyRecvTransferOnCore … st
  with … | .error e => .error (e, st)`), so every store write inside it meets
  a shared table and copies it. The reply-receive chain
  (`endpointReplyRecvAnsweringOnCore`) has about 33 refusal exits, about 28
  of them after a write, so no read-only check on the pre-state is cheap
  enough to absorb into SX28. The owner ruled:
  - the row is kept whole;
  - the donated arm gets no compiled own-context branch or instance: a lemma
    closes it (`replyPopsInPlace` needs the head context bound to the server,
    so the take always lends), and a Tier 3 negative anchor refuses such a
    branch;
  - SX28 does not carry the copy fix. Its measurement step goes through the
    in-place take, so it reads 0; the general path's copy, with its cause,
    is SX29's;
  - the sweep of every refusal wrapper that keeps the pre-state across a
    writing operation is a new row, SX29, with ReplyRecv moved to seL4's
    order (the reply leg commits, and a refusing receive reports the state
    it stopped in, as seL4's `handleReplyRecv` does, with no undo) and an
    IR- or C-reading gate. The rows after SX28 are renumbered again
    (SX29–SX39 became SX30–SX40).
  The own-context guard also requires that no notification is bound to the
  server, as the held arm's does; a server with a bound notification stays on
  the specification's path and is not refused.
- **D51. SX29's measurement and the owner's rulings.** *SX29.1 was run
  first; the owner ruled on it (2026-11-26).* The set was derived from the
  Lean IR the C emitter prints, over the closure of the 12 committing
  exports (8,241 IR declarations with the compiled closure's replacement
  edges): a call that passes the state at a destructive position while the
  caller keeps it live, so the callee meets a shared state and copies it.
  It found 1,548 such holds, 327 (caller, callee) pairs, over 147 source
  functions, in seven classes: (a) wrappers whose hold drops once their
  callee reports its stopped state (19); (b) ReplyRecv's refusal wrappers
  and its composite (12); (c) invocations that refuse after a write where
  seL4 decodes first (17); (d) specification bodies that refuse after a
  write and report their entry state, exits seL4's C does not have (35);
  (e) the pre-state read after a write, no refusal involved (50); (f) a
  field of the state held across a write (10); (g) the boot, run once (4).
  The closure applications whose callee the IR does not name (1,336 in
  305 declarations) are not counted. The text count of SX28 (58 sites) is
  only a pin. The measurement put the whole sweep at about 17–24 sessions
  against the 8–12 SX29 carried. The owner ruled:
  - *Placement.* SX29 keeps ReplyRecv (class b) and its legs' own holds.
    The gate is a new row, SX30, landing with a pinned list that may only
    shrink and refusing every closure call it cannot resolve. Classes (a),
    (c), (d), (e) and (f) away from the reply-receive chain become a new
    workstream, WS-CK, opening after WS-SX closes
    ([`REFUSAL_CHECKS_FIRST_PLAN.md`](../dev_history/planning/REFUSAL_CHECKS_FIRST_PLAN.md)).
    Class (g) is out of scope: the boot runs once. The rows after SX29 are
    renumbered (SX30–SX40 became SX31–SX41).
  - *seL4's order, both ways.* seL4 has no `handleReplyRecv`: ReplyRecv is
    `handleSyscall`'s `case SysReplyRecv` (`src/api/syscall.c`), which runs
    `handleInvocation(false, false, true, true, reply)` and then
    `handleRecv(true, true)`, skipping the receive only on preemption.
    `handleInvocation` returns `EXCEPTION_NONE` on a syscall error, so a
    refused reply does not stop the receive; `handleRecv` undoes nothing
    the reply committed. A refused reply reports its error and the receive
    still runs (SX33, D60). A receive the kernel refuses after the reply
    step reports the state after the reply (SX34, D60's option (b)). A
    refused receive capability does not yet follow the ruling, which this
    record earlier stated it did. A capability that is not found, is of the
    wrong kind or lacks the receive right is resolved on the entry state,
    before the reply runs, and faults the whole syscall there. seL4's
    `handleRecv` resolves it after the reply, so the deviation is D63's and
    SX36 fixes it. seL4's receive-side capability refusals are capability
    faults on the caller (`handleFault`), and so are seLe4n's since SX3
    (`receiveGateRefuses`). The receive leg's other refusals, each off the
    invariant, are error returns; seL4's `receiveIPC` has none of them.
  - *Checks first.* Each refusal after a write on the reply-receive path
    moves before the first write, as a read-only check on the leg's entry
    state, and each fast form keeps an unconditional equality to its
    specification, with no invariant assumption.
  - seLe4n's features stay: the dual queue never holds a half-unlinked
    state, the flow gate runs before anything observable on each leg, the
    non-interference proofs are restated, not dropped, the lock sets stay
    and nothing allocates. A conflict with any of them goes to the owner.
  The seL4 sources read are `src/api/syscall.c`, `src/object/endpoint.c` and
  `src/kernel/thread.c` at seL4 commit
  `f6978b12e0662da10fc226c5e60ef1f0f7d6fec4` (2026-03-10, master); each file
  is byte-identical there and at `a95bf634`, the parent of `828de76c`, the
  next change to `syscall.c`, which touches only the interrupt entry.
- **D52. SX29's wrap.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator (2026-11-26).* SX29 ran clearly past its 5–7 sessions, and
  the composite waits on two owner questions: what a reply-receive whose
  reply refused and whose receive then ran reports, and WS-CK's order
  beside WS-PK (D29). So SX29 is wrapped at its validated legs:
  - SX29 keeps the legs checks first, as landed: the reply, the splice, the
    pop, the receive's three steps (the migrated cleanup, the handoff, the
    capability receive), and the receive body for plain senders, blocking
    receivers and call senders. Each has an unconditional `@[csimp]`
    equality to its specification. The IR measurement fell from 1,548 holds
    to 1,498, and no hold has a checked form as its caller.
  - The composite in seL4's order (`endpointReplyRecvAnsweringOnCore` and the
    12 class (b) wrappers carrying their callee's state, with the invariant
    and non-interference proofs restated) becomes a new row, SX30. Its
    acceptance: the general path's step reads no 1 MB cell, and then the
    legs are measured again, since a copy made early hides a later hold.
  - The rows after SX29 are renumbered (SX30–SX41 became SX31–SX42): the
    gate is SX31, the QEMU scenarios SX32, the lock-set ceiling SX41 and
    the closure SX42.
  *The reading.* With the in-place take un-routed locally, the own-context
  reply-receive taking a queued `Call` through the general path read 110
  cells (1,061,184 bytes) on both lanes, at the first call and at steady
  state, against SX28's 141 cells (3,168,520 bytes, three 1 MB cells). One
  1 MB cell remains: the object table copied by the reply leg's first store
  (`storeObject` under `endpointReplyOnCoreChecked`), because the composite's
  later reads of the pre-state and the wrapper's error arm still hold it.
  That cell is SX30's.
  *The C.* `RefusalCarryingReplyRecv.c` is 12,944,474 bytes, 2,639 over
  SX28's 12,941,835, and its standalone compile took 488 s and 500 s on
  two quiet runs and 542 s cold, against 479 s and 476 s. Its source is
  unchanged, so the growth is inferred to be the legs' checked forms
  inlined into it. The bound is carried to SX30, which must bring the
  file back to 12,941,835 bytes or less and about 480 s or less,
  measured against a kept copy of SX29's generated C so that the
  difference can be localized.
  *The fallbacks.* Each checked form falls back to its specification where
  its read-only check fails, and the specification still holds its entry
  state there. The receive body takes the specification when a slot it
  writes is not present (`findsKey`; an insert at a present key never
  resizes, so a present slot is written in place at any load), when the
  receiver is reserved or
  is the sender, when the blocking receiver holds a donated context or is
  not admissible to the queue, or when the stasher's reply record is not in
  place. A call sender with a reply link or without one takes it on the
  same terms.
- **D53. SX30's split.** *The owner's D32 rule (2026-11-25), applied by the
  coordinator (2026-11-26).* SX30's measurement put the row at about 7.5
  sessions against its 2–3, and found why: the composite answers its caller
  last. `replyRecvAnswerCaller` runs after the receive and the
  priority-inheritance handoff, so on a refused receive the state "after the
  reply" has the caller ready with its fault record still set and its frame
  not written, and it fails `kernelRecordsSound`. A refused receive cannot
  report that state. So the row is split:
  - SX30 moves the caller's answer into the reply step on every path, in
    seL4's order (`doReplyTransfer` wakes the caller and writes its frame or
    answers its fault before `receiveIPC` runs). No refusal changes: what
    refuses today refuses the same way. The in-place equalities over the
    composite are restated, unconditionally, and the invariant and
    non-interference proofs the move touches with them. SX30 also states
    the lemma SX31 needs: the state after the reply step satisfies the
    invariant families. This is the owner's ruling, 2026-11-26
    ("seL4 order"). The alternative, a tail on the refusal path only, would
    make SX30 unnecessary.
  - SX31 is the refusal order and its proofs: a refused reply lets the
    receive run, a refused receive reports the state after the reply, the
    12 refusal-carrying wrappers carry their callee's state, the report's
    consumers gain that third case, the non-interference proofs cover it,
    and the last 1 MB cell goes (old SX30's acceptance). Two rulings
    are SX31's, each the owner's ruling, 2026-11-26: a flow-denied reply counts as a
    refused reply, so the receive runs; and a refused reply's error is
    dropped, as in seL4, so the thread sees the receive's outcome.
  - The rows after SX30 are renumbered (SX31–SX42 became SX32–SX43): the
    gate is SX32, the QEMU scenarios SX33, the lock-set ceiling SX42 and the
    closure SX43.
  *Decided (the owner, through the coordinator, 2026-11-26).* seL4's reply
  step also takes the server off the run queue when the pop takes its
  context (`reply_pop` → `schedContext_donate`), and seLe4n's
  priority-inheritance reversion belongs to the reply as well. Both stay
  after the receive on the successful path (`replyRecvPostReceiveDonation`),
  because seLe4n keeps the running thread on its run queue and the end state
  matches seL4's once `schedule()` re-enqueues the current thread: a server
  descheduled before a receive that takes a queued `Call` and is handed its
  context would otherwise be left ready but off every queue (PR #822's
  review). The refused receive (SX33) applies them as the outcome with
  nothing received, which is the state seL4 reaches there. A final state
  that differs from seL4's here is a defect, to be reported.
- **D54. SX30 wrapped again.** *The owner's D32 rule (2026-11-25), applied by
  the coordinator (2026-11-26).* SX30's second session measured the move at
  about 5–6 sessions: the composed in-place theorems state the composite at
  an abstract transfer output and answer, and moving the answer before the
  receive puts it under every receive-side step, which needs commutation
  lemmas that do not exist (`DeliveryCommute.lean` covers only message-slot
  writes). So:
  - SX30 lands the commutation toolkit (the answer's writes, including the
    fault record, the physical-write log and a run-queue removal, against
    the receive side's appends, requeues and walks) and a theorem that the
    answer-first composite equals today's, unconditionally where it can be,
    otherwise under the weakest premises, listed. The definition is not
    switched in SX30.
  - SX31 (new) switches the composite to answer-first and restates the
    composed in-place theorems, the invariant families and the write sets,
    and adds the lemma the refusal row reports from.
  - The rows after SX30 are renumbered (SX31–SX43 became SX32–SX44): the
    refusals are SX32, the gate SX33, the QEMU scenarios SX34, the lock-set
    ceiling SX43 and the closure SX44.
- **D55. SX30 wrapped at its toolkit.** *The owner's D32 rule (2026-11-25),
  applied by the coordinator (2026-11-26).* SX30's third session landed the
  answer as one answer-slot write, its commutation family (with the
  message-slot family restated as its identity instance), the receive
  side's stores, the queue pop and the physical-write log, and measured the
  rest of the toolkit and the equality at about 3–4 sessions. So:
  - SX30 lands what is built, proof-only, at `v0.37.59`. Its consumer is
    SX31.
  - SX31 (new) is the rest of the toolkit and the answer-first equality, one
    theorem over every answer kind. A fault abandon's run-queue removal
    commutes with the receive's appends, requeues and removals of other
    threads only when the run queue's links are consistent, so the theorem
    takes `runQueueRefined ∧ objects.invExt` for that case, inside the one
    statement. This is the default; the theorem is not split by answer kind.
  - *The physical-write log.* The answer's overflow words and the receive's
    capability transfer (which records an unwrapped badge) land in the log
    in different orders under the two compositions. Answer-first is seL4's
    order, the addresses written are distinct, and memory after the log is
    drained is equal. The equality therefore carries a log premise (an
    answer that writes no overflow word, or a transfer that records
    nothing) or states the log up to that order; it is not a defect.
  - The rows after SX30 are renumbered (SX31–SX44 became SX32–SX45): the
    switch is SX32, the refusals SX33, the gate SX34, the QEMU scenarios
    SX35, the lock-set ceiling SX44 and the closure SX45.
- **D56. A dequeued run-queue entry clears its links.** *Found in SX31;
  the coordinator's ruling (2026-11-26), taken inside SX31 under the rule
  that errors found along the way are fixed in the PR that finds them.*
  - *The finding.* `RunQueue.remove` marked the entry not queued but kept
    its four links (`prev`, `next`, `bucketPrev`, `bucketNext`), while
    `TCB.detachRun` already cleared the thread's own. An append writes the
    old tail's `next` (and the bucket tail's `bucketNext`), so a thread that
    was the tail when another thread joined and was dequeued afterwards kept
    a link to the joiner, and one dequeued first did not. The queue itself
    was the same either way: these are dead links in an unqueued entry,
    read only while the entry is queued and rewritten by any re-append. It
    is not a vulnerability. But the state depended on the order of a
    removal and another thread's append, so the fault abandon's equality
    across the receive leg (the reply leg wakes the caller as the tail, the
    receive leg wakes a plain sender onto the same core) was false as a
    state equality.
  - *The change.* `RunQueue.remove` (`unlinkLinks`) now clears the four
    links with the flag. This is seL4's own state: `tcb_queue_remove`
    (`src/object/tcb.c`, seL4 `f6978b12`), called from `tcbSchedDequeue`,
    sets whichever of the dequeued thread's `tcbSchedPrev` and
    `tcbSchedNext` is not already `NULL` to `NULL`.
    The clearing is in place, so nothing allocates, and no `@[csimp]`
    equality gains a premise.
  - *The second change* (the coordinator's ruling, 2026-11-26). With the
    links cleared, the resize check still depended on the order:
    `RunQueue.setLink` was `RHTable.insert`, which checks the load threshold
    on every call, a rewrite of a present entry included. A removal's
    rewrites made after another thread's first insert could grow the table
    where the same rewrites made before it did not (SX31's `RQ2`
    counterexample: a core whose link table holds 11 keys of 16 with only the
    caller queued ends at capacity 32 in one order and 16 in the other). So
    `setLink` now rewrites a present entry in place (`RHTable.mapValueAt`,
    no resize check: a rewrite adds no key) and inserts only a thread's first
    entry, the shape its compiled form already had; that compiled form and
    its `@[csimp]` are retired, the specification being the compiled shape.
  - SX31 is therefore not proof-only: these are its two compiled changes.
- **D57. The fault abandon leaves the answer-first equality.** *The
  coordinator's ruling (2026-11-26), reversing D55's "one theorem over every
  answer kind, not split by answer kind".* SX31's equality covers the
  ordinary answer and the fault restart, one theorem over those two. The
  abandon (a declined fault reply) deschedules the caller, and the RQ2
  counterexample (D56) showed the run queue's state depending on whether
  that removal ran before or after the receive's run-queue writes. D56
  removes the difference, but carrying the abandon through an equality
  still needs a commutation family for the run queue (the removal against
  the wake, the receiver's removal, the holder's deschedule and the
  priority requeue, at the queue record, the TCB links and the scheduler)
  and a thread-state generalisation of the answer slots, measured at 2–3.5
  sessions. SX32 switches the definition anyway, so it restates the
  abandon's downstream proofs directly on the switched composite; the
  commutation buys nothing SX32 does not already do.
- **D58. The quiet branch reads its buffer frame per consumer.** *SX32's
  finding 1, the coordinator's ruling (2026-11-26): route (a), the generic
  ledger family.* An ordinary answer longer than four words stages its
  overflow words by recording them in the physical-write log, so SX31's
  equality gains a second premise beside the short message (D55): the
  dequeued sender asks to transfer nothing, so the tail records nothing and
  commutes with the recording (`replyRecvReceiveTail_ledger`), and every
  result of the tail reads the caller's IPC buffer as the reply step left it
  (`ipcWordReadsAgree`). No generic buffer frame of the tail exists; each
  consumer proves it on its own path.
- **D59. Both fault kinds answer first in the compiled forms.** *SX32's
  finding 2, the coordinator's ruling (2026-11-26): option B.* seL4's
  `doReplyTransfer` runs `handleFaultReply` before `handleRecv` for a restart
  and an abandon alike, so the block, take and Call-take fault performers run
  the answer on the popped reply leg and the tail on the answered state. Each
  `@[csimp]` stays unconditional: the receive, take and Call-take guards the
  tail reads are carried across the answer (`answerGuardFrame`: every slot
  but the caller's agrees off its run links, and the caller's keeps the codes
  the guards read). The duplicate fault forms that answered last are retired.
- **D60. A refused reply lets the receive run; a pop refusal refuses the
  whole syscall.** *SX33's first piece and the coordinator's ruling
  (2026-11-26).* seL4's `doReplyTransfer` returns with nothing to do when
  the reply's caller is gone or not blocked on reply, and `handleRecv` then
  runs. So a reply-receive whose caller is not found or not waiting
  (`replyRecvCallerAwaitsReply`), or whose reply leg the flow gate denies, now
  takes the receive alone, the busy reply's holder cancelled where the flow
  admits it; the choice is made in one place (`replyRecvReplyAnswers`). Before,
  the first two refused the syscall at the pre-state. Both are reachable only
  off the invariant (`replyCallerLinkageReciprocal`: a reply's caller is a
  stored thread blocked on that reply), and a flow-denied reply's outcome is
  unchanged (the receive cancels no one and refuses `.replyCapInvalid` on the
  busy reply). seL4's `reply_pop` cannot fail, while seLe4n's pop
  (`replyRecvPopDonation`) has defensive refusals; under the ruling, a pop
  refusal is checked before the reply leg and refuses the whole syscall with
  nothing written, and it is not a refused reply. *Reachability, checked:* no
  pop refusal is reachable on a state that holds the IPC bundle, the chain
  invariant, the binding pair and the dispatch's stated coherence hypothesis.
  The caller's sentinel arm is excluded by the reply leg's own lookup (which
  refuses a reserved id). The holder's is excluded by the binding pair (the
  holder is a stored thread), since no transition stores a thread at the
  reserved id (retype validates its child through `validateObjIdArg`); no
  invariant states that, so it rests on this reasoning. The reply-stack
  resolver's refusals (head, frame below, its caller) are excluded by
  `replyStackOuterCallerResolves_of_chainWellFormed` (the relaxed chain form
  at the answered head is enough, since it reads only the frame below). The
  bound-thread guards are vacuous (`replyFrameHeadHolder?` reads them on the
  same state), and the late thread lookups and the holder's binding guard are
  excluded by the binding pair. The outer caller's guard (`outerCallerAcceptable`)
  is derived in part: the caller is a stored thread blocked on reply
  (`replyCallerLinkageReciprocal`'s backward half) and differs from the
  answered caller (the two hold different reply objects). Its other two
  clauses (it is not the holder, and it holds no loan) are the stated coherence
  hypothesis `replyStacksSettleOnWaitingDonors` (`replyStackOuterCallerValid`),
  which the dispatch payoff already takes and which is not derived. Each
  refusal therefore stays as a defensive check, not deleted. *The
  coordinator's ruling (2026-11-26):* accepted for SX33. Deriving the two
  clauses from a chain invariant over `Reply.caller`, and stating that nothing
  is stored at the reserved id, is registered debt ("The reply pop's
  outer-caller guard rests on a stated hypothesis" in
  `docs/REGISTERED_DEBT.md`), owned by WS-SX with SX80 as its closure row.
  *The check, placed (SX33's second piece).* The arm's transition
  (`replyRecvTransferOnCore`) reads the pop's admission (`replyRecvPopAdmits`)
  on its entry state and refuses `.invalidArgument 0` before the reply leg
  writes. The admission is the pop's own commit test read ahead of the leg
  (the leg writes no context, no other frame and no binding, and keeps a head
  frame's links), with one term the leg's wake would change: the kept pop's
  outer caller must not be the answered caller (`keptPopOuterIsNot`). It is
  exact against the pop on the leg's state (`replyRecvPopDonation_ok_of_admits`,
  `replyRecvPopAdmits_of_pop_ok`, under `objects.invExt`), and each fast form's
  in-place guard implies it with no invariant (`ReplyRecvArm.Admits.popAdmits`,
  `ReplyRecvArm.LegAdmits.popAdmits`), so every `@[csimp]` stays unconditional.
  One refusal is new: a caller whose reply link names a frame other than the
  one answered (`replyRecvCallerFrameIs`) is refused, since the leg's removal
  would then edit that frame's neighbours, which the admission cannot read
  ahead. It is off the invariant (`replyCallerLinkageReciprocal`). The new
  refusal's code is `.invalidArgument 0`, the pop's own sentinel code; before,
  a pop refusal reported the pop's own error. *The refusal arms the general
  path keeps (the coordinator's ruling, 2026-11-26).* The admission
  implies the pop on the leg's state only under `objects.invExt`, because
  every read across a store at another key needs it
  (`RHTable.get_after_insert_ne`), and `invExt` is a proposition the code
  cannot test. So the composite keeps its post-leg pop `.error` arm and its
  leg `.error` arm, and they run only on a state whose object table fails
  `invExt`: defensive checks, as SX29's fallbacks are. The fast forms' in-place
  guards make the same reads without `invExt`, so their equalities stay
  unconditional. *The owner's ruling (2026-11-26):* `objects.invExt` goes
  into the object table's type, as WS-CK's first row, CK1
  ([`REFUSAL_CHECKS_FIRST_PLAN.md`](../dev_history/planning/REFUSAL_CHECKS_FIRST_PLAN.md)), on which
  the checks-first rows build. There every checks-first form gets its
  unconditional equality without an in-place guard, and the two arms above
  (the composite's post-leg pop `.error` arm and its reply-leg `.error` arm),
  which run only off `invExt`, are retired as unreachable by type. Nothing
  else in SX33 changes. *A refused receive (the ruling's option (b)).* A receive the
  kernel refuses after the reply step reports the nothing-received outcome
  (the priority-inheritance reversion, and the holder's deschedule where the
  pop returned a context, D53) on the state the receive returned. That state
  carries the receive's own context return (`receiveReturnSchedContext`),
  which seLe4n runs before the receive's checks and seL4 runs after
  `handleRecv`'s lookup. That is the only difference from seL4 for a receive
  refused after the reply step, and each such refusal is off the invariant.
  The receive capability's refusals (not found, wrong kind, no receive
  right) are reachable on invariant states. They never reach this case
  because the capability is checked on the entry state, before the reply
  runs, and faults the whole syscall there. That is a deviation, recorded
  in D63 and fixed by SX36. Deciding the receive's refusals
  first, before the context return (option (c)), needs frames across that
  return, each under `invExt`; it becomes cheap once `invExt` is in the
  table's type, and belongs to WS-CK's CK1 under the owner's ruling above. The post-receive donation refuses at its
  sentinel (`applyRendezvousCallDonation`, `.invalidArgument 0`, read up
  front) and inside the donation it performs (`donateSchedContext`: the
  context missing or not bound to the donor, the donor's thread missing, its
  push frame refused), each off the invariant; an earlier reading of this
  record said the sentinel was its only refusal, which D61 corrects. The receive's capability transfer never refuses
  (`receiveTransferCaps_ok`: an install that fails transfers fewer
  capabilities, as seL4's `transferCaps` does). *The signal arm.* A
  reply-receive whose receive completes its bound notification
  (`replyRecvCompletesSignalArm`) replies through the `.reply` arm's transfer
  (`replyTransferOnCoreChecked`, `endpointReplyCrossCoreDispatch`), whose pop
  (`applyReplyDonationOnCore`) and recorded-server sentinel refuse after the
  reply leg's writes and report the entry state. The admission above does not
  cover that arm. Those exits are off the invariant only; under the
  coordinator's ruling (2026-11-26) they are not SX33's work and are listed,
  with the admission design (the two sentinels read on the entry state, the
  pop's commit test read before `endpointReplyOnCore`), in WS-CK's CK2 row
  (class (d)) in [`REFUSAL_CHECKS_FIRST_PLAN.md`](../dev_history/planning/REFUSAL_CHECKS_FIRST_PLAN.md).

- **D61. SX33 wrapped at its validated pieces; the refusal-carrying
  composite is SX34.** *SX33's measurement and the coordinator's ruling
  (2026-11-26), under the owner's D32 rule.* The composite's refusal-carrying
  form has to report the state each step stopped in. The reply leg and the
  receive leg already hand back the state they stopped in, so those cost
  nothing. The pop (`replyRecvPopDonation`, off `objects.invExt` only) and the
  post-receive donation (`replyRecvPostReceiveDonation`, its refusals off the
  invariant, D60) return no state on a refusal. Reporting the state they were
  handed keeps it live across them, and their first store then copies the
  object table on the success path of every general-path call whose pop or
  donation writes: a regression on a real path, so it is refused. The ruling:
  refusal-carrying forms of the pop and the post-receive donation, down to
  their stores, each returning its input where its refusal precedes its first
  write (so nothing is held) and carrying the state at that point where it
  follows one, become a new row, SX34, with the rest of the composite's report
  change (the refusal-carrying composite, the 12 wrappers carrying their
  callee's state, the report consumers' third case and the non-interference
  proofs restated), the general path's 1 MB cell and the C bound. The report
  change lands whole in SX34, not in part in SX33. SX33 keeps pieces 1 and 2
  (a refused reply lets the receive run; the pop's admission read before the
  reply leg), the nothing-received outcome (`replyRecvNothingReceived`) and
  the composite's entry-state reads taken before the reply leg
  (`endpointReplyRecvAnsweringOnCoreChecked`, an unconditional `@[csimp]`).
  Where SX34's donation forms reach code WS-CK's CK2 also owns, SX34 does it
  for the reply-receive path only, and CK2 cites it.
  - The rows after SX33 are renumbered (SX34–SX45 became SX35–SX46): the
    gate is SX35, the QEMU scenarios SX36, the lock-set ceiling SX45 and the
    closure SX46.
- **D62. SX34's donation is admitted before its first write.** *SX34's
  measurement and the coordinator's ruling (2026-11-27), the owner's
  checks-first ruling (as for the pop's admission, D60), so no new card.*
  `donateSchedContext` refused at four points after a store: the pushed frame
  named as its own predecessor, a frame below that does not resolve, and the
  donor's and the server's thread lookups. A refusal-carrying form carries the
  state at that point, a donation half done, and the report consumers' families
  that take only `objects.invExt` cannot refute it. The ruling: an admission
  (`donationPushRefusal?`) asks the three of those the state handed in can
  answer, on that state, before the first store, with the error the later check
  gives. The donor's lookup needs no admission: its key holds a thread, and no
  store before it writes a thread.
  - **The pair, under `objects.invExt`.** An admitted donation refuses only on
    the state handed in (`donateSchedContextR_stops_at_entry`, lifted to the
    rendezvous donation as `applyRendezvousCallDonationR_stops_at_entry`), and
    a donation that succeeds was admitted (`donationPushRefusal?_eq_none_of_ok`).
  - **The fast forms.** The in-place donation's guard implies the admission
    with no invariant (`donateSchedContext_eq_inPlace` discharges it from its
    own hypotheses), so every `@[csimp]` stays unconditional.
  - **The defensive checks.** The four checks after the stores stay. They run
    only off `objects.invExt`, and WS-CK's CK1 retires them.
  - **Scope.** The admission is in the shared `donateSchedContext`, so the
    `.call` and `.receive` donations are checked first too. On a state with a
    well-formed object table their results are unchanged. The admission refuses
    exactly where a later check would have, with the same error, because the
    stores before those checks write a context, Replies and the donor's thread
    at keys that hold no Reply the admission reads and no thread but the donor.
    That is a theorem (`donationPushRefusal?_some_exact`): on an
    `objects.invExt` state whose earlier checks pass and whose admission
    refuses, the donation as it stood before the admission (the context's
    store, the frame push, the donor's lookup and store, the server's lookup,
    then any continuation) refuses with the admission's error.
- **D63. ReplyRecv's receive capability is resolved after the reply, as
  seL4's `handleRecv` resolves it; the passive server stays current until
  the scheduling point.** *SX34's sixth session's finding and the
  coordinator's decision (2026-11-27), under the owner's standing rules (an
  seL4 deviation is fixed; rows stay bounded under D32). The current slot
  follows the owner card's recommended option; the card is still pending.*
  - **The finding.** A ReplyRecv whose reply is valid and whose receive
    capability is not found, of the wrong kind or lacks the receive right
    faults the whole syscall on the entry state. The reply never runs, and
    the caller stays blocked on it. The receive capability is resolved before
    the arm: the operand lookup and the receive gate in
    `dispatchOperandCheckedKW` (`RoutedArms/Report.lean`, `receiveRefusedAt`),
    the arm's slot checks in `replyRecvOperandArmThenTaintR`
    (`RefusalCarryingReplyRecv.lean`), and the fault delivered on the state
    the lookup was handed (`FFI.lean`, the lookup arm of the syscall
    dispatch). These refusals are reachable on invariant-holding states.
  - **seL4's order.** seL4-MCS's `case SysReplyRecv` (`src/api/syscall.c`)
    runs `handleInvocation` on the reply capability first and then
    `handleRecv(true, true)`. `handleRecv` looks the receive capability up on
    the state after the reply, and a failed lookup, a capability of the wrong
    kind or one without the receive right raises
    `seL4_Fault_CapFault(epCPtr, true)` through `handleFault` on the current
    thread. The caller has its answer by then.
  - **Corrections.** D51's record of the ruling said a refused receive
    reports the state after the reply. That is true of the refusals after
    the reply step (D60's option (b)), not of the receive capability's, and
    D51's text now says so. Its sentence that seLe4n's receive-side refusals
    are error returns predates SX3: the capability refusals are capability
    faults, and only the receive leg's off-invariant refusals are errors.
    D60's "every receive refusal is off the invariant" holds only because
    the capability check runs before the reply; D60 now gives that reason.
  - **The fix is SX36.** ReplyRecv's receive-capability lookup and gate move
    after the reply step, so a bad receive capability answers the caller and
    then delivers the capability fault on the post-reply state. The receive's
    flow gate still runs before anything the receive makes observable.
  - **A flow-denied receive answers its caller first** (SX36's design,
    accepted 2026-11-27). The receive's flow gate reads the endpoint, which
    is resolved after the reply, so on a reply that answers a caller the
    gate runs on the post-reply state. This follows the owner's rulings: a
    refused receive keeps the completed reply, and a flow-denied leg counts
    as refused. The reply's own flow gate (receiver to caller) still runs
    before anything the reply makes observable, so no new flow opens. The
    order changes only where the reply answers a caller; every other case
    runs the receive alone on the state it was handed.
  - **The lock set is covered, with no second acquisition** (SX36's
    measurement). A `.replyRecv` declares a footprint only when the receive
    capability resolves on entry, in one level of the caller's root CNode,
    with the receive's kind and right. The reply writes CNodes only by its
    capability transfer, which fills empty slots and sets an untyped
    source's free index, so that resolution is the post-reply one
    (`replyRecvReplyStep_cnodeSlotsKept`). A receive capability that does not
    resolve on entry declares no footprint and keeps the coarse
    serialisation.
  - **The definition keeps the entry's order where the entry resolves the
    receive capability** (SX36's fifth session's design, accepted
    2026-11-27). `dispatchReplyRecvAfterReply` reads the receive capability
    after the reply only where the reply answers a caller and the entry
    refuses that capability; where the entry resolves it, the reply-receive
    runs as before. seL4's order is a theorem,
    `dispatchReplyRecvAfterReply_eq_sel4Order`: on a state whose object
    store holds `objects.invExt`, every answering case is the reply step,
    then the receive capability's read on the state it left. The two orders
    can differ only off `objects.invExt`, where the reply step's frame
    (`replyRecvReplyStep_cnodeSlotsKept`) is not proven. The definition
    takes this shape because the compiled route's equations are
    unconditional, and the entry-order branch keeps every in-place arm's
    equation as it is. The difference goes away when WS-CK's CK1 puts
    `objects.invExt` in the object table's type: CK1 then simplifies the
    definition to seL4's order outright, and its row says so. The answering
    counterparts of the type and right orders are
    `dispatchReplyRecvAfterReply_type_after_reply` and
    `dispatchReplyRecvAfterReply_right_after_reply` (the reply step, then
    the entry's verdict), for any capability: the frame keeps every slot's
    target, and changes an untyped capability's free index alone, while the
    type verdict reads the target, so neither carries a hypothesis on the
    kind of object the capability names.
  - **A receive refused after the reply has one outcome on both arms**
    (SX36's third session). In seL4 the reply is complete
    (`handleInvocation`) before `handleRecv` runs, and its signal path
    (`receiveIPC` finding the bound notification active) does not differ, so
    a later refusal leaves the reply's effects as they are. Both arms report
    D53's nothing-received outcome: the holder's deschedule where the pop
    handed a context back, then the recorded server's priority-inheritance
    reversion. In the composite the pop defers the deschedule, so the refusal
    reports `replyRecvNothingReceived` on the state the caller's answer left
    (`endpointReplyRecvAnsweringBodyThenR`), as a refused receive leg does.
    Where the receive completes a bound notification, the reply is the
    `.reply` arm's transition, whose pop deschedules the holder
    (`applyReplyDonationOnCore`) and whose tail reverts the recorded server's
    priority inheritance (`endpointReplyCrossCoreDispatch`). Its state is
    already that outcome, so the refusal carries it as it is
    (`replyRecvCompletesSignalArmThenR`), and a second application would
    repeat the reversion. The two arms cannot share one function, because the
    `.reply` transition applies the outcome inside its own pop and tail.
    `replyRecvNothingReceived` owns the composite's outcome and the `.reply`
    transition owns the signal arm's.
  - **The passive server's current slot.** Once the fix lands, a passive
    server whose pop hands its context back (the holder is the caller of
    ReplyRecv) and whose receive capability is then refused is a reachable
    case on invariant states. seL4's `schedContext_donate` leaves
    `ksCurThread` on the server and calls `rescheduleRequired`, and
    `handleRecv`'s fault runs on that thread. seLe4n's holder deschedule
    (`replyRecvNothingReceived`, `descheduleAtPlacement`) clears the core's
    current slot at once. SX36 keeps the server current until the scheduling
    point, as `rescheduleRequired` leaves it. No invariant requires a
    current thread to hold a context, so the interim state is on the
    invariant. SX34's measurement of that cost is the basis of SX36's
    estimate. SX36.1 and SX36.2 ship together (the coordinator's ruling of
    2026-11-27, which withdrew the earlier wrap).
  - **The drop is scoped to a context the reply step's pop returned**
    (SX36.2's eighth session, the coordinator's ruling of 2026-11-27). An
    unbound thread is fully schedulable in seLe4n: `hasSufficientBudget`'s
    `.unbound` arm is `true`, and `schedContextUnbind` re-enqueues its
    thread at the legacy priority. The owner keeps that feature, so the
    scheduling point does not drop every current thread that has no context.
    The holder-only deschedule (`descheduleKeepingCurrentOnCore`) leaves a
    holder that is current on the named core in place, and
    `descheduleAtPlacement` is unchanged. At the scheduling point,
    `dropReturnedContextCaller` takes the caller off its core without
    re-enqueueing it only when three things hold: the syscall is a
    ReplyRecv, the caller held a context on loan at entry
    (`contextReturnableAtEntry`), and the caller is still current with no
    context. Within a ReplyRecv, only the reply step's pop can unbind the
    caller, because a receive that dequeues a `Call` donates *to* it. So
    the gate selects exactly the case the owner's card ruled on. The drop
    then vacates the slot, and the existing local successor rule chooses
    another thread. On the capability-fault path the drop never fires: the
    fault blocks the server on its fault endpoint, which vacates the slot,
    and the successor rule runs as it does for any blocking leg. The drop
    fires only on a refusal after the reply that raises no fault (a
    flow-denied receive, or the receive leg's off-invariant refusals).
  - **Every path on which a caller can end a syscall without a context**
    (the sweep, by reading the writers of the binding codes,
    `scBindingScCode := 0`):
    - `schedContextUnbind` (and the `.schedContextUnbind` arm's
      `schedContextUnbindAllOnCore`): unchanged. The thread is re-enqueued
      at its legacy priority and stays schedulable.
    - The finalisation of a scheduling context
      (`finaliseSchedContextDeschedule`, then `finaliseSchedContextUnbind`):
      unchanged. A ready holder is descheduled at its placement at the step
      (seL4's `schedContext_unbindTCB`).
    - The `.reply` arm's pop (`applyReplyDonationOnCore`): unchanged. The
      holder is descheduled at the step, and no refusal follows the pop.
    - ReplyRecv's pop, then a receive that blocks: unchanged. The block
      vacates the slot.
    - ReplyRecv's pop, then a `Send` rendezvous
      (`replyRecvPostReceiveDonation`'s second arm): unchanged. The holder
      is descheduled at the step, and the transition succeeds.
    - ReplyRecv's pop, then a `Call` rendezvous: the new client's context is
      donated to the caller, so it keeps running on a context.
    - ReplyRecv's pop, then a refused receive (`replyRecvNothingReceived`):
      **changed**. The holder-only deschedule keeps the caller current, and
      a capability fault blocks it, or the scheduling point drops it.
    - A `Call`'s or a donating `Send`'s donation (`donateSchedContext`):
      unchanged. The donor blocks on the reply, which vacates the slot.
    - The bound notification's return (`maybeReturnSchedContext`, from a
      blocking `Wait` or `Recv`): unchanged. The waiter blocks, which
      vacates the slot.
  - **SX34 needed no interim form** (SX34's seventh session's finding, the
    coordinator's ruling of 2026-11-27). Until SX36, the third case of the
    report's consumers (a refused receive after a pop that returned a
    context) is reachable only off the invariant. Its holder states are not
    refuted from the run-queue and kernel-records consumers' premises, and
    they need not be: those consumers read the current thread, the endpoint
    heads and the caller's readiness only to deliver a capability fault, and
    the third case raises one only where the transition stopped in the state
    it was handed, where the consumers' first case applies
    (`ReplyRecvAnsweringEntry.capFault_none`: the reply's lookup faults only
    on a lookup's refusal, and the transition's refusals are lookups' only
    there, `replyRecvTransferOnCore_refusal_notLookup`). Every other branch
    takes the family's stage of the stopped state. No consumer restates its
    current-thread fact. SX36 still decides the current slot once a bad
    receive capability reaches the post-reply state, since that case is then
    reachable on the invariant.
  - **The lock set.** The receive capability's walk on the post-reply state
    can differ from the entry state's: the reply's capability transfer can
    install a capability in a slot that walk passes through, where the
    caller and the server share a CNode. The declared lock set must cover
    the post-reply walk. SX36 measures it, and it stops and reports if the
    entry footprint cannot cover the walk without a second lock acquisition.
  - **SX65.1's share.** SX65.1 runs ReplyRecv's receive on the state after
    its invoke phase. For a reply capability, that part is SX36's, and both
    rows say so. SX65.1 keeps the invoke phase on any other capability
    (the full `decodeInvocation` on `dest`); NBSendRecv and NBSendWait are
    SX64.1's (D74).
- **D64. SX34 wrapped at its validated point; the install checked first and
  the C bound are SX35.** *SX34's measurement, under the owner's D32 rule
  (2026-11-27).* SX34 ran about nine sessions against its 4.5–5.5, past its
  stop line, so it lands where its validation is complete: SX34.1 (the pop's
  and the post-receive donation's refusal-carrying forms), SX34.2 (the
  composite and the 12 wrappers carrying their callee's state, the refused
  receive's report, the consumers' third case, the non-interference proofs
  re-checked over it with their statements unchanged) and SX34.3's readings. Two of its bounds are not met, and both
  move to SX35.
  - **The C bound.** `RefusalCarryingReplyRecv.c` is 12,966,427 bytes
    against 12,941,835: 24,592 over, 6,989 over SX33's 12,959,438 and
    21,953 over SX29's 12,944,474. It compiles in 485 s against about 480.
    Against SX33, per function: the arm's new report function
    (`replyRecvAnsweringReport`, 5,337 bytes, its boxed form 465 and its
    match splitter 1,029) adds 6,831; a new match splitter for
    `replyRecvReplyRefused`, compiled from a proof's split, adds 2,357. The
    operand and arm reports lose their reduced-arity copies as their
    parameters grow (702 and 467 bytes net), the general arm loses one match
    splitter (1,051), and each rendezvous wrapper shrinks by 344. The general
    path's arm (943,247 bytes) and the other arms keep their size: removing
    the holds does not shrink the C.
  - **The 1 MB cell.** On the general path the own-context reply-receive
    reads 87 cells, 4,776 bytes, with no 1 MB cell (110 cells, one of them
    1 MB, at SX29). The donating Call takes read no 1 MB cell, except the
    four forms that install a capability (short and long, unlinked and
    queued caller): each reads one 1 MB cell (1,052,672 bytes, the object
    table's copy), on both lanes, on the first call and in the steady state,
    at lr `0x40311910` (virt) and `0x311c78` (rpi5). The copy is the CNode
    store under `ipcTransferSingleCap`, called from `ipcUnwrapCapsLoop`
    under `receiveTransferCaps` in the reply-receive's receive body. It
    comes from `ipcUnwrapCapsLoop`'s `.error` fallback, which returns the
    loop's entry state after a refused install and so holds that state
    across the install. That is a class (d) hold in a specification body.
    SX34 exposed it and did not add it: before SX34 the composite's own
    copy of the state came first and masked it.
  - **The IR measurement** reads 1,494 holds against 1,498. The class (b)
    holds of `endpointReplyRecvAnsweringOnCore`, `replyRecvRendezvousR`,
    `replyRecvLongRendezvousR` (one each) and `replyRecvPopDonation` (two)
    are gone. The class (b) holds left are over the signal arm's reply legs
    (WS-CK CK2) and the receive-alone arm (class (a), WS-CK).
    `donateSchedContext` reads five against four: a class (e) read of the
    state after its stores, in the specification body, which SX34 did not
    change.
  - **Every other reading met.** Every heap reading is 0 on both lanes
    (4,490 per lane, the 312 retype readings aside); `test_full.sh`,
    `test_rust.sh`, the archive build and `test_qemu.sh` in both modes pass
    at the wrapped tree.
  - **The remainder** is a new row, SX35: the install checked first, so the
    loop holds nothing across it; `RefusalCarryingReplyRecv.c` brought under
    its bound by the Operations/Invariant split; and the release with both
    readings taken again. The rows after SX34 are renumbered (SX35–SX47
    became SX36–SX48): D63's receive capability is SX36, the gate SX37, the
    lock-set ceiling SX47 and the closure SX48.
- **D65. No orphan frames: the donation push's linked-frame refusal proven
  unreachable is a new row, SX37.** *Decided by the owner (2026-11-28, "No
  orphan frames").* SX36 found that `donationPushFrame?`'s docstring cited a
  theorem, `donationPushFrame?_ok_of_linked`, that did not exist, and that its
  claim is false over the invariants stated today: `donationChainWellFormed`
  constrains only the chains reachable from a scheduling context's head, so two
  replies with callers linked to each other and headed by no context satisfy
  it together with `replyCallerLinkage`, and a donor blocked on reply whose
  reply object is the inner one is refused with `.invalidArgument`.  The owner
  chose a new invariant, every linked reply frame reachable from a scheduling
  context's head, carried over every reply and donation operation, with
  `donationPushFrame?_ok_of_linked` proven from it.  SX36 corrected the
  docstring to say the property is not yet proven and to cite SX37.  The rows
  after SX36 are renumbered (SX37–SX48 became SX38–SX49): the gate is SX38,
  the lock-set ceiling SX48 and the closure SX49.  The invariant was found
  false on reachable states and its row restated (D67).
- **D66. SX36 is wrapped at its validated point, and the allocation-free
  after-reply route is a new row, SX38.** *Decided under the owner's D32 rule
  (2026-11-28).* SX36 moved ReplyRecv's receive capability after the reply
  (SX36.1) and kept the passive server current until the scheduling point
  (SX36.2), with every existing heap reading 0 other than the retypes. Its
  QEMU scenarios for a refused receive capability after a valid reply run
  correctly on both lanes, but the route they take is the general
  (specification) path, not a composed one, and reads 80 to 82 cells:
  - **guard mismatch** (the receive operand a raw empty slot): 80 cells,
    3,152 bytes;
  - **wrong kind** (a CNode capability): 82 cells;
  - **no receive right** (a write-only mint): 82 cells;
  - **flow-denied** (an endpoint in the upper domain): 81 cells.

  The cells come from the general path's operand resolution
  (`resolveAddressBits`, `operationOperandLookup`), the checked reply leg
  (`endpointReplyOnCoreChecked`, `consumeCallerReply`, `storeObjectImpl`), the
  sender and frame decodes (`blockedSenderDecode`, `senderExtraCapAddrs`,
  `clampedFrameDecode`, each an `Array`/`List` `mapM`), the entry's refusal
  tuple (`replyRecvRefusedOnEntry?`), the routed decode
  (`replyRecvRoutedDecode`), and the receive leg's `receiverCapTarget?`,
  `popUnheldReplyHeadR` and `stageDeliveredMessage`. Making that route
  allocation-free is the in-place reply leg (SX25–SX28's composed forms) with
  the continuation-style lookups and receive endpoint, a multi-session row.
  The rows after SX37 are renumbered (SX38–SX49 became SX39–SX50): the gate is
  SX39, the lock-set ceiling SX49 and the closure SX50.
- **D67. D65's invariant is false on reachable states, so SX37 is the push's
  freshness theorem.** *Decided by the owner (2026-11-28, "Freshness
  theorem").* SX37 measured the writers of reply links and context heads
  before writing the invariant, and found three seL4-faithful writers that
  leave linked reply frames no context heads:
  - **`schedContextUnbindReply`** (seL4-MCS `schedContext_unbindReply`) clears
    only the head's upward link and the context's head.  Trace: C1, holding
    context X, Calls passive server S1, so R1 heads X; S1 Calls passive server
    S2, so R2 heads X with `R2.prev = R1` and `R1.next = .frame R2`;
    `SchedContext_Unbind` on X (a donated holder is admitted, D22) leaves
    `X.scReply = none`, `R2.next = none`, `R2.prev = some R1` and
    `R1.next = .frame R2`.  The finalisation of a context runs the same
    function before its retype.
  - **The suspend's head cut** (`cutHeadFrameKeepingContext`, seL4-MCS
    `reply_remove_tcb`) on a caller whose frame heads a stack three or more
    deep: the context's head is cleared and the frame below cut off, and that
    frame keeps its own `prev`.
  - **A reply to the top of such a stack** (`severReplyFrameBelowStores`,
    seL4's `reply_remove`, `prev->replyNext = 0`) leaves the frame below the
    top of an unheaded stack again when it has a frame under it.

  In each case every clause of `donationChainWellFormed` still holds, and seL4
  itself holds the same links.  Making "every linked frame is reachable from
  a head" true would mean departing from seL4's link data (an O(depth) unlink
  in three writers) for no behaviour: nothing ever heads an unheaded frame
  again.

  **No donation is wrongly refused.**  The frame a donation pushes is the
  donor's own reply object, and every donor reaches the push with that object
  linked to it in the same operation by `linkCallerReply` (the Call's caller,
  or the call-sender a receive takes).  `linkReply` admits only a
  `Reply.isFree` object, with no caller, no `prev` and no `next`, and an
  unheaded frame always has a caller (`Reply.wellFormed`), so no link can hand
  one to a push.  seL4's `reply_push` asserts the same freshness.

  SX37.2's statement as registered, "under the invariant with
  `replyCallerLinkage` and `donationChainWellFormed`, a donor `.blockedOnReply`
  is not refused", **is false as written**: the state every donation leaves
  has its donor blocked on reply with its frame heading the context it lent,
  and a push for that donor is refused, as it should be.  A bound donor does
  not help, since `SchedContext_Bind` admits a lender whose frame is on a live
  stack.  The owner chose the freshness theorem: SX37 is restated as
  `donationPushFrame?_ok_of_linked` over the link itself, with no new
  invariant, and D65's invariant is not pursued.

- **D68. The state-hold gate reads the code that runs, and decides each
  closure application by its argument types.** *The coordinator's rulings on
  SX39's design (2026-11-28).* SX39's first session found that D51's closure
  (the Lean-level compiled closure, 7,748 IR declarations once the `@[csimp]`
  sources are dropped) holds own-IR copies of inlined functions that no
  compiled code calls, so their closure parameters have no caller to resolve
  them by (1,295 of 1,359 applications unresolved), and that a whole-program
  closure flow does not converge on the kernel's state graph.
  - *The closure.* The gate walks the IR call graph (`fap`, `pap`) from the
    committing exports: 4,398 declarations, the code that runs. A
    `@[csimp]`-replaced specification is in it exactly where compiled code
    calls it, as SX39.1 intends. The pinned baseline is what this yields:
    4,047 holds in 1,108 (kind, caller, callee) entries (1,103 of a value
    kept live itself, 264 of a field, 2,667 of a shared alias, 13 captured). Under D51's hold alone (the state and a field kept live across
    a write) the first derivation had 419 holds in 113 entries, where D51's
    measurement over its wider set counted 1,548 (1,321 on SX38's tree); that
    difference is the copies nothing calls. The rest are the shapes below
    that D51's hold did not count.
  - *Closure applications.* Each is decided by the mono-phase types the
    compiler records for its arguments (`LCNF.getMonoDecl?`): when no argument's
    type can carry the state, it is no hold whatever the callee (225 of 243).
    Otherwise its callee is resolved by caller-side flow (16). An application
    neither decides is taken at its worst callee, which consumes every
    argument (and, where its result may be a function, may capture them), and
    is decided only when that callee could make no hold there (2: the two
    `panic` specialisations, whose arguments are the world token or a result
    dead after the call); otherwise the gate fails. A declaration with no mono body fails
    closed. None is unresolved on the tree.
  - *A captured state.* A closure can carry the state in its environment, where
    no argument type shows it, so every `pap` that captures a value at a
    destructive position of its target counts as a hold (`capture`), whatever
    the caller keeps live: the closure may be applied while shared. None is on
    the tree.
  - *The type classification.* `TCB` was taken to carry the state through three
    over-approximations, each corrected and still closed: a value argument of a
    type (`BitVec 64`'s width) was read as a type, a proof field (`Fin`'s bound)
    as a value, and a quotient (`spaceSpare`) as opaque. Only binders that take
    a type, only the fields the compiler's layout keeps as objects, and a
    quotient's carrier are read now.
  - *Sharing, sound by construction (the owner's ruling after the fourth
    review round).* Eleven findings had one cause: each was an IR shape where
    the analysis defaulted to "no sharing". The analysis therefore starts
    from the over-approximation, *may share*, and a rule may only remove a
    case it proves. A value's storage is traced to atoms: each parameter's,
    each cell the body allocates (the allocating variable's), and the global
    atom (a constant's value, and what an extern or an unseen closure
    returns). Two values may share storage when they reach atoms of one
    class; a store of one value into another joins their classes. Each IR
    construct has a transfer rule (`constructRows`: a row per `FnBody`,
    `Expr`, `Alt`, `Arg` and `Decl` constructor, borrowed parameters,
    `_boxed` wrappers and specialisations, and per removal rule), and the
    gate fails on a construct of the IR with no row and on a row whose
    witness did not run; the tag functions match every constructor by name,
    with no default, so a constructor the compiler adds breaks the build.
    The relation rules: a constructor, a reuse, a box and a closure (`pap`)
    hold their arguments; a projection is its parent's storage; a call's
    result is a fresh cell and each argument the callee's summary relates to
    its result, and the callee's own stores between its parameters join its
    caller's arguments; a constant is the global atom; an extern's result is
    what its signature allows (failing closed where it does not line up) and
    the global atom, and it may store any argument into any other; an
    application flow resolves takes its targets' rules, and any other is an
    unseen callee, which may return any argument or the global atom, store
    any into any, and write each; a join point's parameter flows from every
    jump, wherever the argument was computed; `set` joins the stored value
    and its target. Each declaration's summary, its destructive positions (a
    parameter whose class a write in the body reaches: a `reset`, a
    uniqueness test, a field write, a callee's destructive position; masked
    where its mono type cannot carry the state) and the parameter classes
    are one least fixpoint over every body. The least fixpoint of transfer
    rules that each over-approximate one step of the code over-approximates
    every run, so iterating up from "nothing related" is not a default. A
    root's, an export's and a closure target's parameters are one class with
    each other and the global atom (an outside caller may pass anything);
    another declaration's are joined exactly as its callers pass sharing
    values.
  - *What the hold counts.* At each call, every value it passes at a
    destructive position whose type may hold the state: `capture` where the
    call builds a closure over it; `state` where it is itself live after the
    call (used by the rest of the body or a join point it may jump to, or a
    borrowed parameter); otherwise `field` or `alias` where another value
    live after the call, bound before it, may share storage with it (`field`
    when both reach one atom by part-of steps alone). The stores a call
    makes relate values only after it: at a call the classes are those of
    the stores before it on its path (a join point's body takes every store
    of the declaration). *Out of scope:* sharing of storage that cannot hold
    the state, and a body's own in-place write of a value it holds (holds
    are counted at calls, as D51 defines them); the heap gate's readings on
    QEMU measure what these cost.
  - *The removal rules,* each with its argument and a witness.
    (1) *A scalar holds no storage:* a variable of a scalar IR type is an
    unboxed value with no cell to share. (2) *A literal is fresh and holds
    no state:* a number or a string literal is a new value of a type with no
    state in it. (3) *A reset token is no other value's:* a `reset` returns
    a scalar, or the cell of a value no other reference reaches, its fields
    given up, so it shares storage with nothing live. (4) *A field of a
    constructor built here is its argument* where the body names the cell
    only to read it (a projection, a `case`, a uniqueness test, a count
    change): with no other name and passed to no code, no store here or in
    a callee can change what its fields hold. A cell passed, stored, jumped
    with or returned is read through its parent's atoms, and the closure
    query takes its field to hold any closure any `set` or `reuse` in the
    code stores into that field. (5) *A
    value whose type cannot hold the state has no atoms* (the scope): storage
    inside it holds no state. A type is read from the mono parameter and
    result types, a parameterless constructor's inductive, a projection of a
    typed parent, a join parameter's arguments (its value is one of theirs),
    a box or unbox of such a value, and the arguments of an application its
    mono types decide; a type not known may hold it. A type the runtime
    builds in holds only its type arguments' values (`Array`, `ByteArray`,
    `String`, `Nat`, the fixed-width numbers), except a `Thunk` and a
    `Task`, which hold a closure at run time and so may hold anything, as
    may `NonScalar` and `PNonScalar` (what unsafe code casts any object to),
    a function, an opaque type and a type variable; and a field whose type
    is a type another field of the constructor packs may hold anything. *No rule makes a value
    built by `SystemState.mk`, a reuse or a reset, or of a state-carrying
    type, state-free* (the fourth round's second finding). (6) *Parameters
    every caller passes disjoint values are distinct:* a declaration called
    only from bodies the gate reads receives what those calls pass, so two of
    its parameters may share only where some call passes them values that
    may. (7) *A fresh cell's own atom stands in only where the variable
    reaches no other:* every value that reaches the cell does so by a flow
    from that variable, which carries all its atoms. (8) *A value is live at
    a call only if it is bound before it.* The fourth round's two findings (a
    join argument computed after the join point; a state built from fields
    that hold no state) are witnesses that fail on the earlier analysis.
  - *Effects on what a closure captured (the fifth round).* An application
    whose callee is unseen (one its types decide, or its worst callee) may
    write what the closure captured: the closure is written, and it is
    passed there at a destructive position. A flow-resolved target that
    writes a captured parameter writes the closure. An extern handed a
    value that may hold a closure (a function, a thunk, a task), borrowed
    or not, may run it, so that position is written; and an extern may keep
    what it is handed in storage outside the code, so its arguments join
    the global atom's class. The round's three findings (a constructor's
    field read as its argument after a callee stored into the cell, `Thunk`
    read as holding only its type argument, an applied closure's captures
    not written) led to an audit of every removal rule and type shortcut
    against writes through an alias or a callee, closure or opaque
    payloads, and unseen effects on captures, which found the other six
    above (a captured parameter a target writes, an extern that runs a
    closure it borrows, an extern that keeps an argument, a task, a packed
    type, `NonScalar`). Each is a witness that fails on the earlier
    analysis; the unseen callee's write of the closure accounts for every
    hold the round added.
  - *One question, one answer (the sixth round).* Whether code the gate
    does not see may call a declaration, and from which parameter on it
    supplies the arguments, is one predicate (`outsideFrom`): a root, an
    export (`main` among them) and an initializer the runtime runs, from
    the first parameter; a closure's target, whose address escapes in the
    closure, from the first parameter no `pap` captures. Flow resolution
    reads it (such a parameter, where its mono type may hold a closure, is
    resolved by no known caller) and so do the parameter classes (all
    pairs and the global atom), and through them the destructive
    positions: a write through a parameter writes every parameter its
    callers, seen or not, may pass sharing it. Whether an application
    builds or keeps a closure is one function (`buildsClosure`), asked
    before the application's callee is decided: by its targets' arity
    where flow resolved it, and, its target unknown (decided by its types
    or taken at its worst callee), by its declaration's mono closure
    results being functions; the capture rule then runs on every path,
    over the applied closure as well as its arguments. The round's two
    findings were each one question with two answers (an export's closure
    parameter resolved from its known callers while the sharing analysis
    counted the export as called from outside; an application its types
    decide building a closure over a handed one, with no capture rule).
    The audit that followed found four more asked twice, each now
    answered once: a declaration's arity (`Sig.arity`), its applications'
    classification (computed once and read by the state-free rule), its
    parameters' mono types, and whether a parameter may hold the state at
    a destructive position (`stateFree`, where a second mono-type mask had
    stood); a constant's initializer is one function read by the boundary
    values and the outside entries. Each finding, and the destructive
    positions read through the parameter classes, is a witness that fails
    on the earlier analysis; the destructive positions account for 65 of
    the round's holds, and two `Array.ofFn` holds became captures.
  - *A failed derivation is not an empty one (the seventh round).* Every
    place the analysis can fail to derive something, or derive it only in
    part, takes the worst case (every position written, every value
    sharing, every closure capturing) or fails the gate; none is a
    default. An extern's signature is read through its action's head
    (`ST`, `BaseIO`, `EIO` and `EStateM` unfold to a function of the world
    or state its IR takes as a last parameter), so every extern the kernel
    calls lines up (122, none failing closed); one that does not writes
    every object it is handed, borrowed included, and its result may share
    each. A callee with no destructive positions, or an argument past them,
    is destructive; a call whose arguments do not line up with its callee
    is an unseen callee; a mono callee of unknown arity counts each
    argument as a closure application's. Each site the kernel's run can
    take records a tag, and the gate fails on a tag with no row and
    planted witness (`partialRows`) and on a row whose witness did not
    run. The round's finding (a world-taking extern's borrowed closure
    taken as never run) is a witness that fails on the earlier analysis;
    the typed `ST.Prim.Ref` operations replace eleven alias entries with
    22 state entries (on `get`, `set` and `take`), and the pin is 4,047 in
    1,108.
  - *Kept from the earlier design.* The roots, the IR call graph, the pin
    both ways, the closure flow with the worst-callee decision, and the
    `BaseIO` fix: the kernel's two `BaseIO` panics take a direct
    `Inhabited` instance (`Concurrency.instInhabitedBaseIO`, core's `ST`
    default), so core's `instMonadST` record, whose map and seq closures
    nothing applies, is no longer compiled into the kernel.
  - *The routed arms' holds belong to WS-CK.* `replyRecvRoutedArm` (69
    holds of the state at the first derivation, 99 with sharing
    over-approximated) and `replyRecvLongRoutedArm` (108, now 182)
    still hold the state on the refusal-carrying arms they call
    (`endpointReplyCheckedArmRegsKeepingR`,
    `endpointReceiveWithCapsOnCoreChecked`,
    `endpointReplyLongGeneralKeepingR`, a `perform*` answer each). These 177
    state holds are D51's class (b) and go to WS-CK with the other
    defensive-exit and wrapper holds (design rulings during the row); they
    stay pinned.

- **D69. Specifications never compile.** *Decided by the owner (2026-11-28,
  "Sweep and gate").* SX39's closure showed compiled IR declarations no kernel
  root reaches (the specifications the compiler replaces keep their own code,
  and definitions nothing names). A new row, SX40, follows SX39, and SX40–SX50
  became SX41–SX51 (the lock-set ceiling SX50, the closure SX51). SX40 sweeps
  every specification no compiled root reaches to `noncomputable`, deletes the
  definitions nothing names, and adds a Tier 2 gate on SX39's IR call graph
  with two root classes: the kernel image's exports, derived from their
  attributes, decide liveness; `Main`, the test executables and the probe
  libraries are roots too, but kernel code reached only from them is pinned,
  each entry citing why it is kept. The harness and the suites may call a
  specification directly, and the sweep points them at the fast form where
  they do. *Added by the owner (2026-11-28):* SX40's gate also checks the
  linked kernel image (the `--gc-sections` link of the RPi5 and QEMU images)
  and fails if any IR declaration outside the kernel-image roots' call graph,
  the standalone copies of `@[inline]` and `@[macro_inline]` definitions
  included, survives as a symbol in it.
- **D70. SX40 wraps at its gate; the image's other code is WS-KI.** *The
  owner's ruling (2026-11-29, "wrap SX40, new workstream"), under D32.*
  SX40's first measurement read the whole kernel image, not D51's closure:
  `libsele4n.a` compiles 517 modules, 43,107 IR declarations with bodies, and
  its 16 roots (the `@[export]` and `[init]` declarations of the image's
  modules) reach 4,203 of them. Outside that call graph lie 14,130
  standalone copies of `@[inline]` definitions, 5,621 copies the compiler
  derived from constants reached code names, 4,318 declarations reached only
  from `Main`, the suites or the probes, and 14,835 reached by nothing (the
  autoParam `_auto` constants, tactic and macro syntax, `Repr`/`ToString`
  instances, derived instances, proofs' and invariants' helpers): twenty
  times SX39's estimate, which read D51's closure only. And the image check
  as D69 words it cannot pass while each module's initializer initialises
  every constant of its module, so every compiled constant survives the
  `--gc-sections` link (15,283 such declarations), a derived or inline copy
  among them, which no `noncomputable` can remove because compiled code
  names it. So SX40 lands at a validated point: the compiled-reach gate in
  Tier 2 with today's unreached and class-(2)-only sets pinned shrink-only
  (keyed by the Lean constant each declaration was compiled from, each
  class-(2) entry with its reason, the frozen stack citing
  `FROZEN_EXECUTE_PHASE_PLAN.md`), and the linked images' survivors pinned
  shrink-only from `llvm-nm` on both ELFs. The rest becomes a new
  workstream, **WS-KI, "the kernel image holds only kernel code"**
  ([`KERNEL_IMAGE_PLAN.md`](../dev_history/planning/KERNEL_IMAGE_PLAN.md)), scheduled right after WS-SX
  (the queue: WS-SX, WS-KI, WS-PK, WS-CK, WS-CB, WS-FZ, the owner's placement of 2026-11-29). Its rows: the
  archive compiles only modules the image's roots reach; no `deriving
  Repr`/`ToString` on kernel types; tactic syntax and `_auto` constants out
  of the image's imports; initializer work only for reached constants. Each
  row shrinks SX40's pins. Before wrapping, SX40 sweeps what its gate can
  already prove: the 184 definitions an `@[csimp]` theorem replaces in
  compiled code and that nothing compiled reaches are `noncomputable`, so
  the image compiles 42,633 IR declarations (474 fewer) and the unreached
  pin holds 2,544 constants (184 fewer). *SX40.2 comes back into SX40* (the
  owner's ruling, 2026-11-29): the dead-definition scan over the merged tree
  finds 95 definitions no constant names; checked against every view
  (compiled callers, proofs, specifications, Tier 1 censuses and by-name
  consumers, Tier 3 anchors, plan and debt rows), 47 are syntax declarations
  (exempt), 42 are Testing census helpers run at elaboration or witnesses
  the gate reads by name, two are the frozen stack's (kept by its debt row)
  and one is named by proofs; three are dead in every view and deleted, with
  the anchor and pins that held them (`RunQueue.ofList`,
  `cancellationVictimBindingObserver`, `isApprovedBootApplication`): the
  unreached pin holds 2,542 constants and each image's survivor pin 2,126.
  *The Rust side is never excluded, by derivation* (the owner's ruling,
  2026-11-29): the class-(1) roots are the image's `@[export]` and `[init]`
  declarations read from their attributes; every `extern "C"` the HAL
  declares that its assembly does not define (derived from the Rust and
  assembly sources, as the kernel-entry reconciliation derives it) must be
  a symbol of a declaration those roots reach, a kernel-image module's
  initializer, or a class-(2) library's own root, or the gate fails; an
  `@[extern]` declaration the HAL implements is reached where a reached body
  calls it; the module initializers are the boot path's (they initialise
  every constant of their module, WS-KI's KI4) and are out of the reach
  gate's roots for that reason, held instead by the survivor pin; the Lean
  runtime's own C entry points are no Lean declaration (the kernel's boot
  calls none of upstream's initialisation, `lean_entry.rs` says why) and
  are held by the link; and the linked-image check refuses an image that
  leaves any reference undefined, weak ones included. Today the HAL
  declares 16 such symbols: 12 are symbols of reached declarations, one is
  the library initializer and three are the exerciser images' entries
  (class-(2) roots). Deleting the `@[export]` of `lean_kernel_main_qemu_virt`
  fails the gate by name. No sweep or deletion touches any of these.

- **D71. The frame records an unmap leaves are proven dead, not cleared.**
  *The owner's ruling (2026-11-30, option (a)), under D32.* SX42.1 as first
  written cleared every frame capability's mapping record whose mapping
  passed through the unmapped table. Measured before writing: the records sit
  on capabilities in any CNode, with no index from a mapping to the slot that
  records it, and a table covers up to 512, 262,144 or 134,217,728 pages at
  levels 3, 2 and 1, so the clear would scan every CNode and name one write
  lock per recording CNode, a footprint with no static bound, past
  `maxLockSetSize` at 29 CNodes. seL4 clears nothing: it leaves
  `capFMappedASID` stale. So does SX42.1, and the stale record is proven
  dead (`pageTableUnmap_ok_recordsDead`). The argument rests on epoch
  uniqueness: a record names the frame's mapping epoch (`FrameMapping.epoch`),
  every reader asks the root's epoch at the address to equal it
  (`mappedPageLive`), the unmap erases every epoch beneath the table, and a
  frame advances its epoch at every map (`FrameObject.mapEpoch`), so no later
  mapping of the frame carries the record's epoch again. The footprint stays
  four. Per-frame W^X moves to a new SX43, and SX43–SX51 became SX44–SX52
  (the lock-set ceiling SX51, the closure SX52).
- **D72. Per-frame W^X is sticky.** *The owner's choice (2026-11-30, "sticky
  mode"), of the three designs SX42 measured.* A frame takes write or
  execute at its first mapping, and only a retype or a reset clears it;
  Page_Map refuses the other permission and adds the frame's lock; no
  teardown writes a frame. Map writable, unmap, map executable on one frame
  is refused until the retype: seLe4n hardening beyond seL4's ABI, kept under
  the owner's standing rule. The exact per-frame count and the scan of every
  root were set aside: both need a footprint with no static bound. SX43
  implements it. **Withdrawn at `v0.38.35`**, as seL4 has no such mode: the mode read one frame's
  history across labels, so a read-only holder's executable map decided a
  writer's refusal. The mode, Page_Map's writable-and-executable refusal and
  `wxExclusiveInvariant` are gone; user space keeps its pages W^X.
- **D73. SX45 split; a self-suspend resumes past its `SVC`.** *The owner's
  rulings (2026-11-30) on SX45's measurement, under D32.* SX45 as first
  written held four pieces, measured before writing at about 9–16 sessions
  against its 1–2:

  | Piece | Measured scope | Sessions |
  |---|---|---|
  | A call answered by nothing resumes at its `SVC` | every writer of the no-reply caller (spec, per-core, in-place, frozen), the restart PC kept consistent with `contextMatchesCurrent` | about 1 |
  | Running written per core | the table A row's remaining writers (wake, idle-enqueue, suspend and resume, IPC block, wake, cancel, fault suspend); 51 kernel files place threads | 2–4 |
  | The boot's bound contexts | the initial and idle threads' contexts at equal labels (D37), the Rust boot reservation, the base case restated | 1.5–3 |
  | An unbound thread unschedulable | selection and placement named in 197 files and 261 theorems; 39 of 58 scheduler-running suites and harnesses use only unbound threads; three fixtures; QEMU partners (233 `TCB_Resume` sites, 95 binds) and the idle threads need contexts | 4–8 |

  The row also said a thread that suspends itself resumes at its `SVC`.
  seL4 does not: `suspend` (`src/kernel/thread.c`) calls `updateRestartPC` on a
  `Running` target, which sets `FaultIP` to `NextIP`, the instruction after
  the `SVC` (`lel_syscall`, `src/arch/arm/64/traps.S`), so `restart` and
  `activateThread`'s `Restart` arm resume it past the `SVC` with its request
  registers, as the model already does. The owner kept seL4's behaviour (no
  divergence) and the row text is corrected. A Call that links no reply is
  the case that resumes at its `SVC`: `sendIPC` and `receiveIPC` set the
  caller `Inactive` without `updateRestartPC`. SX45 keeps that piece; the
  Running state became a new SX46, the boot's bound contexts a new SX47 and
  the unschedulable unbound thread a new SX48, in that order (SX48 needs
  SX47's bound boot), and SX46–SX52 became SX49–SX55 (the lock-set ceiling
  SX54, the closure SX55).

- **D74. Two proof-hygiene rows; SX46–SX58 measured, split and corrected against seL4.** *The
  coordinator's ruling (2026-11-30), with SX45 validated.* SX46–SX58 were
  measured against `v0.37.74` at the rates in §5, fitted to SX41–SX44's own
  commits, at about 55–69 sessions against their 21.5–32 (the split rows'
  own figures in §5 sum to 55–62). Every row over three sessions is split,
  each part a row; proofs stay with or before the transitions they cover:

  | Was | Now | Measured |
  |---|---|---|
  | SX46, Running per core | SX48 (the scheduler's paths), SX49 (the IPC paths) | 5–6 |
  | SX47, the boot's bound contexts | SX50 | 2.5–3.5 |
  | SX48, an unbound thread unschedulable | SX55 (every running thread bound), SX56 (placement), SX57 (selection) | 8.5–10 |
  | SX49, the compound invoke phase | SX58 (NBSendRecv, NBSendWait), SX59 (ReplyRecv) | 5–6 |
  | SX50, timeout faults and the MCS TCB calls | SX60 (the TCB calls), SX61 (timeout faults) | 5–6 |
  | SX52, the CNode set | SX62 (Delete, Revoke, Mutate), SX63 (Rotate), SX64 (CancelBadgedSends) | 6.5–7.5 |
  | SX55, error codes | SX65 | 1.5–2.5 |
  | SX56, the remaining invocations | SX66–SX72, one group each | 18–22 |
  | SX57, the lock-set ceiling | SX73 | 1–1.5 |
  | SX58, closure | SX74 | 2–2.5 |

  Two rows are inserted after SX45, measured from the theorem reference
  graph at `v0.37.75` (the frozen stack excluded): SX46 deletes the 3,690
  theorems nothing uses, the 439 only a self-pinning anchor names and the 265
  duplicate copies, behind a Tier 2 liveness gate that reads code only; SX47
  replaces the five largest per-invariant transport families (125 members,
  434 referrers) with generic lemmas, ahead of the rows whose fan-out they
  set. SX46 measures 3–4: its gate and its deletions each compile alone, so
  D32 wraps it at SX46.1 if it runs past three. Every later row moved down
  two, once, with the splits.

  Checked against seL4 17.0.0 and the tree before writing:
  - seL4's dispatch (`schedule`, `switchToThread`) writes no thread state, and
    seL4 has neither `Ready` nor `BlockedCall`: `ThreadState_Running` is
    written at the wake sites and by `activateThread`'s `Restart` arm
    (`src/kernel/thread.c`), and a Call's caller is `BlockedOnSend` (SX48,
    SX49).
  - `endTimeslice` raises the timeout fault only when the context is not
    round-robin and the handler is valid; otherwise it appends or postpones
    (SX61).
  - `removeAndRestartBadgedThread` restarts a matching sender only through
    `restart_thread_if_no_fault`, which leaves a faulted one `Inactive`
    (`src/object/endpoint.c`; SX64).
  - The fan-out is checked against the configured limit `retypeFanOutLimit`
    (26, from the ceiling), and the ceiling may not drop: `.replyRecv` already
    requests 32 (SX73).
  - The closure's `RegisterFile` lemmas have 45 citing sites in 12 files, and
    `RegisterFile`'s `BEq` is already lawful (SX74).
  - `compoundSendPhase`, which `Architecture/SyscallSelect.lean`'s docstring
    names, does not exist yet; SX58 builds it.

  Every live citation of a renumbered row moved with it, in this plan, the
  conformance table's strings, `docs/REGISTERED_DEBT.md`,
  `docs/agent_guide/WORKSTREAM_CONTEXT.md` and `CONTEXT_BY_VALUE_PLAN.md`;
  narratives of earlier renumberings keep the numbers they recorded.

- **D75. SX46 wrapped; its remainder four rows; anchor-only theorems deleted.** *The
  coordinator's ruling (2026-11-30), relaying the owner, at SX46's wrap under
  D32.* SX46 lands its gate (SX46.1), its first deletion wave, every unused
  `simp` argument and every Lean warning, with `warningAsError` set for every
  target (SX46.2, the warnings the owner's request: "It appears there are
  several warnings that should also be fixed"). The rest becomes four rows
  after SX46, each measured at `v0.37.78` from the gate's own sets: the Tier 3
  Lean snippets read by the gate (SX47), the unreferenced theorems (SX48), the
  theorems only an anchor keeps (SX49) and the duplicate copies (SX50). The
  rows after SX46 are renumbered (SX47–SX70 became SX51–SX74): the transport
  families are SX51, the lock-set ceiling SX75 and the closure SX76.

  The anchor-only question, decided under the dead-code rule: an anchor that
  pins a theorem nothing else uses is circular, keeping the theorem alive and
  nothing more, so the theorem is deleted with its anchors (SX49). Three
  classes keep the anchor as their root: a claim-index or spec claim, a closed
  `decide` check, and a security-relevant theorem (information flow,
  capability authority, isolation, W^X), since the
  gate reads no documentation and those are the theorems a reader or an
  auditor names. A Tier 3 Lean snippet's `#check` is an anchor under the same
  rule (SX47).

  Every live citation of a renumbered row moved with it, in this plan, the
  conformance table's strings, `docs/REGISTERED_DEBT.md`,
  `docs/agent_guide/WORKSTREAM_CONTEXT.md` and `CONTEXT_BY_VALUE_PLAN.md`;
  narratives of earlier renumberings keep the numbers they recorded.

- **D76. The deleted claims restored; a guarantee is rooted by a census.** *The
  owner's decision (2026-12-01, "Restore claims": "A new worker restores each
  deleted property theorem that no kept theorem implies, roots it in a claims
  census, and keeps deleting only helper lemmas"; then "Be more thorough
  checking what needs to be deleted" and "Double check the past deletion work
  as well").* SX46, SX48 and SX49 treated "nothing names it but an anchor, or
  nothing at all" as dead, and so deleted theorems that state what a kernel
  operation guarantees: `syscallEntryChecked_preserves_proofLayerInvariantBundle`,
  the checked syscall entry's invariant preservation, which the GitBook
  architecture chapter cites and nothing else proves, is one. That nothing
  names a theorem says it has no root, not that it states nothing.

  Every theorem SX46–SX49 deleted and did not re-add is audited again (SX49.3),
  with KEEP as the default. A deleted theorem stays deleted only if it is a
  helper lemma (a frame, step, rewrite, equality or local fact that exists only
  to prove something else and states no guarantee of its own), or a property a
  kept theorem implies, the implication machine-checked by elaborating
  `example : <the deleted statement> := <one-line proof from the kept theorem>`
  against the tree. Every other one is a claim and is restored: any statement
  of what an operation, entry, dispatch, handler, scheduler or IPC step, VSpace
  or capability operation guarantees (preservation, refusal and error
  behaviour, outcomes, flow, isolation, authority, liveness, bounds), and every
  theorem the documents cite as evidence. A restored claim is rooted in code by
  a census: `SeLe4n.Testing.SecurityTheoremCensus` for the security results,
  `SeLe4n.Testing.KernelGuaranteeCensus` for the other guarantees, grouped by
  subsystem, each checked to be a theorem, listed once, on Lean's three axioms.
  A claim the pin file kept with a documentation or anchor reason moves to a
  census too; the pin keeps the closed statements, the kernel-image survivors
  and what a kept theorem names.

  The liveness gate cannot tell a guarantee from a helper from a name, and no
  name heuristic is added to it: it reports an unrooted or anchor-only theorem
  as needing a census entry or a deletion with its reason, never as dead, and
  the census is the decision record that review keeps honest. SX49.2's prose
  rewrite becomes its own row after SX50 (SX51), and SX51–SX74 became
  SX52–SX75; live citations moved with them as under D75.

- **D77. Helper or guarantee is read off the statement; the code map's
  resolution gets a row.** *The coordinator's rulings during SX49 (2026-12-01:
  "Re-classify all 2,009 with a mechanical rule taken from the statement
  itself, not its name or shape"; then "codebase_map's `called` resolution
  matches Lean's").* SX49.3's first pass called a theorem a helper mostly
  because its conclusion was an equation or an equivalence, which is a shape,
  not a judgement: `handleTimerInterrupt_incrementsTickCount`,
  `decodeSyscallArgsFromState_reads_only_caller` and `hwLookupPage_refines`
  were among the 2,009 it left deleted. The second pass elaborates each
  statement and collects the constants of its type. A theorem whose type
  names a SeLe4n definition that is not Prop-valued (a kernel operation, a
  model function, a data accessor such as a state field, a constructor or an
  instance; a type former is not a definition in this sense) is a guarantee:
  it is restored and rooted in a census, unless a kept theorem states it
  verbatim (the one-line check elaborated) or its conclusion is one of its own
  hypotheses. A theorem whose SeLe4n constants are all Prop-valued relations
  or predicates (frame and stage relations, `*Kept`, `*Agree`, `*Step`,
  `*Frame` and their kin) is a helper and stays deleted unless a restored
  theorem uses it. A private guarantee is made public so a census can name
  it.

  The D76 cross-check against the code map found four left-deleted theorems
  the map said were called and Lean did not use: two through a dot shorthand
  (`.of_eq`) the map resolved by the names in the caller rather than by the
  expected type, one through a private name two modules share. A row after
  SX50 (SX51) makes the map's `called` resolution match Lean's, and SX51–SX75
  became SX52–SX76; live citations moved with them as under D75.

- **D78. The catch-all non-interference theorems are stated over their
  operation.** *The owner's decision during SX50 (2026-12-02).* SX50 found
  `nonInterference_perCore_syscallDispatch`, `_endpointCallWithDonation` and
  `_endpointReplyWithReversion` to be one statement: each takes the
  observer's projection equality for an arbitrary post-state, so none names
  its operation, and `handleInterrupt`'s catch-all has the same shape, as has
  the `*_preserves_lowEquivalent` family. SX50 keeps the copies, since
  `niStepCoverage_perCore_injective` proves the per-operation names distinct,
  and exempts them with this reason in the gate's duplicate-exemption file,
  and a new row after it (SX51) restates each one with the post-state the
  operation's result, the projection equality and the per-core confinement
  proved from the operation's semantics (the cross-core wake's remote write
  included), and retires the constructors' whole-state projection hypothesis
  and the confinement premise once derived. SX51–SX76 became SX52–SX77; live
  citations moved with them as under D75.

- **D79. Each lock's waiter has an admission bound.** *The coordinator's
  ruling during SX50 (2026-12-02), on the owner's question whether the lock
  inventory had other copies.* `lockPrimitives` called
  `ticketLock_bounded_wait` and `rwLock_bounded_wait_read` wait-time bounds,
  but they bound queue occupancy. A new row after SX51 (SX52) proves the
  ticket lock's admission bound under a fairness assumption in steps and in
  cycles, as the writer's is, inventories it with the RwLock reader's, and
  describes the occupancy entries as what they state. The ruling said no
  theorem bounded the reader side's admission; the row's measurement found
  `rwLock_reader_liveness` and the mode-generic cycle bound already proved,
  so the reader half is an instance and the inventory entries (the row is
  SX53 since D80). SX52–SX77 became SX53–SX78; live citations moved with
  them as under D75. The same question trimmed the inventory in SX50: the
  three happens-before components are one entry, the partial order that
  states them together.

- **D80. Each lock's ordering is a theorem over its operations.** *The owner's
  ruling during SX51 (2026-12-02): "Yes implement the fix, but this seems to be
  a recurring class of issues."* `ticketLock_release_acquire_pairing` and
  `rwLock_release_acquire_pairing_read` are the definition of
  `synchronizesWith` at a lock location: neither mentions a lock operation, so
  neither says that a lock orders its critical sections. SX53 proves, per
  lock, that the release's event is a release store to the lock's location and
  the next holder's admitting load reads it, proves distinct lock instances'
  locations disjoint, and keeps the generic pairing lemma once in
  `MemoryModel`, retiring the two lock-named copies once the ordering lands.
  The class is gated (SX51): every listed claim must mention its subject in its
  type, or sit in the claim-subject ledger with its class and its row. SX51
  wrapped after the gate (D32): its non-interference restatement became a new
  row, and the ledger's remainder outside the lock modules a new SX54;
  SX53–SX78 became SX55–SX80. The owner thread's ordering (2026-12-02):
  number is order, so the non-interference row runs before the lock rows and
  is SX52, and the lock admission bounds became SX53. The non-interference
  row is widened to the real gap: `dispatchSyscallChecked_preserves_projection`
  takes every arm's projection as a hypothesis and the checked entry takes the
  dispatch's, and nothing discharges them, so SX52 discharges them for every
  arm (the cross-core arms through the set-of-cores statement), states the
  entry's theorem without the hypothesis, and only then restates the
  catch-alls over it. Every security theorem whose projection-equality
  hypothesis stands in for a named operation's step is in the security
  census, and each that does not state its subject is class (a) in the
  claim-subject ledger, owned by SX52. Live citations moved with them as
  under D75.

- **D81. The capability-only arms' targets come from a capability-authority invariant.** *Recorded 2026-12-02 at SX52 part 3; the owner ruled the same day (below).* The session lead's ruling: the dispatch and entry theorem (SX52.2) takes no per-syscall hiddenness premise from its caller. As in seL4's information-flow proof, whose `pas_refined` says the authority capabilities confer agrees with the label policy, a state invariant says every capability names only objects its holder's label may reach under the configured policy, preserved by every kernel operation and checked on the boot state, and each capability-only arm's target hiddenness is derived from it and a hidden caller. Measured at SX52 part 3: no such invariant exists; the CNode copy, mint and move gates compare the two CNodes' labels and never the label of the object the capability names, IPC transfer reads no label, and 26 of the 30 capability-only arms run no flow gate, so a high thread given a capability to a low object can write low-visible state. The finding was reported as a possible vulnerability. The session lead's recommendation to the owner is seL4's authority policy with `pas_refined`, checked on the boot state, with no runtime ABI change. Until the owner rules, SX52's capability-only arm theorems take their targets hidden; the invariant's size will decide whether it is a sub-task of SX52 or its own row. **The owner's ruling (2026-12-02): seL4's authority policy.** seL4's authority graph; `policyWellformed` (closure under Grant, Control implying the same label, Call/Reply symmetry); the `pasRefined` invariant, proven preserved by every transition that creates or moves a capability; a check of the booted state at `bootFromPlatformCheckedStartedFor`; and a lemma linking the policy to the flow relation. No new runtime refusal path and no ABI change. It builds on the N-domain configurable flow policy and does not replace it: the authority policy is stated over the existing labels (`securityFlowsTo`, the three label maps, the declassification and flow gates), the link lemma derives its well-formedness from the N-domain policy, and the flow gates, declassification, the audit ledger and the service registry stay; a conflict between seL4's `pas_refined` shape and one of these is brought to the owner. The plan is restructured so nothing depends backwards: SX52 keeps the arm lifts and is done when every arm has a step-stated theorem, hidden-target premises allowed; the authority policy and `pas_refined` are a new SX53; the dispatch and entry theorems with no projection hypothesis and the catch-alls (formerly SX52.2 and SX52.3) are a new SX54; and SX53–SX80 became SX55–SX82 (the lock-set ceiling SX81, the closure SX82). Live citations moved with them as under D75.
- **D82. A retype's object ids come from the untyped's memory, not from the caller.** *Recorded 2026-12-02 at SX53's measurement; a session-lead ruling the owner may overrule (his decision card is open). Its address derivation is revised by D87; the removal of the child-id argument stands.* Measured: `.untypedRetype` took the new object's id from a caller-supplied argument word (word 6, after seL4's six), any free id in the address space, unrelated to the untyped, and the arm runs no flow gate. A high thread holding only high capabilities could create an object at an id the labelling marks low, so the low observer's projection changed; and a low thread retyping at an id holding a high object was refused with `.childIdCollision`, which read high state. Reported as a possible vulnerability. Neither `pasRefined` (a retype puts a Control capability to the child into the caller's CNode) nor the retype's projection theorem (it took every child id hidden) can be had while the caller picks the id. Ruling, option (b): the child-id argument is removed, as seL4's `seL4_Untyped_Retype` has none, and the kernel derives each id from the carve's physical address (seL4's `retypeRegion`): a typed object's id is its address over 16 (the smallest object), and a child untyped's adds its nesting depth times `2^48` (above every address of the 52-bit physical space, `config.physicalAddressWidth ≤ 52`), the depth one more than its parent's, so untypeds nested at one address, equal sizes included, keep distinct ids. The ids are internal to the kernel and invisible to the ABI; no refusal is added, and nested untypeds of equal size stay allowed. Labels come from the address, as l4v's `pasObjectAbs` labels addresses: the labelling context's well-formedness gains the condition that every id derived inside an untyped's region carries that untyped's label, checked at boot over the boot untypeds; and an id-ownership invariant (no object at an id derived from an unallocated part of a region; boot ids outside every derived id), preserved by every writer of the object table, replaces the collision refusal as the freshness argument. Rejected, option (c), seL4's shape in which an untyped is a capability and not an object: measured, the untyped constructor has 434 match arms in 82 files and 324 case patterns, 107 Lean files name the untyped kind or its operations (`UntypedObject` 331 references, the children list 162, the ancestor-disjointness family 139, `retypeFromUntyped` 396, `getUntyped?` 468), and it needs a new `untyped_inc`-style invariant over untyped capabilities in the derivation tree; estimated 8–12 parts against (b)'s 3–5, for no difference a program can see.
- **D83. The object store's capacity is split by label.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule. Folded into D87: a label's id range is its quota.* Measured: the retype's `objectStoreCapacityExceeded` refusal reads the global object count (`maxObjects` = 2^16), so a high thread filling the store is seen by a low thread's refused retype. The table cannot hold every id derivable from memory at the smallest object (2^26 on QEMU's 1 GiB, 2^28 on a 4 GiB RPi5, 2^30 at 16 GiB, against a boot capacity of 2^17) without growing, which allocates. Ruling: a fixed per-label quota, the retype checking the count of the untyped holder's label in place of the global count, so no refusal path is added and no allocation either; boot checks that the quotas sum to at most `maxObjects`; and an invariant says the per-label counts agree with the table. It is SX53.1's second part, after the id change.
- **D84. ASIDs come from seL4's ASID pool capabilities.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule.* Measured: a VSpace root's retype takes the first free ASID of a global scan (`freshAsid?`, up to `maxASID`) and is refused with `.resourceExhausted` when none is free, the same channel as D83's. seL4 hands ASIDs out through ASIDControl and ASIDPool capabilities, and l4v labels them (`pasASIDAbs`). Ruling: seL4's ASID pool capabilities, a move of the ABI toward seL4; a sub-task of SX53 of its own, measured before it is placed in the order.
- **D85. Scheduling admission is confined by the policy.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule.* Measured: seLe4n's admission test (`checkAdmission`) sums the utilisation of every scheduling context, a seLe4n-only hardening seL4-MCS does not have, and is reached only through a scheduling-control capability. Ruling: `policyWellformed` requires every scheduling-control capability to be held by a single label, so the shared sum is seen by one label only. No runtime change. Measured as not channels: the per-core TLB shootdown queue (the initiator is serialised), the derivation tree (no capacity check), the service registry (per endpoint) and IRQ lines (issued through IRQControl, as in seL4).
- **D86. `pasRefined` is established by the initialiser, as in l4v.** *Recorded 2026-12-02; a session-lead ruling the owner may overrule.* Measured: the kernel model has no state after a system initialiser hands capabilities out; boot ends at `bootFromPlatformCheckedStartedFor`, and the root task, which holds every untyped and IRQControl, distributes capabilities at user level. At the booted state the root server's Control capabilities to objects of every label violate "Control implies the same label" under any labelling with two labels. Ruling: `pasRefined` is an invariant preserved from any state satisfying it; establishing it is the initialiser's obligation, an explicit premise, as l4v treats system initialisation as user-level. The boot keeps only the policy's well-formedness check and the labelling condition of D82. This replaces SX53's "the booted state is refined".
- **D87. D82 revised: a retype's object id is drawn from the id range of the untyped's label.** *Recorded 2026-12-02; a session-lead revision of D82 the owner may overrule.* Measured at SX53.1's start: D82's address-and-depth id is unbounded, because equal-size nested untypeds grow the depth without limit (retype a child at full size, delete its parent, repeat), so ids would pass `2^63` and the arbitrary-precision numbers would allocate on every syscall; a depth bound would add a refusal seL4 does not have. Ruling: each label owns a fixed, contiguous range of object ids, configured at boot and checked there to be disjoint, inside the object table's capacity, and clear of the reserved ids (the sentinel, the idle threads, the interrupt nodes); a retype takes the next free id of the range its untyped lies in from that range's free list, a stack in an array of fixed size (O(1), no allocation), and a delete returns the id to its range. The label of an id is the label of its range, so the labelling condition holds by construction; the collision and interrupt-node refusals become unreachable for kernel-chosen ids, proved so and then removed. The range's size is the label's quota, which folds D83 in: exhaustion is per label, so a high thread cannot exhaust low's ids, and exhausting one's own range is the object-table refusal that exists today, scoped to the label. Boot objects take ids in their label's range: measured, the deployments already place them so (the boot domain's objects from id `2`, the untrusted domain's from `0x10_0000`, `confinedDeploymentLabeling`'s boundary), and the idle threads (`0x1_0000`) and interrupt nodes (`0x2_0000`) lie outside both. The ABI result is D82's: no child-id argument, seL4's six words. Measured cost against D82's three parts: the same operation, decode and ABI part, plus a state field for the ranges and their boot initialisation; the free list's distinctness is carried in its type, and its freshness (no object at a free id) is one more conjunct of the object table's bookkeeping agreement, which every step that adds no object already keeps; the projection gains each observable label's free list. Against that, D82's address arithmetic, its labelling condition over regions and D83's separate per-label count invariant are gone: no extra part.
- **D88. Superseded (2026-12-05) by seL4's ASID-control confinement.** *Recorded 2026-12-03 as a session-lead ruling that split the table's high slots by label at boot and drew a MakePool's slot from its untyped's label's slots; the owner chose seL4's form instead (Adam, 2026-12-05).* The ASID-control capability authorises every ASID, so under `pasRefined` its holder's label owns every pool slot (`asidControlConfined`), MakePool takes the table's first free slot as seL4's does, and the per-label slot ranges are retired (SX53.2 part 6). The pools keep their per-slot labels (l4v's `pasASIDAbs`).
- **D89. `ARM_ASIDPool_Assign` refuses across labels.** *Recorded 2026-12-03 at SX53.2's measurement; a session-lead ruling the owner may overrule.* The assign refuses with `.flowDenied` unless the VSpace root's label equals the pool's label (D88), checked after seL4's own checks. The owner's standing rule keeps seLe4n's flow gates while matching seL4's ABI; this is the same kind of gate as the CNode copy's label gates, and `.flowDenied` is an existing error word, so no new word is added. `pasRefined` (SX53.7) is expected to prove the gate never fires in a well-formed deployment, since a policy-refined subject holds a pool capability only of its own label; the gate is defence in depth, and the refinement theorem is what says so.
- **D90. Deletes are bounded as seL4 bounds them, ahead of the pool delete.** *Recorded 2026-12-06 at the review of the pool delete; a session-lead ruling the owner may overrule.* Measured: the per-syscall physical-write ledger reserves 128 entries and grows past them inside the entry (`roomFor`, `growZeros`), so any delete recording more than 128 writes allocates on a kernel entry, against the zero-allocation rule. The pool delete records up to 512, but the growth predates it: a table's detach zeroed every table beneath it, and the revoke and zombie loops run unbounded in one call. Ruling: seL4's shape, in three parts (SX53.3): the one-table detach (a table beneath keeps its stale record and the map refuses it until its own unmap, as seL4's `capPTIsMapped` does), preemption points with restart at seL4's work-unit count, and a ledger fixed at boot with a proved per-unit bound. The pool delete (formerly SX53.2 parts 10 and 11) becomes SX53.4, behind it, and SX53.3 to SX53.8 became SX53.5 to SX53.10, live citations moving with them.
- **D91. Preemption is count-only.** *Recorded 2026-12-06 at SX53.3 part 2's measurement; a session-lead ruling the owner may overrule.* seL4's `preemptionPoint` preempts at its work-unit limit only when an interrupt is pending (`isIRQPending`, a live read of the interrupt controller). seLe4n's kernel is a pure function: a live read inside a transition could be moved, merged or dropped by the compiler, and the specification would need an oracle input threaded through every transition; sampling the controller at entry would miss exactly the interrupts that arrive during a long call. Ruling: a call preempts once its units reach 100, and when the next unit could overrun the ledger, whether or not an interrupt is pending. It is deterministic and gives a fixed worst-case bound in units, which suits WCET analysis better than seL4's interrupt-dependent one. A restart is transparent to the caller, which re-issues the syscall, as seL4 programs already tolerate, so it is no ABI difference. Measured cost: one re-entry per 100 units, on long operations only.
- **D92. The work-unit count is local to each call.** *Recorded 2026-12-06; a session-lead ruling the owner may overrule.* seL4's `ksWorkUnitsCompleted` persists across calls and is reset only at its limit. Under D91 a persisted count would preempt a one-unit delete after 99 units of earlier calls, and, shared across threads of different labels, would make whether one thread's call preempts depend on another label's earlier work, a channel. Ruling: the count starts at 0 at each call and is carried by the delete loop itself, which is one tail-recursive loop, so it is neither a state field nor a returned pair (either would cost a frame proof per predicate or an allocation per call).
- **D93. The O(1) detach follows the hardware.** *Recorded 2026-12-06 as the session lead's recommendation; the owner decided it the same day.* Measured: keeping the root's flat translation table and making a translation live only where the walk reaches it (O(1) detach over reachability) leaves stale entries in the root's fixed-capacity table, so a root could refuse a map seL4 accepts, and per-address state outlives its mapping; each page table holding its own 512 entries, as in seL4, has no such difference, costs about twice as much to prove (about 50 files against 25), and retires the spare-cell machinery. The owner's decision (2026-12-06): per-table entries, option C, as SX53.3 part 3 in four sub-parts (3.1 to 3.4), after part 2 merges. Each table's two per-table arrays are built only through the carve and never shared, so once WS-UC lands a table's cells come from its untyped's region, as UC4's ownership rule already requires. Under the owner's standing rule, part 3 is re-measured against the tree as part 2 leaves it before any 3.1 code, although option C was measured on 2026-12-06.
- **D94. Preemption is visible at the seam, from the loop's own stop bit.** *Recorded 2026-12-06; session-lead rulings the owner may overrule.* The `Kernel`-level specification of a delete, a revoke and a space change answers `.ok` with the committed state whether or not the loop stopped, since `Kernel`'s refusal carries no state; preemption exists at the seam, `syscallDispatchFromAbi`, which is where the specification shows it. The stop bit has one owner, the delete loop (`deleteLoopK`, whose preemption exits are continuations), and the refusal-carrying arm hands it on as the internal refusal code `preempted` with the committed state, which the seam answers with `.restarts`; so the seam's answer is the arm's by construction, not re-derived from the post state. A post-state goal was measured first and refused: the operands re-resolved on the post state may not resolve when the run deleted a capability on the caller's own path, so the post state cannot tell a finished revoke from a preempted one. `preempted` is a `KernelError` constructor marked internal by a structural mark the error-number gates and the conformance table read, so no frame can carry it without a gate failing. The refusal-carrying arms equal their `Kernel` specification with `preempted` read as success (`RefusalCarrying.preemptedAsOk`); every other refusal still carries the state it was refused in. The decision is visible to the caller, so it is an information-flow obligation of SX54. Checked (2026-12-06): a finalisation is one unit whatever its waiters, and the cancel-all writes no ledger entry, so a waiter count reaches neither the unit count nor the ledger margin; the ledger margin reads `physicalWrites`, which no projection shows (`projectState` is invariant under it, `InformationFlow/Invariant/Operations.lean`), but the seam clears the ledger at every commit (`clearPhysicalWrites`, `Architecture/HardwareTables.lean`), so the margin reads only the call's own writes, the teardown of each deleted capability's own mapping (`slotMappedPages`) and the detach of tables named by final capabilities in the subtree; neither is a channel of its own. Finality is: whether a leaf's delete finalises reads the slot's derivation-tree siblings (`capIsFinal`, `linksMissObject`), which may be slots of another label, as seL4's `isFinalCapability` reads MDB neighbours; the preemption point refines that dependence, and SX54 carries it.
- **D95. The internal codes are confined by a check that reads the code, not by a theorem.** *Recorded 2026-12-06; the coordinator's ruling during SX53.3 part 2, which the owner may overrule.* The two internal codes (`preempted`, `deleteStuck`) reach the seam only from a delete run's exits. A theorem would have to say this of every arm: each arm's refusal-carrying form refuses only with a code that is not internal. Measured, that proof is several thousand lines, one case analysis per arm and per refusal path, and it buys little. The seam already handles any internal code safely by its discriminant: the mark (`KernelError.isInternal`) routes it to `.restarts` or to the `illegalState` frame and never encodes it (D94, D96). So the fact is enforced structurally instead. `SeLe4n.Testing.InternalCodeConfinement` (Tier 1) is a Lean metaprogram over the environment, written in the same style as the compiled-reach and census tools. It walks the transitive constant closure from the register-sourced entry's specification, its refusal-carrying form and the compiled entry, and stops at the three delete runs. In that closure it follows the term positions of each body and the `@[csimp]` and `@[implemented_by]` replacements, and it skips any definition whose result type cannot hold a `KernelError`. It fails if the closure contains either internal constructor, either exit, or any function that makes a `KernelError` from a number (`ofDiscriminant?`, `ofPayloadWords`, `ofErrorLabel?`). The walk over-approximates, so it fails closed. Inside each run, an exit may stand only as argument 2 or 3 of a `deleteLoopK` or `zombieDeleteRunK` application, the loop's stopped and stuck continuations, and below the exits each run reaches no internal constructor and no decoder. A run may be named only inside a match arm on `OperationId`, the arm must be one of the four `invocationPreemptible` lists, and each of the four must be found naming one. The fifth delete path, the IRQ handler bind over a final notification, runs the state-only `zombieDeleteRun` and produces no code. One over-approximation is cut by theorems the check reads: the audit reads decode a ledger word into a refusal record (`RefusalSlot.reason`, through `ofPayloadWords`), so the walk does not descend into `auditReadFastRefusal` or `auditReadWord`, each trusted by a theorem stating its refusal is not internal (`auditReadWordRefusal_not_internal`, `auditReadWord_error_not_internal`). The check accepts a trusted theorem only in one of those two statement shapes. Tested by breaking the relation: a `.preempted` refusal put in `dispatchInvocationByR`'s `tcbSetIPCBuffer` arm makes the check fail and name the path. The eight `isInternal = false` premises of the seam's theorems stay, as scoping: the six FFI frame theorems (`error_of_error`, `error_resumes_of_not_call`, `error_stages_no_frame`, `refusalLedger_write_is_caller_invisible`, `records_refusal`, `exempt_refusal_frames_ledger`), `declassificationRefusals_are_counted_and_attributed` and `refusalLedger_occupancy_is_not_a_covert_channel` each speak of an ordinary refusal, and the check is what says no ordinary arm can falsify the premise.
- **D96. A stuck delete answers the `illegalState` frame on every syscall.** *Recorded 2026-12-06; the coordinator's ruling during SX53.3 part 2, which the owner may overrule.* The loop's stuck exit (`deleteRunStuck`, the internal code `deleteStuck`) is answered at the seam with the `illegalState` refusal frame, as an ordinary refusal answers on a `Call`, on every syscall, and is not resumed with no frame on a non-`Call` as other refusals are. The reason is a gap in the register bank: with `.resumes` and the caller still current, the trapped context and the bank agree only off the x0–x5 window, and the seam's theorems could not prove the resumed context matches the bank there. The frame writes the window, so the answer is proved. The answer is unreachable on invariant states (`deleteLoopK_legal`, with `zombieDelete_legal` and `cspaceRevokeRunR_not_stuck`, stated over the revocation arm's run, for the arms), and a negative test pins it on a state whose derivation tree is broken.
- **D97. The old delete loops are retired; the census entries moved.** *Recorded 2026-12-06; the coordinator's census ruling (b) during SX53.3 part 2.* The rule stays: a definition the compiled entry runs is not listed as unexecuted. The old composition (`revokeFirstChildLoop`, `zombiePasses`, `zombieDescend`, `zombieDeleteAt`) and its measure (`ZombieReach`, `zombieOccupied` and their lemmas) are deleted. Its facts are now stated over the one loop: `deleteLoopK_legal` (no stuck exit on invariant states), `deleteLoop_slotsShrink`, `deleteLoopK_depth_never_binds` (replacing `zombieDescend_depth_never_binds`), `cspaceRevokeCdtFinalising_ok_childless` (replacing `zombiePasses_end`), and the progress measure (D98). Census moves: `KernelGuaranteeCensus` drops `zombieDescend_depth_never_binds` and `zombiePasses_end` and lists `deleteLoopK_depth_never_binds`, `zombieDelete_legal`, `cspaceRevokeRunR_not_stuck`, the restarts' progress (`cspaceRevokeRunR_preempted_lower`, `zombieDeleteRunR_preempted_lower`), `deleteLoop_slotsShrink`, `finaliseThread_keepsFinalised`, the final delete's steps keeping the derivation tree (`finaliseFinalObject_cdt`, `releaseFinalRegistration_cdt`, `retireFinalObject_cdt`), the audit reads' and the refusal frame's seam facts (`auditReadWordRefusal_not_internal`, `auditReadWord_error_not_internal`, `errorRefusalWords_frame_abi`) and `tagWord_restarts_ne`, so the theorem-liveness gate reaches every lemma under them; five helpers only the old loops used are deleted (`holdsSlots_of_zombieNextSlot`, `hasSlot_holdsSlots`, `SlotsShrink.names`, `SlotsShrink.capFinal`, `quiescentKeptOff.mono`). `KernelTransitionReachabilityCensus` drops its refusal-carrying entries (`syscallEntryCheckedR`, the `dispatch*CheckedR` routes, `replyRecvRoutedR`, the reply-receive operand arms and `RefusalCarrying.ofKernel`), which the compiled entry now reaches through the delete arms. `StateHoldPins` drops the `invocationRoutedArm` → `zombiePasses` alias, and `compiled_reach_pins.json` drops `zombieOccupied`. The specification seam (`syscallDispatchFromAbi`) became noncomputable with part 2, so the 29 specification definitions only it reached, and `checkedArmTaint` and `replyRecvAfterReplyTaint` that only they reached, are `noncomputable` and leave the compiled image; the last two drop from the pins. The pins gain the three `.elim`s of the constructors part 2 adds (`KernelError.preempted`, `KernelError.deleteStuck`, `SyscallOutcome.restarts`): the compiler generates one for every constructor of a type, no root reaches them, and the pins already hold every sibling's; they are bloat the gate rightly counts, and WS-KI removes the family. Whether one of these is in the precise kernel image is not this census's question: the compiled-reach and image-survivor gates own it, and this entry records only that the census follows them.
- **D98. A preempted run lowers a measure, so restarts end.** *Recorded 2026-12-06 at SX53.3 part 2.* The measure is the pair (occupied capability slots, unfinalised threads), ordered lexicographically (`occupiedSlots`, `unfinalisedThreads`, `deleteMeasureLt`, well-founded by `deleteMeasureLt_wellFounded`, `Capability/Invariant/Preservation/DeleteProgress.lean`). A unit that writes either empties a slot or finalises an object without filling one, and finalising a thread leaves every finalised thread finalised (`finaliseThread_keepsFinalised`). A unit that writes nothing (a pass whose budget or class is spent, a revoked child already gone) is reached only after a writing unit of the same call, so the state it stands on is already below the start; `deleteLoopK_progress` carries that as its premises. So a run that spends at least one unit ends strictly below its start, and a preempted run spent one: `zombieDeleteRunR_preempted_lower` and `cspaceRevokeRunR_preempted_lower`. Two loop changes made the measure exact. A revoked child whose slot its own passes emptied has left the source's children, so the loop goes back to the revocation's head and counts the move as a unit. And the final delete tests the slot's occupancy (`slotCapAt`) and does not delete an empty slot again. The carrier is the capability bundle with the reachable-delete bundle (`deleteProgressCarrier`), which every unit keeps.
- **D99. A delete loop's exit is pushed onto the report word, and the loop stops only while work remains.** *Recorded 2026-12-06 at SX53.3 part 2's heap measurement; the coordinator's rulings.* Measured: with the exits returned as a `DeleteRunResult`, every delete read 2 heap cells (an `Except` and a pair) and a refusal frame 13, against the gate's 0. The loop is a recursion, so its result is built before the inlined arm can take it apart; the zero-cell shape the other arms get from inlining is not available past a recursive call. Rejected: building the exit as a one-cell value (it still allocates), and running the loop twice to read its state and its exit (the second run's input is shared, so every unit's write copies). Taken: the exits push a code onto the state's report word, the per-entry word every routed arm already hands its result on (`deleteExitReported`, `SystemState.pushEntryReport`), and the arm pops it into the result it hands the dispatch (`deleteRunOfReport`), built where the dispatch takes it apart. The specification is unchanged: `cspaceRevokeRunR` and `zombieDeleteRunR` keep the loop at the three result exits, and the compiled forms are joined to them by `@[csimp]` (`cspaceRevokeRunR_eq_reported`, `zombieDeleteRunR_eq_reported`) from `deleteLoopK_map` and the push-pop identity (`popEntryReport_pushEntryReport`), so no lemma about the units is needed: the push is the exit's last write and the pop the arm's first read. The loop with its exits pushed is one out-of-line function (`deleteLoopReported`), so no caller hands it its exits as closures, which a module initializer would build and the linked image keep; `deleteLoop`, the zombie delete's run and the space change's run (`copyThreadSpacesZombieRunR`, its old root's delete read off the report through `deleteReportK`) are joined to it the same way, and the specifications are `noncomputable`, so no copy of them is compiled. The push and pop moved from `RoutedArms/Report.lean` to `EntryReportStack.lean`, below the delete loop. The confinement check (D95) walks each run's `@[csimp]` replacement with its body; the replacement names the exits only inside `deleteRunOfReport`, and since it is proved equal to the run, the run's own body, where the exits stand only as the loop's continuations, decides what the compiled form can answer. The refusal frame records its state once and branches only on its words (`errorRefusalWordsW`), so each branch returns a literal tuple and the record call is not duplicated per branch, which the state-hold gate counts. Separately, as seL4 checks for preemption only while work remains, a preemption point whose unit reached the loop's goal (a revocation's source has no child, a delete's slot is empty: `deleteGoalReached`) takes the goal exit, not a restart (`deletePreemptionExit`). The loop's limits and the ABI bound (`deleteWorkUnitLimit`, `deleteLedgerCapacity`, `deleteUnitLedgerMargin`, `kernelErrorAbiBound`) are `noncomputable` specification constants, so no module initializer holds them for the linked image to keep: compiled code decides each comparison against the literal through a `Decidable` instance proved from the constant's `_eq` theorem (`decLeDeleteWorkUnitLimit`, `decLtDeleteLedgerCapacity`, `decLeKernelErrorAbiBound`, `decLtKernelErrorAbiBound`), and the suites read the bound through a testing function proved equal to it (`SeLe4n.Testing.kernelErrorAbiBoundRead_eq`); the image's survivor list shrinks, gaining no pin. The Rust mirror of the bound keeps its own constant, which the conformance vectors pin.
- **D100. The heap channel closes with WS-UC, scheduled right after SX53.3.** *Recorded 2026-12-06; the owner's decision.* The carve's capacity check (`CarveRequest.heapAdmitted`) reads the kernel heap's free bytes, which every domain's carves draw from, so whether a carve is admitted depends on what other domains hold: a channel between domains that the flow policy does not account for. The owner's choice: close it by finishing WS-UC (UC6 to UC12), whose UC11 retires `heapAdmitted` once each carve costs its own untyped's region, scheduled right after SX53.3 and before the authority-policy proofs (SX53.6 onward), rather than by a label-partitioned heap check. Under the owner's standing rule that a plan is measured and fixed immediately before its work begins, WS-UC's first step is its plan's refresh against the tree as it then stands, with a measurement of object sizes: charging each carve its real compiled size against seL4's object sizes with a per-label slab, which the owner asked for. UC's rows are not rewritten until then.
- **D101. A table's entries are one interleaved array, an epoch is 64 bits, and the cut is at distinctness.** *Recorded 2026-12-06 at SX53.3 part 3.1; the coordinator's rulings.* Measured (2026-12-06): the HAL heap serves an allocation past its largest small class (4096 bytes) as a run of whole 4 KiB pages (`size.div_ceil(PAGE_SIZE)`), and a scalar array carries a 24-byte header, so a 4 KiB descriptor array and a 4 KiB epoch array would each take two pages, four a table, where one interleaved array of 512 16-byte entries (8216 bytes) takes three: taken, the descriptor word then a second word, the epoch at a leaf entry or the child table's object at a table entry, so the walk needs no map from physical addresses to objects. The carve is charged that run, 12288 bytes, from one Lean function mirroring the HAL's rounding (`kernelHeapCellBytes`), whose two constants Tier 3 pins against the Rust; measured on both QEMU lanes, a page table's carve reads 9 cells, 12528 bytes, and a root's 100 cells, 15816 bytes. The second word holds the epoch in 64 bits, so a map whose frame's counter would reach 2^64 is refused with `resourceExhausted`, the existing word (no seL4 error fits: its `NotEnoughMemory` is modelled as `untypedRegionExhausted`, which carries an untyped's bytes), checked after every seL4 check so the answer is seL4's whenever the bound is not hit; reaching it takes 2^64 maps of one frame, so it is unreachable in practice, and it buys the stale-record fact that an earlier epoch never equals a later one as a word. The agreement between the arrays and the flat maps needs table distinctness, which no fact held: stated as l4v states it, `unique_table_refs` with `valid_vs_lookup`, over the table's install record, which plays the mapped capability's part. The part was cut at a building boundary so one review can take it: 3.1 the storage, the bound, the primitives and distinctness kept by the install, the unmap and frame steps; 3.2 the agreement with distinctness kept by the remaining writers; the sub-parts after shift down by one.
- **D102. The kernel keeps no service registry, as seL4.** *Recorded 2026-12-24; the owner's decision ("Remove it, no replacement").* The registry SX6.7 made an invocation of its own capability is removed: the `serviceRegister`, `serviceRevoke` and `serviceQuery` syscalls, the endpoint's service record (the endpoint is its four queue words), the boot-installed interface table, `ServiceId` / `ServiceRegistration`, the `serviceRegistry` capability type and the two registry conjuncts of the cross-subsystem and proof-layer bundles.  Measured before the cut: the query answered only the id of an endpoint the caller already held, no kernel path read the interface record, and registering or revoking needed only the write right every client of the endpoint holds.  Syscall numbers 11–13 are retired and refused as any unknown number; no other operation is renumbered.  The capability-word target tags are internal to the kernel's CNode cells, so the tags after the retired one close the gap.  No name server is written now: one belongs in a root server when there is one.  This supersedes the 2026-11-18 choice to keep the registry as a seLe4n-only feature.

## 4. Rows

Every row is one PR.
- It bumps the patch version and syncs the documents CLAUDE.md lists.
- It runs `test_full.sh`. When `rust/` changes, it also runs `test_rust.sh` and
  `test_aarch64_cross_build.sh`.
- It runs the QEMU exerciser gate (`scripts/qemu_exerciser_lib.sh`, the one
  site of the scenario names and heap pins).

Every Tier 3 anchor scoped to a file a row touches is swept before Tier 3
runs. Every reading a row does not name stays as it was. A sub-task's proofs
land in that sub-task.

### Landed rows

Each row's record is its CHANGELOG entry; the decisions it took are in §3.
SX78 (`ARM_ASIDControl_MakePool` and `ARM_ASIDPool_Assign`) was done inside
SX53.2 and has no PR of its own.

| Row | Landed | Subject |
|---|---|---|
| SX1 | `v0.37.20` | Error payloads |
| SX2 | `v0.37.23` | The guard in the capability, and `resolveAddressBits` |
| SX3 | `v0.37.24` | Receive-side refusals are capability faults |
| SX4 | `v0.37.27` | The Restart thread state |
| SX5 | `v0.37.31` | The boot builds the root task's IPC buffer |
| SX6 | `v0.37.32` | Capability arguments as extra capabilities |
| SX7 | `v0.37.33` | seL4's syscall set and invocation labels |
| SX8 | `v0.37.36` | Notification scheduling-context donation, and the seL4 conformance table |
| SX9 | `v0.37.38` | Notification-lend assurance |
| SX10 | `v0.37.39` | The equal-binding-labels invariant, begun |
| SX11 | `v0.37.40` | Blocked threads carry their endpoint's label |
| SX12 | `v0.37.41` | The origin redirect deleted |
| SX13 | `v0.37.42` | The equal-binding-labels invariant: the toolkit for its creating sites |
| SX14 | `v0.37.43` | The cancel pops to the frame's recorded caller |
| SX15 | `v0.37.44` | The binding siblings and the one-slot grow toolkit |
| SX16 | `v0.37.45` | The frame family threaded, the pops as labelled steps |
| SX17 | `v0.37.46` | The creating sites, and preservation over every writer |
| SX18 | `v0.37.47` | The premise moved |
| SX19 | `v0.37.48` | The Call lend's refusal deleted, the lend parameter retired |
| SX20 | `v0.37.49` | The records view extended |
| SX21 | `v0.37.50` | Notification label coherence carried |
| SX22 | `v0.37.51` | The notification lend's check deleted |
| SX23 | `v0.37.52` | The records view extended with the endpoint queue links |
| SX24 | `v0.37.53` | The endpoint queue links' labels carried, the queue arms' teardown discharged |
| SX25 | `v0.37.54` | One in-place ReplyRecv reply leg and the composed blocking receive |
| SX26 | `v0.37.55` | The Send-take receive leg composed |
| SX27 | `v0.37.56` | The Call take composed, and the composed path's acceptance |
| SX28 | `v0.37.57` | The context-holding server's Call take in place |
| SX29 | `v0.37.58` | ReplyRecv's legs checks first |
| SX30 | `v0.37.59` | The answer's commutation toolkit |
| SX31 | `v0.37.60` | The rest of the toolkit and the answer-first equality |
| SX32 | `v0.37.61` | The caller's answer in the reply step |
| SX33 | `v0.37.62` | ReplyRecv's refusals in seL4's order, begun |
| SX34 | `v0.37.63` | ReplyRecv's refused receive, and its wrappers carrying their callee's state |
| SX35 | `v0.37.64` | The install checked first, and the C bound |
| SX36 | `v0.37.65` | ReplyRecv's receive capability resolved after the reply |
| SX37 | `v0.37.66` | The donation push's linked-frame refusal proven unreachable by freshness |
| SX38 | `v0.37.67` | The after-reply route allocation-free, with its QEMU scenarios |
| SX39 | `v0.37.69` | The state-hold gate |
| SX40 | `v0.37.70` | Specifications never compile |
| SX41 | `v0.37.71` | The composed path's remaining QEMU scenarios |
| SX42 | `v0.37.72` | Page-table teardown |
| SX43 | `v0.37.73` | Per-frame W^X as an invariant (removed at `v0.38.35`, as seL4) |
| SX44 | `v0.37.74` | Per-invocation rights as `Option AccessRight` |
| SX45 | `v0.37.75` | A call answered by nothing resumes at its SVC |
| SX46 | `v0.37.78` | Dead and duplicate theorems deleted, and a liveness gate |
| SX47 | `v0.37.79` | The Tier 3 Lean snippets read by the liveness gate |
| SX48 | `v0.37.80` | The unreferenced theorems deleted |
| SX49 | `v0.37.81` | Theorems only an anchor keeps, and the deleted claims restored |
| SX50 | `v0.37.82` | Duplicate copies deleted, their referrers repointed |
| SX51 | `v0.37.83` | Every listed claim states its subject |
| SX52 | `v0.37.84` | Every dispatch arm's projection stated over its operation |

### SX53 — Authority policy and `pas_refined` (D81)

The owner's ruling on D81 (2026-12-02): seL4's authority policy. The capability-only arms' target hiddenness comes from a state invariant, as in seL4's information-flow proof, with no new runtime refusal path and no ABI change. Measured at SX52 part 3 (D81): no capability/label agreement invariant exists; the CNode copy, mint and move gates compare the two CNodes' labels and never the label of the object the capability names; IPC transfer reads no label; and 26 of the 30 capability-only arms run no flow gate.

The row builds on seLe4n's N-domain configurable flow policy and does not replace it. The authority policy is stated over the configured domains, which SX53.6 first puts in place of the four-valued label (Odo X10; the owner's placement of 2026-12-27): `securityFlowsTo`, the three label maps (`objectLabelOf`, `threadLabelOf`, `endpointLabelOf`), and the flow gates. The flow gates stay. The kernel declassifies nothing, as seL4: the owner had the declassify calls and their log removed on 2027-01-01, and a trusted user-level program does it (`docs/DEPLOYMENT_GUIDE.md` §2.4). So the policy must be able to name that program: `DomainFlowPolicy` may be intransitive, letting `secret` flow to the declassifier's domain and that domain to `public` while `secret` does not flow to `public`, and no theorem of this row or the next may assume `securityFlowsTo` is transitive unless it takes that as a premise a deployment with such a domain can leave out. seL4's policies are the same: `pas_refined` and its integrity and confidentiality theorems ask no transitivity of the policy. Where seL4's `pas_refined` shape conflicts with one of these, the row says so and brings the conflict to the owner; it does not settle it silently.

Reordered at its measurement (2026-12-02, D82–D86, session-lead rulings the owner may overrule): the retype's caller-chosen object id was a flow from high to low (D82), so the row starts by deriving ids from the untyped and splitting the store's capacity by label (D83); seL4's ASID pools follow (D84); kind stability comes ahead of `pasRefined`, whose authority reads the target's kind; the boot checks the policy's well-formedness and `pasRefined` is the initialiser's obligation (D86).

The transitions that create or move a capability, measured at SX52 part 3 (each needs a preservation proof; every other writer needs a frame proof, and delete, revoke and unmap only remove authority): `cspaceInsertSlot`, `cspaceMint`/`cspaceMintChecked`, `cspaceCopy`/`cspaceCopyChecked`, `cspaceMove`/`cspaceMoveChecked`, `cspaceMutate`, `mintReplyCap`/`mintReplyCapWithCdt`, the IPC transfer (`ipcTransferSingleCap`, `ipcUnwrapCaps`, `endpointSendWithCaps` and its on-core form), the retype (`retypeFromUntyped`, `untypedRetypeObject`), `irqControlGet`, the set-space copy (`copyThreadSpaces`, `copyThreadSpacesZombie`), and the boot's `linkBootCapabilities`, `installRootServer` and `installIrqNodes`. Open questions the measurement named: the label of a CNode's holder (objects and threads are labelled separately, so `pas_refined` needs a thread's label to agree with its CSpace root's, or a new well-formedness conjunct); one object label for endpoints (`endpointLabelOf` against `objectLabelOf`); the retype's child label at a fresh identifier; and a boot path that takes no labelling context today.

- **SX53.1 part 1, `v0.37.97` (LANDED):** the retype names no object id; seL4's six words (`truncationMinimum .untypedRetype = 6`, the Rust `UntypedRetypeArgs` and `sele4n-sys` calls without `child_id`). The ranges are a state field (`SystemState.idPools`, one `ObjIdPool` per configured range, `PlatformBinding.objIdRanges` through `PlatformConfig.objIdRanges`), built by the last boot stage once every boot object is stored (`bootIdPools` in `linkBootCapabilities`; the QEMU and RPi5 bindings configure `confinedObjIdRanges`, the boot domain's and the upper domain's). A window's object `i` takes entry `i` below the top of the pool whose range holds the untyped's id (`windowObjId`), read from the state the carves start from, and the result pops them in place (`untypedRetypeWindowResult`); a range short of the window is `objectStoreCapacityExceeded`. The window's chain is `RetypeWindowSteps` (the carves, then the draw), and its lock footprint is stated over the drawn ids (`carvedChildLocks` over `Nat → ObjId`). The retype's projection theorem keeps its child-ids-hidden premise, now over the drawn ids, until part 7. Moved in at review: a delete returning its id to its range (`returnObjId`, a byte per id of the range), the boot checks of the ranges (`objIdRangesPlaced`) and per-label boot untypeds (`bootUntypedsLabelled`, `confinedMemoryPartitions`; each deployment's root task holds a boot-domain and an upper-domain untyped, so the exerciser's upper-domain scenarios carve from the upper range again). Not yet: the global `maxObjects` refusal (part 3).

- **SX53.1 part 3, `v0.37.99` (LANDED):** no global count refuses a carve. The window's `maxObjects` check, the per-carve admission's and `retypeFromUntyped`'s are removed; a range short of the window's ids is the one capacity refusal (`objectStoreCapacityExceeded`). The bookkeeping carries the pools' count (`SystemState.idPoolsCounted`: the objects and the free ids together fit `maxObjects`) in place of the separate count bound, which is derived from it (`SystemState.bookkeepingAgrees.countBounded`; the count-bounded layer between the builder's agreement and the kernel's is retired). A window keeps the count because its refusal asked the range for its ids (`untypedRetypeWindowRefusal_none_drawable`) and every object it adds is at one of them (`untypedRetypeWindowResult_preserves_bookkeepingAgrees`); an erase returns one id for the one object it removes. The boot proves the count from the placed ranges (`bootFromPlatformCheckedStartedFor_idPoolsCounted`): each range's free ids and the objects inside it fit the range, and every object outside every range is an idle thread, an interrupt node or the boot VSpace root, which the placement check now leaves room for. The unused capacity-checked store (`storeObjectChecked`) is retired with the global check.
- **SX53.1 part 4, `v0.37.100` (LANDED):** `retypeFromUntyped` is retired as a standalone transition; no ABI word changes. Its admission and its three writes are the carve's untyped stage, `untypedStageAdmitted` and `untypedStageWrites` in `Lifecycle/Operations/ScrubAndUntyped.lean`, and `untypedRetypeObject` is one admission check (`untypedRetypeAdmittedAt`) then the writes (`untypedRetypePerformAt`), or the refusal (`untypedRetypeRefusalWith`). The theorems that took a `retypeFromUntyped` success now take the `UntypedStage` relation, the stage's admission and writes over one step; the per-subsystem preservation proofs carry over unchanged in substance. Removed: the `NonInterferenceStep.retypeFromUntyped` constructor and the `KernelOperation.retypeFromUntyped` variant (35 operations, 35 per-core lifts, 31 with derived confinement; the carve's projection is `untypedRetypeWindow_preserves_projection`), the stage's per-core confinement lemmas and its three error-path lemmas, which named no operation any arm runs. The tests that called the transition go through the carve; the main trace's wrong-authority scenario, which only the standalone transition could reach, is removed. The renumbering of the later parts is part of this cut: the collision checks and the two error words are part 6 (renumbered at part 5), as retired holes.
- **SX53.1 part 5, `v0.37.101` (LANDED):** each carve's freshness is a premise its proofs read, no longer a fact read off the carve's own checks; the checks stay until part 6. `carveIdFresh st src childId` (the id holds no object, is no interrupt node's, and no untyped the source capability names records it as a child) is a conjunct of the carve's `UntypedStage`, and the window's chain constructor (`RetypeCarveChain.carve`) carries it for each carve. An admitted window proves it of every carve (`RetypeWindowFrame.carveIdFresh`, `untypedRetypeWindowCarves_chain_of_frame`) from its refusal and four invariants, the store's retype readiness `SystemState.retypeReady`: the object and ASID tables well formed, the bookkeeping agreeing with the store, and the derivation tree's shape (`untypedRetypeWindowResult_steps`). The readiness is one named predicate threaded up to where a premise bundle supplies it: the mapping arms' premises gain the bookkeeping (`MappingArmPremises.bookkeeping`, so `MappingArmPremises.of_kernelRecordsSound` derives the readiness from `proofLayerInvariantBundle` and `kernelRecordsSound`), and the records' and a syscall arm's premises gain it as a field (`RecordsArmPremises.ready`, `SyscallArmPremises.ready`, which `EntryPremises.arm` takes). An entry carries it across the trap-frame save, the IPC-buffer words and the argument spill (`retypeReady_saveCapturedSyscallFrame`, `retypeReady_syncUserWords`, `retypeReady_writeFfiRegistersToTcb`, each from `SystemState.retypeReady.of_kindPreservingWrite`). The theorems no bundle reaches gain the hypothesis `st.retypeReady` on the state they start from: the carve's capability-bundle theorem, the IPC payoff of the two checked dispatchers, the lenders' capability dispatch, the run-queue entry theorems that take `EntryPremises`, the SGI cover of the syscall step and the carve's cross-core non-interference theorem; the CHANGELOG entry lists them. The store-reader hygiene baseline is regenerated by its own tool, which drops the rows of the deleted theorems. The deleted-theorem audit (D76) of part 4 restores the three refusals part 4 deleted with the transition, restated over the carve (`untypedRetypeObject_refused_typeMismatch`, `_allocSizeTooSmall`, `_regionExhausted`) and rooted in the lifecycle guarantee census, and roots twelve stage restatements that no census named.
- **SX53.1 part 6, `v0.37.102` (LANDED):** the per-carve collision checks are removed. The untyped stage's admission (`untypedStageAdmitted`) no longer reads the child id for its own untyped's id, a live object, an interrupt node's id or a child the untyped records; it is the device, address, size, authority, reset and capacity checks, and the id's freshness is the stage's `carveIdFresh` conjunct, which the window proves of every carve (part 5). The refusal (`untypedRetypeRefusalWith`) loses its two branches, and the admission premise only the self-overwrite check needed goes with it: `RetypeWindowChecks.ids` and `windowObjId_admissible` no longer carry an id's distinctness from the untyped. `childIdSelfOverwrite` and `childIdCollision` are removed with every consumer; their words 24 and 25 are retired holes in `retiredDiscriminants` (`ofDiscriminant?_retired_childIdSelfOverwrite`, `ofDiscriminant?_retired_childIdCollision`), and Rust's `KernelError::RETIRED` and `from_u32` handle them as they handle 11, 35, 37, 56 and 57; no other word moves, and the encode bound is unchanged. The suites' guard checks of the two refusals are removed (the main trace's UMT-021 and UMT-023, the negative suite's H2 checks, H16-NEG-01 and S2-H-05); the error matrix's self-overwrite row becomes a row for `untypedAllocSizeTooSmall`, which no row exercised. The deleted-theorem audit (D76) finds no deleted theorem: the changed ones keep their names and lose only the components of the removed checks.
- **SX53.1 part 7, `v0.37.103` (LANDED):** the projection shows each id range's free ids where the range's first id is observable (`ObservableState.freeIds`, `projectFreeIds`; a shared component of the per-core view), and the retype's projection theorem takes no child-id premise. `untypedRetypeWindowHidden` is the source and destination CNodes and the untyped with its region; `untypedRetypeWindow_preserves_projection` and `untypedRetypeFromCap_preserves_projection` take `idPoolsLabelled` (every id a range holds carries the label of the range's first id, the state form of a binding's `labelingConstantOnRanges`, `idPoolsLabelled_deployment`), from which the drawn ids are hidden with the untyped (`windowObjId_hidden`) and the draw is invisible (`projectFreeIds_drawObjIds`). A delete's return of its object's id is invisible for a hidden object (`projectFreeIds_returnObjId`), so the final-delete retire's theorems take `idPoolsLabelled` too. Every other transition keeps the pools, and its projection proof reads that off the step. The deleted-theorem audit (D76) finds no deleted theorem.
- **SX53.1 part 8, `v0.37.104` (LANDED):** the fixtures, the pins and the image re-pin. The main trace carved with the single-object primitive at an id it chose (`untypedRetypeObject` at objects 50 to 60 and 602); every carve in it now runs the retype's own transition (`untypedRetypeWindow`, one object, the id read back from the capability the carve stores) over the trace's id range (`bootIdPools [(0, 64)]`, the boot's construction), so no trace names a child id. The output is unchanged, so `main_trace_smoke.expected` keeps its checksum; the scenario registry's three retype descriptions are brought to the trace's lines. Tier 3 anchors the trace's carve on the window and its range, and refuses `untypedRetypeObject` in the harness. The decode suites (`DecodingSuite`, `NegativeStateSuite`, the Rust ABI tests) already decode seL4's six words and refuse five, and Tier 3 already refuses a child-id word in the decode and the Rust arguments. The image pins (`kernel_image_survivors.json`, `compiled_reach_pins.json`) were re-pinned at parts 4 to 7 and are checked on both boards' images at this head. The deleted-theorem audit (D76) finds no deleted theorem. SX53.1 is complete.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX53.1 | **Retype ids from the label's range (D82, D87).** Part 1: the operation, the decode and the Rust ABI: the child-id argument removed, each carve's id drawn from the free list of the id range its untyped lies in, the ranges a state field set at boot, the window and its lock footprint stated over the drawn ids, and (moved from part 2 at part 1's review) a delete returning its object's id to its range's pool, a constant-time push checked against a byte per id of the range, so the heap exerciser's carve-retirement gate reads the id each carve took back through a read-only Lean seam and sees a retired id drawn again; and (moved from part 2 at part 1's second review, so the exerciser's upper-domain scenarios carve from an upper-domain untyped rather than a stopgap) the boot check of the ranges (`objIdRangesPlaced`: disjoint, inside the table, clear of the reserved ids, every boot object inside a range) and per-label boot untypeds (`bootUntypedsLabelled`: each boot untyped labelled by the range its id lies in, its region inside that label's memory partition, `PlatformConfig.memoryPartitions`; the RPi5, QEMU and exerciser configurations split RAM between their two domains and give the root task an upper-range untyped, which retired the exerciser's upper-domain untyped debt row). Part 2: the free list's invariants (every free id held by no object, kept by the window's draw and the delete's push; the ranges disjoint and clear of the sentinel and the interrupt-node ids, each inside the machine's physical address space, `objIdRangesPlaced`), every range of one label (the labeling agreeing with the ranges on QEMU, RPi5 and the exerciser), and the window's id refusals (its own id, an occupied id, an interrupt node's, an idle thread's, the sentinel) proved unreachable and removed, the window's admission taking the invariant instead; the window keeps its address check, and the global `maxObjects` refusal until part 3; each carve keeps its own collision checks until part 6. Part 3: per-label exhaustion in place of the global `maxObjects` refusal, at the window, in a carve's admission and in `retypeFromUntyped`: the table's bound comes from a count over the ranges (the objects and the free ids together fit the table, `SystemState.idPoolsCounted`, a conjunct of the bookkeeping from which the object count bound is derived), the boot proving it from the placed ranges (`objIdRangesPlaced`, whose sum gives the boot VSpace root its id). Part 4: `retypeFromUntyped` retired as a standalone transition taking a caller's id, with no ABI change: its admission and writes kept as the carve's untyped stage (`untypedStageAdmitted`, `untypedStageWrites`, stated over a step by the `UntypedStage` relation), its non-interference constructor and kernel-operation variant removed, its theorems restated over the stage. Part 5: each carve's freshness a premise its proofs read off the window's refusal and the store's invariants (`carveIdFresh`, `SystemState.retypeReady`), threaded to the entry theorems through the arms' premise bundles, with its carry lemmas across the entry's register writes; the checks stay. Part 6: the per-carve collision checks and the admission premises they need removed, and `childIdCollision` and `childIdSelfOverwrite` removed with every consumer; their words 24 and 25 become retired holes in `retiredDiscriminants` like 11, 35, 37, 56 and 57, each with its `ofDiscriminant?_retired_*` theorem, the Rust side handling them as it handles the earlier holes, and no other word moves (the encode bound and the `payloadLengthOfWords` literals unchanged). Part 7: SX52 part 12's retype theorem restated with no child-id premise, each observable label's free list in the projection. Part 8: the fixtures, the pins and the image re-pin | Child ids drawn from the untyped's label's range; the retype's projection without a child-id premise | The traces, fixtures and decode suites without the child-id word |
| SX53.2 | **ASID pools (D84).** seL4's ASIDControl and ASIDPool capabilities, the VSpace root's ASID taken from a pool, the pools labelled as l4v's `pasASIDAbs` labels them; it does SX78.1. Ahead of the policy, whose ASID labels it supplies. Measured (2026-12-03): a carved VSpace root takes the least free ASID of a global scan (`freshAsid?`, `freshAsidFrom`, from 1 to `maxASID` = 2^16) inside `carveRequestOf?` and, per carve, `CarveRequest.asidAtW` and the window's `CarveRequest.windowAdmissible`; when none is free the retype is refused `.resourceExhausted`. The ASID is a field of the root (`VSpaceRoot.asid`, never unassigned) and the binding a global table (`SystemState.asidTable`, rebound by `storeObject` when a root is stored). The page and table maps read the root from the capability and check that `resolveAsidRoot` binds the root's ASID back to it, as seL4's `findVSpaceForASID` check does. No projection reads the ASID table, so the scan's answer, a cross-label channel (D84), is outside the view. `AsidManager.AsidPool`, a bump allocator with its own proofs, and `asidAllocateWithShootdown` are reached by no kernel path (compiled-reach pins). No capability target, object kind or syscall names an ASID pool; seL4's labels 53 and 54 are absent rows of the conformance table. Parts, in order (approved 2026-12-03, with the ruling D89; D88, approved with it, superseded at part 6): part 1 (v0.37.105), the model with no ABI change: `asidLowBits` = 9 and `asidHighBits` = 7 as seL4's AArch64, ASID 0 `ASID.invalid` (seL4's `asidInvalid`), the high table a state field of exactly `asidPoolCount` = 128 slots (a `Vector`, so its size is carried in its type), two capability targets naming no object (the ASID-control authority, and a pool named by its high slot, so a pool's label is its slot's and no object kind is added), and the boot's configured pools (`bootAsidPools`: each in range and, when any is configured, holding every boot root's ASID, which is never 0, a well-formedness conjunct the started boot carries into the table), with pool 0 holding the deployments' boot roots and the ASID-control and pool-0 capabilities in each deployment's root CNode (the exerciser's land with part 3, its first invocation); the invariant's pool-membership and ASID-0 conjuncts land with part 4, which stops the retype taking ASIDs from the global scan; part 2 (v0.37.106), the labels: the labeling context labels each high slot (`asidPoolLabelOf`, so every ASID carries its pool's label as `pasASIDAbs` labels it), the index-partitioned family splitting the table at its midpoint (`asidUpperSlotBase` = 64); a binding's slot ranges (`asidSlotRanges`) index-aligned with its id ranges and proved to carry their labels (`asidLabelsAgree`) and a twentieth well-formedness conjunct (`bootAsidSlotsLabelled`), both retired at part 6; both confined deployments' untrusted roots moved to pool 64 (ASID 32768), which the boot takes beside pool 0; and the projection showing each slot's taken flag only to an observer its label flows to (`projectAsidPools`), every existing transition's projection proof closing the new component.; part 3 (v0.37.107), `ARM_ASIDPool_Assign`: decode, Rust ABI, the transition with seLe4n's flow gate, its proofs; landed with an unassigned root at ASID 0, which the table never binds (`asidTableConsistent`'s ASID-0 and unnamed-root conjuncts, so no mapping or table install reaches it), the kernel's boot root moved to `globalVSpaceRoot`, the boot root gate refusing a root that holds a table and the root-server stage requiring a named address space; the QEMU assign steps wait for a pool capability in the root task's CSpace; part 4 (v0.37.108), the retype's VSpace root carved unassigned (`freshAsid?`, the window's ASID admission and its `.resourceExhausted` removed), the map, table map, `TCB_SetSpace` and the context switch reading an unassigned root as seL4 does (the map arms refuse it `invalidCapability` 1, `TCB_SetSpace` refuses it `.illegalState`, the context switch falls back to the global VSpace), the ASID storage made two-level as in seL4 (approved 2026-12-04: each pool slot holds its pool's fixed binding array, one word per low-ASID entry, the lookup reading the pool by the high bits and the entry by the low bits through one reader, `asidLookup`; the assign and the retire write and clear an entry in place, and the global `asidTable` Robin Hood table is retired with every name that named it), so the pool invariant (every bound ASID in a taken pool, ASID 0 bound to nothing) holds by the storage's shape (`AsidPoolTable.taken_of_lookup`, `lookup_invalid`) and `asidPoolsWellFormed` is not stated; the labels-agree invariant (`asidBindingsLabelled`: a binding's pool label is its root's label) established by the boot and kept by the assign through its gate; the retire's TLB invalidation and shootdown round posted only for a root that holds an ASID; each boot pool's array built on its own (`freshPool`), never a constant shared between pools; and the exerciser assigning each carved root, and a root into a pool its boot takes empty; part 5 (v0.37.109, split from part 4 on 2026-12-04; it adds only an invariant conjunct and a view component and turns on no transition), in order: the labels-agree invariant carried by every kernel entry as the queue-labels stage's fourth conjunct (`asidBindingsLabelled` beside `QueueLabelsStage`'s three, since the records stage carries no labelling context; its one consumer is this part's projection proofs, the hidden-root delete case), then each observable pool's bindings in the projection, every transition's projection proof closing it; part 6 (v0.37.110), `ARM_ASIDControl_MakePool`: decode, Rust ABI, the untyped stage carving the pool from a 4 KiB non-device untyped with no children, the pool capability a derivation child of the untyped's, the pool's array built through `AsidPoolTable.freshPool` (out of line, as the boot's pools are built at part 4's review, so no closed constant is shared between pools and the pool's first assign writes in place); landed with seL4's check order (the table's free slot, the untyped, its children, the destination) and seL4's pick, the table's first free slot (`asidControlPoolSlot`, global, as seL4's scan of `armKSASIDTable` is), the untyped's free index set to its size and no child record made, and the exerciser's ASID-control capability in root slot 57. By the owner's ruling (2026-12-05) the ASID-control capability is confined as seL4 confines it: it authorises every ASID (l4v's `acap_asid' ASIDControlCap = UNIV`) and Control runs only from a label to itself, so its holder's label is every pool slot's label (`asidControlConfined`, the ASID-control clause of `pasRefined`, SX53.7). This is a state predicate over capabilities, not a property of the policy, so no boot check or well-formedness conjunct states it (D86): the root task, the initialiser, holds the capability at boot (RPi5 root slot 17, `virt` slot 23, as seL4's boot ABI gives it `seL4_CapASIDControl`) and drops or confines it before hand-over; the exerciser, running as the initialiser, makes its pool and deletes the capability before the windows. MakePool's projection theorem takes `asidControlConfined` and a hidden holder as premises. Part 2's per-label slot ranges are retired with it (`PlatformConfig.asidSlotRanges`, `PlatformBinding.asidSlotRanges` and `asidLabelsAgree`, `asidSlotLabelsAgree`, `confinedAsidSlotRanges`, the twentieth well-formedness conjunct `bootAsidSlotsLabelled`, `bootRootAsidLabel_eq`), the pools keeping their per-slot labels (`asidPoolLabelOf`) and the assign its label gate (D89); in their place a twentieth well-formedness conjunct reads the boot's own bindings (`bootRootsAsidLabelled`: each boot address space's pool is paired, by the configuration's `bootAsidPoolLabels`, with an id of its own id range, the binding proving each pair's label, `bootAsidPoolLabelsAgree`), and the boot's labels-agree theorem (`bootFromPlatformCheckedStartedFor_asidBindingsLabelled`) reads it. The table-full refusal is one bit every label's MakePool reads, as in seL4; with the holder confined to a label that owns every slot, no other label reaches it; part 7 (v0.37.111; split into parts 7 to 10 on 2026-12-05 by the owner's ruling, so that no pool delete goes live before pool-capability finality is right), the stale-root model seL4's `deleteASIDPool` implies, with no pool delete wired in: `AsidManager.AsidPool` and `asidAllocateWithShootdown` retired; every path that unmaps or invalidates through a root's ASID gated on the table binding the ASID back to the root, as `findVSpaceForASID` is (the table map's `rootAsidLive` refusal, the detach's and the unmap's invalidation, and a root's final delete releasing its ASID only when the entry names the root, seL4's `deleteASID` check, `releasedAsid`); the ASID invariants restated over bound roots, since a stale root keeps its ASID after its pool is gone (`asidBindingsConsistent` without its completeness conjunct; `vspaceAsidRootsUnique` and `vspaceCrossAsidIsolation` facts of every state; `liveMappingsWitnessed` and the slot witnesses over bound roots), each restatement a D76 row; `ghostsKept` carrying the ASID pool table, from which the one binding relation (`asidBindingsSub`) is derived; and the stale-root fact proved over the bundle (`proofLayerInvariantBundle.staleRootUnusable`: a root its ASID does not name is installed for no thread, restored on no core, and no core caches a translation read from it); part 8 (v0.37.112; split again on 2026-12-05 into parts 8 to 11, the object and its storage first), pools as objects, as in seL4: MakePool carves a 4 KiB ASID pool object from the untyped at an id its label id pool gives (the retype's window), the object holds its slot and its binding array, the table maps a slot to the pool's object id as a word, `asidLookup` reads through the pool object (`asidPoolView`, the lookup's one reader), and the assign and a retired root's release write the entry in place in the pool object (`withAsidEntry`, `@[csimp]` fast forms); the boot makes its pool objects from the configuration's objects (`withBootAsidPools`, checked by `bootPoolsBound`), and `bootRootsAsidLabelled` compares a boot root's label with its pool object's; a pool's label is its object's (`asidPoolLabelOf` reads the object the table names), MakePool's projection theorem takes the retype's premises (the untyped hidden), and the projection shows an observable slot's pool id, the pool's bindings being seen through its object; the pool capability still names its slot, observable to every observer until part 9, and is non-retiring, since no delete path clears the table's slot; every heap-gate reading stays 0 apart from MakePool's carve, which counts the pool object's own cells, and a retype carve's capability store branches on the type outside the CNode rewrite (`CarveRequest.storeCapW`), so a carve allocates no cell beyond its object's; an interim limitation until SX53.4 part 1: the last pool capability's delete leaves the pool recorded under its untyped, so that untyped's memory cannot be recovered (its reset is refused `revocationRequired`), low-impact because only the ASID-control holder, confined to the trusted initialiser, can make a pool; SX53.4 part 1 closes it; for parts 8 and 9 only, the exerciser carves its pool from a dedicated boot untyped (`poolUntyped`, root slot 58) so that its other trips still reset their untyped, and SX53.4 part 1 removes it; part 9 (v0.37.113), the labels and the capability: the pool capability names the pool object (`CapTarget.asidPool` carries its id, as seL4's `capASIDPool`), and the assign reads the base from the object (`asidPoolBaseOf`, as `capASIDBase`), refusing a table slot that names another pool with `invalidCapability 0` (`asidPoolNamedAt`, seL4's `pool != capASIDPool`) after the empty-slot `failedLookup`; finality, the derivation tree's runs, `live`, the retire target and boot linking read it through `namedObject`, with no second finality key, and the capability is observable where its object is; the label gate is the two-way gate over the root's and the pool object's labels; the capability stays non-retiring through `retirableKind`, so finality is computed for it but no delete clears the slot until SX53.4 part 1; `asidControlConfined` has been stated over object labels since part 8, and the object labels make nothing in `asidBindingsLabelled` redundant, since its bindings' labels are what the label gate establishes, so neither is restated; the pool deletes, the fixtures and the pins moved to SX53.4 on 2026-12-06 (D90), behind SX53.3's bounded delete, so the row ends at part 9 | The pool invariant (every bound ASID lies in a taken high slot's pool, and ASID 0 is bound to no root), from part 4, structural in the two-level storage; every ASID labelled by its pool's label (`asidPoolsLabelled`), from the boot's check; Assign's and MakePool's preservation obligations (as SX74.1) and their projection theorems over their steps; the retype's root unassigned and the map arms' refusal of it | The conformance suite's rows 53 and 54 implemented; QEMU: Assign and MakePool, each with its success and its first refusal, and a carved root mapped only after Assign; Tier 3 anchors the pool table's lookup and refuses `freshAsid?`, `asidTable` and `asidPoolsWellFormed` |
| SX53.3 | **seL4's bounded delete (D90).** Every finalising delete records a bounded number of physical writes per unit of work, and the ledger they go to is provisioned once at boot, so no kernel entry grows it. Measured (2026-12-06, from the review of SX53.4 part 1): `PhysicalWriteLedger.empty` reserves 128 entries and `pushWords` grows the buffer past them (`roomFor`, `growZeros`), so a delete that records more allocates inside the entry; this predates the pool delete: a table's detach zeroed every table beneath it, and the revoke and zombie loops (`revokeFirstChildLoop`, `zombiePasses`, `zombieDescend`) run every unit in one call with no preemption point. Parts, in order: part 1 (v0.37.114), the one-table detach as seL4's `unmapPageTable`: the detach records the parent slot's store, the table's own page zero and the ASID invalidation, at most three writes (`detachWrites_length_le`), and a table beneath keeps its install record, which the table map refuses (`invalidCapability 0`, seL4's `capPTIsMapped`, answered in place by the routed arm, `pageTableMapRecordedAt`) until that table's own unmap, finding the record stale, zeroes its page and clears it (`pageTableMap_of_recorded`, `pageTableUnmap_of_stale`); measured after it (2026-12-06): the compiled detach still erases every translation and epoch beneath the table (`rootEraseTranslationsBeneath`, `rootEraseEpochsBeneath`, each turn a scan of the root's slot array from 0, `slotBeneathFrom`) and hands back every removed slot cell (`handRootSpareCells`), so it records a bounded number of writes but runs unbounded in time, where seL4's `unmapPageTable` is O(1); part 2 (v0.37.116), seL4's preemption points (D91, D92, D94–D99): the revoke, the zombie delete and `TCB_SetSpace`'s delete of the old CSpace root run as one tail-recursive loop (`deleteLoopK`: the revoke's children, each child's zombie passes, each pass's descent), written with its exits as continuations, so the loop alone decides whether a run ends at its goal or at a preemption point (`deleteLoop` is the state it leaves and `deleteLoopStops` the stop bit, both the loop at fixed exits, joined by `deleteLoopK_eq`), and it is the specification the dispatch arms call; a unit is one revoke child's delete or one leaf's delete or finalisation in a pass, counted by the loop itself from 0 at each call, and once the count reaches 100 (seL4's `CONFIG_MAX_NUM_WORK_UNITS_PER_PREEMPTION`), or the next unit could overrun the per-syscall ledger (its entries plus 512 past its capacity), the call stops with the deletes so far committed; `TCB_SetSpace` runs the old root's delete first, as seL4's `ThreadControl` runs `cteDelete`, and its checks and slot sets only once the old root names nothing holding a capability, so a restarted call finds the old root emptier and carries on; a stopped arm answers the internal code `preempted` with its committed state (a `KernelError` constructor marked internal, which no frame encodes, proved at the seam), and the seam answers it with the outcome `.restarts` (tag 4: no frame, the trapped registers kept, ELR moved back to the `SVC`), so the thread re-issues the syscall (seL4's `Restart`, which seLe4n cannot use as the signal until SX62 makes `Running` real); the internal codes reach the seam only through the loop's exits, which a Tier 1 check reads off the code (`InternalCodeConfinement`, D95); a stuck run answers the `illegalState` frame on every syscall (D96); the loop answers `IllegalState` where its next unit is not admitted and a restart would not progress, an answer proved unreachable on invariant states and pinned by a negative test on a broken state; QEMU: a revoke and a zombie delete of more than 100 units, completing across restarts with the caller's registers intact; the old composition (`revokeFirstChildLoop`, `zombiePasses`, `zombieDescend`, `zombieDeleteAt`) and its measure are deleted, their facts restated over the loop and the census entries moved (D97), with every call site moved to the loop (the delete, revoke, IRQ handler clear and `TCB_SetSpace` arms, and the IRQ handler bind over a final notification capability); the loop has no fuel (every move runs a unit or goes to a lower phase, so its count bounds it); progress: a preempted run commits at least one unit, and the measure of occupied slots and unfinalised threads strictly decreases, so restarts end (D98); the loop's exits are pushed onto the report word and popped in the arm, so a delete allocates nothing, and a preemption point whose unit reached the goal answers that the run finished (D99); WS-UC's UC6 to UC12 follow SX53.3, before the authority-policy proofs (D100); part 3, the O(1) detach (D93, D101; the owner's decision, 2026-12-06, after part 2 merges; re-measured and re-ordered 2026-12-06): each page table and each address space's top level holds its own 512 entries, as in seL4, in sub-parts, each consuming only the ones before it: 3.1 (v0.37.117) storage, the epoch bound, the entry primitives and table distinctness: one interleaved array per table and for the root's top level (`TableEntries`, SeLe4n/Model/TableEntries.lean:32; `VSpaceRoot.topEntries`, SeLe4n/Model/Object/Structures.lean:237; `PageTableObject.entries`, :875), 16 bytes an entry, the descriptor word then the epoch at a leaf entry or the child table's object at a table entry, built only at the carve and the boot (`TableEntries.fresh`, SeLe4n/Model/TableEntries.lean:74) and never shared; the carve charges the array's real heap run, three pages, from one function mirroring the HAL's rounding (`kernelHeapCellBytes`, SeLe4n/Kernel/Lifecycle/Operations/ScrubAndUntyped.lean:1057, `tableEntriesHeapBytes` :1070, mirroring rust/sele4n-hal/src/lean_heap.rs:846), and the heap gate's carve pins move with it (scripts/qemu_exerciser_lib.sh:302); a map whose frame's epoch counter would reach 2^64 is refused with `resourceExhausted` after every seL4 check and before any write (`mapEpochRoomFor`, SeLe4n/Kernel/Architecture/PageTeardown.lean:122, in `tagFrameMapping` :155, the remap's refusals SeLe4n/Kernel/API.lean:4801 and the in-place admission SeLe4n/Kernel/VSpacePerform.lean:322), with every stored epoch below 2^64 (`tagFrameMapping_epoch_lt`, PageTeardown.lean:239) and a stale record's epoch never equal to a later one as a word (`tagFrameMapping_word_fresh`, :253); an entry's two words written in place and read (`TableEntries.writeEntry`, TableEntries.lean:175, `entryIs_writeEntry_ne` :201); and seL4's `unique_table_refs` with `valid_vs_lookup`, over the table's install record (`tableRefsRecorded`, SeLe4n/Kernel/Architecture/TableReferences.lean:39, `tableRefsRecorded.unique` :46), kept by `pageTableMap` (:94), `pageTableUnmap` (:188) and frame steps; 3.2 mappings covered: every mapping of an address space with a table page has its walk complete (`VSpaceRoot.walkComplete`: its level-1 to level-3 slots are present; the kernel's own boot root, with no table page, takes no table and no user map), so a table install, which installs only at a missing level (`missingLevel?`), never covers a mapping; kept by the map (its readiness check, `asidTranslationReady`), the unmap, `pageTableMap`, `pageTableUnmap` and the finalisation's detach (both erase the mappings beneath, `withoutSubtree`), the retype and delete of a table or root, and the boot builders, proved: the root server's stage already installs the three tables covering its buffer (`rootServerVSpace`, `installRootServer`, SeLe4n/Platform/Boot/RootServer.lean), as seL4's `create_it_pt_cap` does, and a configured user root maps nothing (`bootSafeUserVSpaceRootCheck`); with it `tableRefsRecorded`'s remaining obligations: kept by the finalisation's detach (`detachedRoot`, `rootDetachSplitLoop`, SeLe4n/Kernel/Capability/FrameFinalise.lean), by the retype and delete of a table or root, and by the boot builders; the fixtures (`fixtureMappableRoot`, SeLe4n/Testing/StateBuilder.lean) install real tables through the same builders, no fixture-only path; consumes 3.1's distinctness (landed `v0.37.118`: `MappingCoverageLifecycle.lean` proves the carve, the finalising deletes, the revoke and zombie loops, the live unmap and the remap keep both facts; `RootServerCoverage.lean` proves the root server's stage keeps both; the delete's case needed the retire to follow seL4's `finaliseCap`, each capability retiring only the kind it names (`slotRetireTarget_kind`, `slotRetireTarget_pageTable`), so a page table is retired only through its own capability, after its detach; the fixtures take `rootServerTable` objects; the composition over the whole boot pipeline, `bootFromPlatform` through `linkBootCapabilities`, is stated per stage only); 3.3 the table links agree (re-ordered 2026-12-07 by the session lead): every address space's top level and every installed table hold, at each slot the root's table links name, the child table's descriptor and object, and every other table entry is invalid; every table installed nowhere has every entry invalid (`tableEntriesAgree`, `VSpaceRoot.entriesAgree`, `clearTablesInvalid`, SeLe4n/Kernel/Architecture/TableEntryAgreement.lean); it is not a whole-kernel invariant: this part proves it kept by exactly three transitions, the table install (`pageTableMap_preserves_tableEntriesAgree`), the table unmap and the finalisation's table detach (`detachPageTablesState_preserves_tableEntriesAgree`, SeLe4n/Kernel/TableEntryDetach.lean); the table install and the table unmap write the parent entry in place (`writeSlotEntry`, `writeSlotEntryState`, `@[csimp]`), and so does the detach, spec and compiled (`detachPageTables`, `detachTableAt`): one parent entry cleared per detached table, the orphan's own entries and record left stale, as seL4's `finaliseCap` clears nothing in a table it detaches (the ledger's page zero, `tablePageZero?`, is a seLe4n hardening beyond it); the finalisation's frame becomes a write of roots and page-table entries (`vspaceObjectOnlyWrite`), every consumer moved to it; the clear-record facts: the table install installs only a table installed nowhere, so a stale orphan is never installed again (`pageTableMap_refuses_recorded`, `pageTableMap_installs_clear`), the finalisation keeps every table's record (`finaliseDestroyedCapabilities_keepsRecords`), and a carve builds every table clear (`CarveRequest.object_pageTable_clear`); the label invariant: every table an address space holds carries the address space's label (`tableLabelsFollowRoots`, SeLe4n/Kernel/InformationFlow/Policy.lean), the page-table clause of `pasRefined` in the shape of `asidControlConfined` (D81, D86): a state predicate whose preservation by the transitions that create or move a capability is SX53.7's obligation, kept by every step whose roots only lose tables (`tableLabelsFollowRoots.of_vspaceRootsShrink`) and by the table install of a table and a root of one label (`pageTableMap_preserves_tableLabelsFollowRoots`), and taken as a premise by the projection theorems of the table install, the table unmap and the finalising delete, whose detach now writes a table the root holds; consumes 3.1's primitives and distinctness and 3.2's coverage (an install covers no mapping, so a fresh table's invalid entries agree); its second half (v0.37.120): the agreement kept by the frame map, the unmap, the remap and the epoch tag (`vspaceMapPage`, `vspaceUnmapPage`, `tagFrameMapping`, `vspaceMapFromFrameCap`, `vspaceUnmapPageWithShootdownAndIcacheBroadcast`, `vspaceMapOrRemapFromFrameCap`, each a step keeping every table link, `tableLinksKept`, SeLe4n/Kernel/TableEntryLifecycle.lean), by the teardown's unmap pass (`unmapLivePagesState`), by the retype (`untypedRetypeObject_preserves_tableEntriesAgree`, `untypedRetypeFromCap_preserves_tableEntriesAgree`: the child at a fresh id is a clear table or a root with no slot and fresh top entries), by the finalising delete and its zombie and revoke loops (`finaliseDestroyedCapabilities_preserves_tableEntriesAgree`, `retireFinalisedObject_preserves_tableEntriesAgree`, `cspaceDeleteSlotFinalising_preserves_tableEntriesAgree`, `cspaceDeleteSlotZombie_preserves_tableEntriesAgree`, `cspaceRevokeCdtFinalising_preserves_tableEntriesAgree`: a page table is retired only where no slot names it, `finaliseDestroyedCapabilities_retireUnnamed`, and a retired root takes its slots with it), and by the root-server stage, whose builders write their tables' entries (`rootServerTableLinks`, `rootServerTable`, the fixtures' `fixtureMappableRoot` built through them; `installRootServer_preserves_tableEntriesAgree`, SeLe4n/Platform/Boot/BootTableCoverage.lean); still not a whole-kernel invariant: the other boot stages are 3.4's; consumes the first half; 3.4 (`v0.37.121`) the boot pipeline (cut from 3.3 on 2026-12-07 with the owner's approval): two boot checks, the configured user roots' top entries all invalid (`bootSafeUserVSpaceRootCheck`) and the kernel's boot root holding no table page (`bootSafeVSpaceRootCheck`, `VSpaceRootWellFormed`), each a refusal of trusted platform configuration of the same kind as the checks beside it, not an ABI change; the deployment proofs (the QEMU and RPi5 deployments and exercisers, the simulation contract) restructured through fresh-entries lemmas (a root built with fresh top entries passes both readers) before their `decide`, since the kernel cannot evaluate a table's 8 KiB array (`native_decide` is not used); `mappingsCovered`, `tableRefsRecorded` and `tableEntriesAgree` over the whole checked boot, `bootFromPlatform` through `linkBootCapabilities` (the configured objects, the boot root, the idle threads, the starts, the interrupt nodes, the root-server stage and the linking); and `vspaceRootReferencesReservedIdleSlot` (SeLe4n/Platform/Boot.lean) reading the `tables` slots and every entry's object word; landed at `v0.37.121`: the user root's check reads its entries in place (`TableEntries.allInvalid`, SeLe4n/Model/TableEntriesRead.lean) and the kernel root's eighth conjunct is `VSpaceRootNoTablePage`; the deployments rewrite each configured root through `bootSafeObjectCheck_vspaceRoot_of_freshTop` and `bootObjectReferencesReservedIdleSlot_vspaceRoot_of_freshTop` before `decide`; no table exists before the root-server stage (`tablesAbsent`, `bootFromPlatformChecked_tablesAbsent`), and the started stage meets the three facts (`bootFromPlatformCheckedStartedFor_mappingsCovered`, `bootFromPlatformCheckedStartedFor_tableRefsRecorded`, `bootFromPlatformCheckedStartedFor_tableEntriesAgree`, SeLe4n/Platform/Boot/BootPipelineTables.lean); still not a whole-kernel invariant; consumes 3.3; 3.5 the leaf entries (measured 2026-12-07 and cut in three with the owner's approval, the second cut again in two on 2026-12-07: every frame step stores the root alone, `vspaceMapPage` SeLe4n/Kernel/Architecture/VSpace.lean:175, `vspaceUnmapPage` :235, `tagFrameMapping` SeLe4n/Kernel/Architecture/PageTeardown.lean:153, the teardown's `unmapPageState` :338, and the compiled `vspaceMapPerformAt` SeLe4n/Kernel/VSpacePerform.lean:282 and `vspaceUnmapPerformAt` SeLe4n/Kernel/Architecture/VSpaceUnmapPerform.lean:184, so the leaf write adds a second object to each; their frames conclude a root-only write, `vspaceRootOnlyWrite` (PageTeardown.lean:480), which consumers read; and the map's and unmap's footprints, `lockSet_vspaceMap` and `lockSet_vspaceUnmap` (SeLe4n/Kernel/Concurrency/Locks/LockSetTransitions.lean:1512, :1532), hold no lock on the leaf table): 3.5.1 the frames and the lock: the map's and the unmap's footprints take for write the lock of the leaf table, the table the root's level-3 slot names for the address (`leafTableAt?`), resolved before the arm writes; the map's arm refuses, before any write, a root with no leaf table for the address, as it does today (`asidTranslationReady`), and the footprint is proved to cover every object the leaf write will touch (the root, the leaf table, the frame and the frame capability's CNode), the remap's unmap keeping the leaf table it resolves; every consumer that reads a root-only write off a frame step reads the address-translation-only write (`vspaceObjectOnlyWrite`) instead, and the root-only readers it retires are deleted; consumes 3.4; landed at `v0.37.122`: `leafTableAt?` (SeLe4n/Kernel/Architecture/VSpace.lean), the leaf table's `pageLock` in `lockSet_vspaceMap` (write) and in `lockSet_vspaceUnmap` (write, when one resolves), the coverage theorems in SeLe4n/Kernel/LeafTableFootprint.lean (`vspaceMapFromFrameCap_footprint_covers`, `vspaceMapOrRemapFromFrameCap_footprint_covers`, `vspaceUnmapPage_footprint_covers`, `vspaceMapFromFrameCap_refuses_without_leafTable`), and the root-only readers moved to `vspaceObjectOnlyWrite` (`savedRegsKept.of_vspaceObjectOnlyWrite`, `RecordsStage.of_vspaceObjectOnlyWrite`, `vspaceObjectOnlyWrite_keepsSlotsAndFrames`, `vspaceObjectOnlyWrite.eq_of_not_translation'`); 3.5.2 the leaf writes (cut from the leaf clause on 2026-12-07 with the owner's approval: about 37 proofs unfold the map or the unmap, 33 non-interference theorems name a frame step, and the clause re-proves every transition 3.3 and 3.4 covered; the map and the unmap land together, since the teardown's compiled unmap is the unmap's own, `unmapPageState_eq_inPlace` SeLe4n/Kernel/Architecture/PageTeardown.lean:387, and the remap is the unmap then the map, `vspaceMapOrRemapFromFrameCap_cases`, so the model never holds a stale descriptor): the map writes the leaf entry (the descriptor word, 0) and the unmap the invalid entry (0, 0), as seL4's `storePTE` stores the PTE and `InvalidPTE`, in place with no allocation, spec and compiled (`vspaceMapPerformAt`, `vspaceUnmapPerformAt`, the teardown's `@[csimp]` form), and through them the frame capability's map, the shootdown unmap, the remap and the teardown's unmap (`unmapPageState`, `unmapLivePagesState`); the root-server stage writes the buffer's leaf entry (`rootServerTable` at level 3, SeLe4n/Platform/Boot/RootServer.lean:83), as seL4's `map_it_frame_cap` stores the buffer's PTE; every frame step concludes an address-translation-only write (`vspaceObjectOnlyWrite`) and the root-only write (`vspaceRootOnlyWrite`) is retired; the agreement's existing clauses kept over the new writes; the table unmap and the detach as above; the non-interference theorems restated over the new writes, the leaf table's unobservability from `tableLabelsFollowRoots`, each restatement a D76 row; consumes 3.5.1; landed at `v0.37.123`: `storeThenWriteEntry` (SeLe4n/Kernel/Architecture/TableEntryWrite.lean) under `vspaceMapPage` and `vspaceUnmapPage`, the compiled `vspaceMapStepAt` and `vspaceUnmapPerformAt` writing the same entry, `rootServerTable`'s buffer entry, `tableEntriesAgree_writeSlotEntry_leaf` and `tableFactsKept` (SeLe4n/Kernel/TableEntryLifecycle.lean), and the frame steps' projection theorems given `tableLabelsFollowRoots`; 3.5.3 the leaf clause: the agreement extends to the leaves (a mapped entry's descriptor word is the translation's descriptor, an entry the root maps nothing at is (0, 0)), re-proved over every transition 3.3 and 3.4 proved the agreement over; consumes 3.5.2; landed at `v0.37.124`: `tableEntriesAgree` is the link clause (`tableLinkEntriesAgree`, the agreement 3.3 and 3.4 proved, renamed) and the leaf clause (`leafEntriesAgree`, `VSpaceRoot.leavesAgree`, SeLe4n/Kernel/Architecture/TableEntryAgreement.lean), stated over the level-3 tables a root holds (a table one of its slots names), for a root with a table page: every translation is page aligned, and the entry at index `j` of the slot at index `i` holds `mappingDescriptorWord` of the page `i * 512 + j` and a zero second word, so (0, 0) where nothing is mapped; a stale orphan is left to the clear-record facts, and a live root's translations beneath a detached table, kept until the teardown's unmap pass, are read by no slot it keeps; kept by the table install (`pageTableMap_preserves_leafEntriesAgree`, given `mappingsCovered`), the table unmap (`pageTableUnmap_preserves_leafEntriesAgree`) and the detach (`detachStep_preserves_leafEntriesAgree`, SeLe4n/Kernel/TableEntryDetach.lean), given each root's well-formed translation table, the frame steps through the root store then leaf write (`leafEntriesAgree_storeRootThenLeaf`, `tableFactsKept_storeRootThenLeaf`, SeLe4n/Kernel/TableEntryLifecycle.lean), the retype (a carved root maps nothing), the finalising delete and its loops, the root-server stage (`rootServerVSpace_leavesAgree`, its buffer aligned by `rootServerVAddrPlaced`, `rootServerBufferAligned_of_wellFormed`, SeLe4n/Platform/Boot/BootTableCoverage.lean) and the whole checked boot (`bootFromPlatformCheckedStartedFor_tableEntriesAgree`); 3.5.4 the epoch word: the tag writes the leaf entry's epoch word in place, spec and compiled, the agreement's leaf clause takes the epoch, and the tag's non-interference theorems are restated, each a D76 row; consumes 3.5.3; landed at `v0.37.125`: `tagFrameMapping` stores the root with the epoch, then writes the leaf entry (`storeThenWriteEntry`, the descriptor and `f.mapEpoch.toUInt64`), then the frame; the compiled map writes the same words in place (`vspaceMapPerformAt`, `rootDescriptorWordOf`, joined by `tagFrameMapping_eq_inSlot`); the leaf clause (`VSpaceRoot.leavesAgree`) adds that every recorded epoch is a translation's (needed because the map keeps the epoch table, only the unmap erasing an epoch with its translation) and that the second word is `mappingEpochWord`, zero where no epoch is recorded; the tag keeps the clause at a root that maps the address (`tagFrameMapping_tableFactsKept`, `asidRootMaps`); `tagFrameMapping_preserves_projection` takes `tableLabelsFollowRoots`, supplied after the map by `vspaceMapPageCheckedWithShootdownFromStatePerCore_preserves_tableLabelsFollowRoots`; 3.6 seL4's refusal of a map with no leaf table: the live `.vspaceMap` arm already refuses it, as `.translationFault` (`asidTranslationReady`, SeLe4n/Kernel/API.lean); it becomes `seL4_FailedLookup` with the missing-capability lookup fault and the bits left, as `decodeARMFrameInvocation` reports `lookupPTSlot`'s failure, the reply words checked against seL4's ABI; the suites install tables first; consumes 3.5.4's leaf writes and 3.2's coverage; landed at `v0.37.126`: the live map's refusal (`asidWalkRefused`, SeLe4n/Kernel/Architecture/VSpace.lean) and the remap's (`mapWalkRefused`, in `vspaceRemapRefusal`, SeLe4n/Kernel/API.lean), each branch a constant result (the heap gate's `vspace-map-no-leaf-table` reads 0), answer `.failedLookup false (.missingCapability bits)`, `bits` the walk's (`VSpaceRoot.walkBitsLeft`, SeLe4n/Model/Object/Structures.lean: 39, 30 or 21 where the level-1, level-2 or leaf table is missing, 12 exactly where the walk is complete, `walkBitsLeft_eq_pageBits_iff`); the frame `x2` 0, `x3` 2, `x4` the bits, length 3 (`mapWalkRefusal_errorFrame`), pinned in `tests/fixtures/syscall_return_abi.expected`; the label stays `errorLabelBase` plus the discriminant until SX73; the suites already installed their tables through the live arm or the root-server builders, so only the expected refusals changed; 3.7 the fixed ledger (formerly part 4, run before the walk by the owner's decision of 2026-12-07, "Ledger first"): `PhysicalWriteLedger.fresh` makes its one allocation at boot (1024 entries), `roomFor` and `growZeros` leave the runtime path, `pushWords` takes a room proof, each delete arm's per-unit bound (512 for the pool delete to come; the detach at most three, `detachWrites_length_le`) is a theorem of the kernel guarantee census, the delete loop's preemption check (part 2: stop when the next unit could overrun the ledger) reads the fixed capacity, and the heap gate covers the detach and the restart, each reading 0; measured 2026-12-07: the ledger is a word buffer whose record carries its decoding and its room (`PhysicalWriteLedger`, SeLe4n/Kernel/Architecture/PhysicalWrite.lean:282), made with 128 entries (`ledgerInitialEntries` :194, `empty` :295) and grown by `pushWords` (:379) through `roomFor` (:307) and `growZeros` (:234); the boot gives the installed state its own copy (`PhysicalWriteLedger.fresh`, SeLe4n/Model/State.lean:1960, through `withFreshPhysicalWrites` :1977, SeLe4n/Platform/FFI.lean:1077); the buffer is kept across syscalls, each seam marking it drained (`clearPhysicalWrites`, SeLe4n/Kernel/Architecture/HardwareTables.lean:223) so the next write starts it over (`baseCount`), and the HAL is handed each entry's three words in turn (`completePhysicalWrites`, `ffiApplyPhysicalWrite`, FFI.lean:1252, :1265), never the buffer; the delete loop plans against a capacity of its own (`deleteLedgerCapacity`, SeLe4n/Kernel/Capability/FrameFinalise.lean:2393, read by `deletePreemptAfter` :2417); `pushWords` is reached through `recordPhysicalWriteWords` (State.lean:2069) and `recordPhysicalWrites` (HardwareTables.lean:195) from about 35 compiled record sites in every arm that owes a write (the frame map and unmap, the table install, unmap and detach, the finalising delete, the carve's scrubs, the IPC overflow words and unwrapped badges, the error overflow word, the interrupt mask, the root-server stage), so a room proof at `pushWords` needs a write bound for every arm, not only the delete's; consumes part 2's loop; cut on 2026-12-07 with the owner's approval, in order, each consuming only the ones before it: 3.7.1 the capacity at boot: one owner, `ledgerCapacity` = 1024, which the delete loop's check reads (its own `deleteLedgerCapacity` retired), `empty` and the boot's copy (`fresh`) provisioned with it, and a write below it stored where the buffer lies; the heap gate drives the largest single unit a delete runs, a level-1 table's final delete with its subtree installed and a page live beneath (the detach's three writes and the page's unmap), reading 0; landed at `v0.37.127`: `ledgerCapacity`, `ledgerCapacityBytes`, `empty_bytes_size`, `size_fresh`, `size_pushWords_of_room` (SeLe4n/Kernel/Architecture/PhysicalWrite.lean, SeLe4n/Model/State.lean), `deletePreemptAfter` reading it and `deletePreemptAfter_false_room` (the unit the loop goes on to has the margin's room), and the QEMU steps `populated-table-delete-1` and the deletes after it; that step first read 42 allocations (133 with four pages beneath, `four-pages-table-delete-1`), as the compiled finalisation ran the specification whenever a page lay beneath the table, and is fixed in the same version: the pages beneath are unmapped in place after the detach, read off the root one at a time (`unmapBeneathLoop`, equal to the specification's `mappingsBeneathFrom` order by `unmapBeneathLoop_eq`), inside the loop's one unit for the capability, and every TLB shootdown round of an entry is posted over pools provisioned at boot to fixed sizes, each cell returned to its own pool and none pushed past its size (`pageRoundTargetOver`, `postedOpsOver`, `routeCells`, `routeOpsCells`, `pushCellCapped_length_le`), so the one-page, four-page and eighteen-page table deletes and a revoke over three mapped copies each read 0; the two table scenarios carve in the reverse of their delete order, so the id pool is left as found; measured at it: a unit's whole write bound reads the finalisers (`finaliseFinalObject`: `cancelAllIpc`, `cancelAllSignals`, `finaliseThread`, `finaliseSchedContext`, `finaliseReply`; `retireFinalObject`, `retireIrqNode`) and the teardown's unmap pass beneath a detached table (`orphanedTableMappings`, whose pages record no write once the detach has removed their tables, which is to be proved), none of which has a ledger frame lemma today, so the per-unit bound (at most `deleteUnitLedgerMargin`) moves to 3.7.9 with the other arms' bounds, which need the same lemmas; 3.7.2 the refusal fallback (the owner's decision, 2026-12-07): every compiled arm answers its refusals with constant results proved equal to the specification's, never by falling back to the specification's arm, which allocates; audited 2026-12-07, about eleven arms still run the specification on a refusal (through `dispatchInvocationBy`, `dispatchCopyBy`, `dispatchMintBy`, SeLe4n/Kernel/RefusalCarryingInvocation.lean); a Tier 1 check reads the compiled arms' code and refuses any reference to those three, and the QEMU heap gate drives each refusal, reading 0; consumes 3.7.1; landed at v0.37.128, the arms reading each refusal in place (SeLe4n/Kernel/RefusalReads/), the Tier 1 check `SeLe4n.Testing.SpecificationDispatchUnreached`, and one held-to-0 heap scenario per refusal kind; an arm whose writes would not land in place (a resize-due state) still runs its own operation's specification, a few named sites that 3.7.3 closes; 3.7.3 exactness (the owner's decisions "Staged" and "Retarget, exact in 3.7.3", 2026-12-08): the refusal readers made exact, as seL4's decode/invoke split leaves no invoke that fails: an insert at a key the table holds rewrites it in its slot at any load and never resizes (`RHTable.resizeDue`), so each arm's in-place condition holds wherever its refusal reader finds no refusal, and the 11 sites whose fallback still ran the operation's specification (the IRQ handler's notification bind, the thread's notification bind and unbind, the CNode move, the fresh frame map and the remap, the table map and unmap, MakePool, the scheduling-context configure and the service register) answer that state with a constant result proved unreachable; the IRQ handler's notification bind refuses with `illegalState` the three states seL4's `irq_node` invariant excludes (the capability in the node, an unaddressable node slot, a node slot holding anything but a notification capability or nothing), and the remap refuses a root whose table holds the address in more than one slot, pointing to the well-formedness lemma; the fallbacks' state-hold pins are deleted; consumes 3.7.2; 3.7.4 the direct-indexed object store, with the hash table removed (the owner's decisions, 2026-12-09: the store indexed by id, widened the same day to "remove the hash table code entirely to reduce the kernel size", and run right after 3.7.3): the part's goal is that every `RHTable` and `RHSet` use but the per-root `mappings` and `mappingEpochs` is deleted, and no later part, 3.8 among them, adds one; those two maps are the table's last use, and SeLe4n/Kernel/RobinHood/ dies at 3.8 with them. Its measurement step, before any work starts, enumerates every remaining use; the inventory today: (1) the object store (`SystemState.objects : RHTable ObjId KernelObject`, SeLe4n/Model/State.lean:1353) becomes an array indexed by object id over the per-label id ranges, so a hit and a miss are each one load, with no resize and no load-factor reserve; (2) the run queue's per-thread links: measured (2026-12-09), the compiled kernel already keeps them in the TCB (`TCB.runPrevCode`, …, SeLe4n/Model/Object/Types.lean:2178-2190), and `RunQueue.links` (SeLe4n/Kernel/Scheduler/RunQueue.lean:227) lives only in the ghost queue (`SchedulerState.runQueue : Erased …`), so the item is the ghost links' swap from the table to a function; (3) the interface registry (`SystemState.interfaceRegistry`, SeLe4n/Model/State.lean:1373) becomes an array sorted by interface id, filled at boot, at most `maxInterfaces` = 64 entries (a boot check), read by binary search (the owner's decision, 2026-12-09; the caller names the interface id, so a dense registration index would change the ABI); (4) the per-root `mappings` and `mappingEpochs` (SeLe4n/Model/Object/Structures.lean:200, :222) are not touched: they are the flat maps 3.8 retires, and porting them only for 3.8 to delete them is double work, so they are the table's last use and SeLe4n/Kernel/RobinHood/ dies at 3.8 with them; (5) the ghost tables move to the plain functional maps the proofs need: `LifecycleMetadata.objectTypesGhost` (SeLe4n/Model/State.lean:1188), `UniqueSlotMap`'s table (SeLe4n/Model/Object/UniqueSlotMap.lean:45) and `RHSet` (SeLe4n/Kernel/RobinHood/Set.lean:26); `FrozenMap.indexMap` (SeLe4n/Model/FrozenState.lean:82) is measured (2026-12-09) not a ghost but the executable index `FrozenMap.get?` and `set` read, so it becomes an executable index of its own (a key array sorted for binary search). The object ids become dense (the owner's decision, 2026-12-09: object ids are kernel-internal, so no user observes their numbering): each label's range and the fixed boot ids (the sentinel, the boot address space, the idle threads, the interrupt nodes) are laid out contiguously from 0 below `maxObjects`, so an id is the store's array index with no translation; and `invExt` keeps its name as the store's well-formedness predicate, redefined over the interface, with one D76 row recording that every theorem naming it keeps its statement text and that it means store well-formedness under both representations. The cut, one PR per part, in order: 3.7.4.1 the ghost run-queue links; 3.7.4.2 the interface registry's sorted array; 3.7.4.3 the proof-only object-index set and object-type map; 3.7.4.4 the CNode's whole-map reads from its slot array (the slot capability list, the slot folds, the boot CNode check, the slot-count bound) and the frozen CNode's radix tree taken as the slot array, `buildCNodeRadix` and its configuration deleted; 3.7.4.5 the CNode slot map's ghost table (`UniqueSlotMap`) read from the slot array, the wrapper and the table's `filter` deleted, and the uniqueness predicate `slotsUnique` restated as the bound the slot array gives (every occupied slot within it) (landed `v0.37.135`); 3.7.4.6 `FrozenMap`'s executable index, the keys held in an array sorted by an injective word beside the values and found by the binary search the interface registry compiles (`SeLe4n.lowerBoundIndex`), an absent key inserted where the search stops (landed `v0.37.136`); 3.7.4.7 the object-store interface over the table (landed `v0.37.139`: `SystemState.objects : ObjectStore`, its lemmas the lookup after a write to the same id and to a different id and the write's well-formedness, the type naming no operation of its own until the swap so that unported proofs keep the table's rewrite lemmas); 3.7.4.8 to 3.7.4.11 the proofs ported onto it, one directory slice each: 3.7.4.8 `Model/` and `Platform/Boot` (landed `v0.37.140`: lookups after writes read through `ObjectStore.getElem?_insert_self` and `getElem?_insert_ne` in bracket form with no detour through the table's `get?`, the interface gaining `invExtK_insert`, `modify_of_getElem?` and `invExt_mapValueAt`, the empty stores stated once by `SystemState.bootEmpty_objects_getElem?` and `default_objects_getElem?`, the IPC copy `default_objects_getElem_none` deleted), 3.7.4.9 `Kernel/Capability` and `Kernel/Lifecycle` (landed `v0.37.141`: the interface gaining `getElem?_insert`, `getElem?_mapValueAt` and `getElem?_erase_self`), 3.7.4.10 `Kernel/IPC` (landed `v0.37.142`, no interface lemma added), 3.7.4.11 the rest of `Kernel/` (landed `v0.37.143`, no interface lemma added); the table's own mechanics (size and capacity, `toList` and `ofList`, the erase's load premise, `findsKey`, the `mapValueAt` algebra, `fold`) stay on the table until the swap replaces or deletes them; 3.7.4.12 the dense id layout and its coverage proofs, still over the table (landed `v0.37.144`: lower range `[2, 0x7002)`, idle threads `[0x7002, 0x7006)`, interrupt nodes `[0x7006, 0x7146)`, upper range `[0x7200, 0xE200)`; `objIdRangesPlaced` refuses a range ending past `maxObjects` and `idPoolsPlaced.dense` carries the bound, so every id a retype draws indexes the store; the bound on every stored id of a deployed boot, which the array needs for its writes, is proved with the swap); 3.7.4.13 the array swapped in (landed `v0.37.145`: `ObjectStore` one cell per id, an insert past its capacity growing it to `max (2·capacity) (id+1)` cells and charged so (`storeInsertGrowHeapBytes`, `storeWindowGrowHeapBytes`); every object-index id below `maxObjects` (`SystemState.objectIndexBounded` in `bookkeepingAgrees`, the boot's `bootObjIdsIndexed`, the drawn ids' `idPoolsPlaced.windowObjId_lt`); the table's object-store operations and 72 table lemmas deleted, the one claim among them and the two retype heap claims restated over the store (`ObjectStore.modifyInPlace_capacity`, `storeInsertGrowHeapBytes_objects_eq_zero`, `storeInsertGrowHeapBytes_le_window`), the deletion audit table in the PR; the state-hold gate re-pinned at 4,074 holds by the owner's choice, 3.7.8 shrinking it below 3,794). The order of work: after the measurement, the first step puts a small object-store interface in front of every caller (a lookup, and lemmas for a lookup after a write to the same id and to a different id); the proofs are ported onto that interface; the array is swapped in underneath it as the last step. The dual queue, the flow gates and the service registry keep their meaning unchanged, and the run queue's links stay the intrusive TCB fields they already are. `RHTable`'s own lemmas are helpers and go with the table; every kernel-guarantee theorem whose statement mentions a table is restated over the structure that replaces it, with a D76 row each, and none is deleted; the part's deletion audit table is part of its PR; consumes 3.7.3; 3.7.5 the static no-allocation check (landed at `v0.37.146`; measured 2026-12-12: 11 kernel entries reach 2,310 compiled declarations): a Tier 1 census over the compiled IR the C is printed from (`SeLe4n.Testing.NoAllocationCensus`, its analysis `NoAllocationAnalysis`, its pin `NoAllocationPins`), from every `@[export]` of the kernel image's modules except the boot entries (`BootEntryContract.bootEntries`), which lists every allocation site the reached code holds: fresh constructors, strings and big literals, closures, boxed words, array growth, Nat results that can pass the scalar range (the owner's card, 2026-12-12: these fail and are pinned) and closure applications, whose code is unknown, each failing and pinned by class and declaration with its count, shrink-only; a copy-if-shared site (a `reuse`, a constructor on the shared arm of an `isShared` test or a join point only that arm reaches, a copying array write) is reported and does not fail; a callee with no IR body that `leafClass` (library functions) or `ffiClass` (the HAL bindings, each listed by name) does not classify fails, every Nat operation counting as a possible bignum and every library function that runs a caller's function counting as an indirect site; witnesses (`NoAllocationWitnesses`) show each class found where it is and nowhere else; the pin first held 1,231 rows (fresh 1,355 sites, closure 25, boxed word 125, array growth 85, bignum 9,768, indirect 233; 6,195 copy-if-shared reported); the heap scenarios crossing the capacity thresholds moved to 3.8 (the owner's card, 2026-12-12, "Bring the table walk forward"); the pinned sites are then fixed before the walk (the owner's card, 2026-12-12, "Fix signal and IPC sites first"): the signal arm at `v0.37.147` (261 fresh sites to 0), then the IPC arms, with out-of-line steps answering their refusal through one refusal word in the state rather than a built result (the owner's card, 2026-12-13): every pool threshold (the page descriptors, the collapse descriptors, the page operands) and the 16-round collapse need 16 or more page rounds in one entry, and 13 or more pages mapped into one root cross the flat map's resize, which allocates (`RHTable.resize` under `vspaceMapPerformAt`), so they are held to 0 once the walk retires the flat maps; consumes 3.7.4; 3.8 the walk: `lookup` and `mappedPageLive` restated over the walk from the root through the installed tables (at most four object lookups), the O(1) detach (one parent entry cleared, a subtree's entries dying with its tables), and the flat maps and the spare-cell machinery retired (`mappingSpare`, `epochSpare`, `rootWithoutTranslationCell`, `rootEraseTranslationsBeneath`, `rootEraseEpochsBeneath`, `handRootSpareCells`, `slotBeneathFrom`), the invariants restated over reachability (D76); the kernel's own boot root (`rpi5BootVSpaceRoot`, `qemuVirtBootVSpaceRoot`: `globalVSpaceRoot`, ASID 0, no table page) holds identity translations in the flat map, and as measured at 3.2 no executable lookup reaches them: every user lookup resolves an ASID (`resolveAsidRoot`, `none` for ASID 0, `resolveAsidRoot_invalid`), a thread on that root runs on the global operands with no lookup (`globalVSpaceOperands`, SeLe4n/Kernel/Architecture/HardwareTables.lean), `mappingStore?` needs a table page, and the translations are read only by the boot checks (`bootSafeVSpaceRootCheck`, `VSpaceRootWellFormed`) and by invariants quantified over every root; the HAL builds the kernel's real tables itself (`BootPageTables`, rust/sele4n-hal/src/mmu.rs); so 3.8 moves those translations out of the flat map into a kernel-window record the boot checks against the HAL's tables, as seL4 builds its kernel global tables at boot outside every user VSpace, and the invariants over every root lose the kernel root's case, and the 18-page heap scenario comes back, held to 0, once the flat maps retire; consumes 3.7.5 (re-ordered behind the ledger and the toolchain move on 2026-12-07, then brought ahead of both by the owner's card of 2026-12-12; the threshold scenarios of 3.7.5 come back with the 18-page scenario at step (5)); measured 2026-12-07 and cut, in order, about ten PRs: (1) groundwork: the epoch word holds the epoch plus one (epoch 0 told from none), a descriptor decoder with its round-trip proof, and a canonical-permissions invariant; (2) the kernel-window record checked against the HAL's `BootPageTables` through an FFI query, the kernel's boot root keeping no translations (the record also owns user roots' top entry 0, which the HAL writes as the EL1-only kernel window); (3) the walk and its bridge to the flat maps; (4) the readers moved to the walk (about three PRs); (5) the flat maps retired (the epochs, then the translations), the detach invalidating the ASID in the model; (6) the O(1) detach, and the table list retired; the flat maps (`mappings`, `mappingEpochs`) are the hash table's last use after 3.7.4, so SeLe4n/Kernel/RobinHood/ is deleted with them at step (5), and the module dies at 3.8 with its last use; and the remap written as seL4 writes it, once the walk is in: seL4's `decodeARMFrameInvocation` on a frame capability already mapped at the address hands `performPageInvocationMapPTE` the new entry, which overwrites the old one in its slot, so with the walk a remap is one PTE write: the remap's specification is rewritten to overwrite the entry in place rather than unmap and map again, its perform is that one write, and its noninterference and preservation proofs are restated, each with its D76 row; 3.9.1 (rows 3.9.1 to 3.9.6 were 3.7.6 to 3.7.11 until the owner brought the walk ahead of them, 2026-12-12) the in-place fault take: the held caller's reply-receive that takes a third thread's fault takes it in place, and its heap scenario, one per fault kind, is held to 0 (it reads 76 to 107 cells today, all freed before the entry returns) (the remap's in-place overwrite is 3.8's, since writing it now would write the per-root flat map that 3.8 deletes); consumes 3.8; 3.9.2 the interrupt-node invariant (`irqNodesWellFormed`: each node's slot addressable and empty or holding a notification capability, and no capability a CNode slot or a thread's CSpace root holds naming a node) proved preserved by every kernel transition: the transitions that write a CNode slot or a thread's CSpace root (the copy, mint, move, delete and revoke, the IPC capability transfer and the reply capability, the retype's child capability, the space change, the IRQ issue, bind and clear, MakePool) each by its own proof and the rest by frame lemmas, so the bind's three `illegalState` states are unreachable on every reachable state; until then the dispatch theorem stays unconditional and the invariant feeds only the unreachability lemma (`irqHandlerSetNotificationInPlace_or_overFinal`); consumes 3.9.1; 3.9.3 the uniqueness analysis: every copy-if-shared site 3.7.5's check reports is proved unshared on every kernel entry, and the class then fails the check rather than being reported; consumes 3.9.2; 3.9.4 the per-arm write bounds, each a theorem of the kernel guarantee census: the delete loop's unit (at most 512), the IPC arms (the message's overflow words and unwrapped badges), the carve (its fan-out), the frame and table arms, the interrupt mask, the error return and the boot stage, and the ledger drained at every entry; consumes 3.9.3; 3.9.5 the room proof: `pushWords` takes `baseCount < ledgerCapacity`, every record site takes it from 3.9.4's bounds, and `roomFor` and `growZeros` are deleted; consumes 3.9.4; 3.9.6 the toolchain move to Lean 4.36 (the owner's card, 2026-12-07; it closes the double-release row of docs/REGISTERED_DEBT.md, Lean 4.28's `ExpandResetReuse`, fixed upstream in 4.31), in four PRs, in order: (1) version-agnostic preparation, code that builds under both toolchains; (2) the HAL's runtime glue for the new runtime (rust/sele4n-hal/src/lean_heap.rs and the exported runtime symbols); (3) the bump itself (`lean-toolchain`, the toolchain version in CLAUDE.md and the docs); (4) closed-term hoisting under the new compiler and the re-measurement of every heap-gate pin, survivor and compiled-reach pin; consumes 3.9.5 | The detach's bound and the stale record's safety (a refused map is the only way back to a recorded table, and no translation through a detached subtree is live); the restart's preservation obligations; the ledger's room per unit | Tier 3 anchors the detach's shape, the map's refusal of a recorded table and the retired names; QEMU: the stale table refused, unmapped and mapped again; a preempted revoke restarted; the heap gate reads 0 on every entry |
| SX53.4 | **ASID pool delete (D84, D90).** Moved from SX53.2 parts 10 and 11 on 2026-12-06 (D90), behind SX53.3, and redone on main after PR 1173 closed (the owner's decision, 2026-12-28), right after the fixed 1,024-entry ledger; landed v0.38.2. Measured before it (2026-12-28): the last pool capability's delete reached `retireFinalObject` with a target `retirableKind` refused, so `strandFinalObject` took the pool out of the carve records (its untyped resets, v0.37.183) but left the pool object, its slot of the ASID table and every binding in it. One PR: the pool kind is retirable, and a pool's retire is seL4's `deleteASIDPool` (`deleteAsidPoolAt`, SeLe4n/Kernel/Capability/AsidPoolDelete.lean): for each of the pool's 512 entries, re-read at each step, an entry that names a root has its invalidation recorded and its round posted (`asidPoolReleaseStep`), then, while the table's slot still names the pool, the slot is cleared, and the pool object is erased; no root is written, so its roots are stale as seL4 leaves them; the compiled loop counts in a 16-bit word (`asidPoolReleaseWordLoop`, a `LoopBounds` row under `asidPoolSize`); deleting the ASID-control capability does nothing to the table; the TLB invariant kept by the delete (`deleteAsidPoolAt_preserves_tlbInvalidationConsistent_perCore`) and every delete path's preservation and projection proofs repaired over it; the regression test for a stale root after a pool is made again in its slot (VSpaceCapabilityBindingSuite §5s). Ledger (agreed with the ledger work, 2026-12-28): the pool's retire is one unit with no inner preemption point, as in seL4, so a unit records at most 516 writes (a table's detach, a page's unmap and a retire of at most `asidPoolSize`); `deleteUnitLedgerMargin` becomes 520 (the loop's check reads the base count as a word, so the margin keeps four entries past the unit), a delete or revocation call is read off that check (`deleteLoop` and `zombieDeleteRun` at most 1,020 from a start whose pending writes fit the ledger), `armWriteBound` becomes 1,024, `ledgerCapacity`, and the exerciser's syscall high-water bound (`LedgerEntry::proved_bound`, the table in scripts/qemu_exerciser_lib.sh) follows it. The exerciser keeps pool 0's capability (root slot 36) to its last scenario, whose delete retires pool 0; its MakePool trip carves from the root task's resettable untyped, and the dedicated pool untyped (`poolUntyped`, root slot 58) and its anchor trips are removed | A pool's delete invalidating every ASID it unbinds (no TLB entry tagged with an unbound ASID); the pool unit within the delete margin and every syscall within `ledgerCapacity` from a drained start | The heap gate's 129-root scenario (the pool the boot leaves empty, filled) deleting its pool reads 0, and the stale root's table map refused `asidNotBound` and frame unmap read 0; the ledger high-water count within the proved bound |
| SX53.5 | **Kind stability (`valid_cap`).** Every capability names a present object of the kind the capability is used as, and that kind is stable while a capability names it; the IRQ node's slot invariant; the two IRQ handler arms; `irqNodeHoldsNotificationCap` retired only behind a refinement theorem. Ahead of `pasRefined`, whose authority reads the target's kind | Kind stability preserved by every kernel transition | Each preservation theorem in the kernel-guarantee census |
| SX53.6 | **Labels with any number of domains, then the authority policy, its labels and its well-formedness (Odo X10).** First the kernel's flow checks and non-interference theorems move from the four-valued `SecurityLabel` (low/high by untrusted/trusted, in which one pair alone has no flow either way, so at most two VMs are isolated from each other) to the configured domains and their `DomainFlowPolicy`, which already exists over any number of domains; the label maps, the flow gates and `securityFlowsTo`'s about 380 uses in 41 files (`v0.37.210`) are restated, none weakened, and the four-valued label stays only as one configuration of the policy. Then seL4's authority graph (`Auth`: Control, Receive, SyncSend, Notify, Reset, Grant, Call, Reply, Write, Read, DeleteDerived and the ASID kind), stated over the existing labels; labels for the targets that name no object (IRQ lines as `pasIRQAbs`, ASID pools as `pasASIDAbs`, and the seLe4n-only scheduling control); `policyWellformed`: closure under Grant, Control implying the same label, Call/Reply symmetry, and every scheduling-control capability held by a single label (D85). The capability's authority (`capAuth`: rights and the target's kind to authority kinds) | — | — |
| SX53.7 | **`pasRefined` and its preservation.** Every capability in every slot of an object labelled `l`, naming `o`, gives `(l, a, label o)` in the policy for each `a` in its authority; with the derivation tree's parent and child labels (as in seL4's published integrity proof, whose policy gives the label of a capability's parent authority over the object holding the derived one: an edge the policy must hold and SX53.9 puts inside the flow relation, so a secret-to-public derivation is refused for want of the edge while an owner still revokes along the edges it has; for an untyped the edge is needed both ways, since a derivation's deletion answers the parent's `ensureNoChildren`; until then a revoke signals across labels, `docs/THREAT_MODEL.md` §6); with it the visible-caller premises `slotShown`, `derivesAlike` and `asidShown` proved of every reachable state; the edge labels must survive Move, which changes a slot's label and keeps its place in the tree, and the splice on delete, which joins the deleted slot's parent to its children; **shared state that no derivation edge joins**, each a clause or a recorded decision of this row: (a) finality through sibling copies (`SystemState.capIsFinal`), whose answer in seL4's information-flow proof is a configuration in which a capability that crosses labels is never final, an inert CNode holding a copy, stated here as a clause and kept by every delete and revoke; (b) (the frame's sticky write-or-execute mode was a second such channel; `v0.38.35` removed the mode, as seL4 has none); (c) copies of IRQControl, ASIDControl and an interrupt handler's capability held at two labels, excluded as seL4's configuration excludes them; until the row lands these are limits with setup rules (`docs/THREAT_MODEL.md` §6); the IRQ map and the reply and thread-state authority; and the ASID-control clause `asidControlConfined` (stated at SX53.2 part 6: every CNode holding an ASID-control capability is labelled as every ASID pool slot, as l4v's `acap_asid' ASIDControlCap = UNIV` with Control only to self requires), and the page-table clause `tableLabelsFollowRoots` (stated at SX53.3 part 3.3: every table an address space holds carries the address space's label, as l4v's `pas_refined` labels a page table with its VSpace's label; the projection theorems of the table install, the table unmap and the finalising delete take it as a premise, and the table install keeps it given a table and a root of one label, which the clause's capability form, a PageTable or VSpace capability's holder labelled as its target, supplies), each folded into `pasRefined` and preserved by every transition that creates or moves a capability, MakePool and the table install included. An invariant preserved from any state satisfying it (D86): by every transition listed above, by well-formedness (a new capability's authority is a subset of its source's, and its destination is reached by Control or Grant); a frame proof for every other writer | `pasRefined` preserved by every kernel transition | Each preservation theorem in the kernel-guarantee census |
| SX53.8 | **The boot check (D86), over a configured labelling (Odo X14).** The domains, their flow policy and the id ranges each domain owns (SX53.1's ranges, compiled in today for two domains through `PlatformConfig.objIdRanges`) become one boot input the image builder writes from a system description, such as Odo's manifest; the boot hands the initialiser at least one untyped inside each domain's range. A decidable well-formedness check of the policy and of SX53.1's labelling condition, with its soundness theorem, at `bootFromPlatformCheckedStartedFor`, the labelling context supplied to the boot path. Establishing `pasRefined` is the initialiser's obligation, an explicit premise. The labelling must allow an initialiser label that flows to every domain (decided 2026-12-30 with the flow-gate rule of `v0.38.23`): a single initialiser at that label sets each domain's registers (`WriteRegisters`) and fills its CNodes (Copy, Mint), which the rule gates from the caller and the source to the target only; no label is treated as equal to every other | The booted state's policy is well formed, and admits an initialiser label below every domain | The test labelling contexts given a policy that passes |
| SX53.9 | **The link lemma.** The authority policy's well-formedness derived from the N-domain flow policy, and the policy's edges inside the flow relation (`Write`, `Control` and the like toward `securityFlowsTo`, `Read` the reverse) | The policy refines the flow relation | — |
| SX53.10 | **Target hiddenness derived.** For each capability-only arm, its targets' hiddenness derived from `pasRefined`, the policy's link to the flow relation and a hidden caller, so each SX52 theorem's hidden-target premises are discharged (the `capTransferHidden` premises included); for the delete chains, the hidden closure of every slot the zombie loop and the revocation reach, lifting `.tcbSetSpace`, `.cspaceDelete` beyond a leaf and `.cspaceRevoke`; `donationOwnerFlowsToHolder` preserved; and the authority-flow premise the visible-caller theorems (`v0.38.31`) take on each ungated capability-only arm (the target's label flows to the caller's) discharged from `pasRefined` and the link lemma | Each capability-only arm's projection from a hidden caller | — |

**Acceptance:** a retype's object ids come from the untyped (D82) and the object store's capacity is split by label (D83); `pasRefined` is preserved by every kernel transition, from any state satisfying it (D86), and the booted state's policy is well formed; the policy's well-formedness is derived from the N-domain flow policy; every capability-only arm's target hiddenness is a theorem from a hidden caller; no runtime refusal path and no ABI is added; any conflict between `pas_refined` and a seLe4n-only feature is recorded and was brought to the owner.

### SX54 — The dispatch and entry with no projection hypothesis, then the catch-alls (D78, D80, D81)

Moved from SX52.2 and SX52.3 by the owner's ruling on D81 (2026-12-02). It consumes SX52's arm theorems and SX53's derived target hiddenness, so no theorem it states takes a per-syscall hiddenness premise from its caller. The gap it closes, measured at `v0.37.83`, is in SX52's text: `dispatchSyscallChecked_preserves_projection` takes `hInnerProj` and `hYieldProj`, the checked entry's theorems take `hDispatchProj`, `dispatchCapabilityOnly_preserves_projection` takes `hArmProj`, and the four catch-all constructors and their per-core theorems take a whole-state projection hypothesis in place of the operation's step.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX54.1 | **The dispatch and entry without the hypothesis.** `hInnerProj` and `hYieldProj` discharged from SX52 and dropped from `dispatchSyscallChecked_preserves_projection`, `hArmProj` from `dispatchCapabilityOnly_preserves_projection`, and `hDispatchProj` from `syscallEntryChecked_preserves_projection`, `…OnCore`, `…_success_yields_NI_step`, `…_success_perCore_NI` and `syscallEntryUnderLockSet_preserves_projectionOnCore`; each premise that remains is a hiddenness premise of the caller, the arm's targets' hiddenness derived from it by SX53.10. `hReschedProj` discharged the same way for the two priority theorems and `priorityRescheduleOnCore_preserves_projection`. The restart-or-return answer of a delete, a revoke and a space change (SX53.3 part 2, D94) depends only on state the caller's label may observe, discharged with `pasRefined`: whether a leaf's delete finalises reads the slot's derivation-tree siblings, which may be capabilities of another label (`capIsFinal`, `linksMissObject`), and so does the count of units the run spends beneath it; the obligation is that under `pasRefined` and well-formedness no hidden subject holds a copy of a capability inside a subtree the caller may delete with finality, or else that the answer differs only in what the caller's label already observes The premises the per-core theorems take since `v0.38.30` discharged here too: the syscall entry's `yieldLinksLabelled` from its preservation (`v0.38.31`), and the hidden save target and the executing core's hidden resident thread from the visible-caller theorems (`v0.38.31`), so no entry theorem takes them from its caller. | The entry's projection from its step; the restart answer's independence from hidden state | No theorem in the security census takes a projection-equality premise for a named operation's step |
| SX54.2 | **The catch-alls over the operation.** Each of the four constructors and its per-core theorem restated with `st'` the operation's result (`hStep : op … st = .ok (_, st')`), the projection from SX54.1 and the per-core confinement from the operation's semantics, the cross-core wake's remote write included; `endpointCallWithDonation_preserves_lowEquivalent` restated the same way, with a theorem for the reply-with-reversion path beside it. The constructors' whole-state projection hypothesis and the confinement premise retired once derived, and `perCoreConfinementDerived_count` updated | The projection and confinement of each operation | The four statements distinct, so the two exemptions SX50 added to `scripts/theorem_duplicate_exemptions.txt` for this group are removed and the gate passes without them; `niStepCoverage_perCore_injective` kept; the claim-subject ledger's class (a) empty; the module list built |

**Acceptance:** `dispatchSyscallChecked_preserves_projection` and the entry's theorems take no projection hypothesis; no `NonInterferenceStep` constructor and no per-core non-interference theorem for a kernel operation takes a projection-equality hypothesis in place of the operation's step; and `scripts/theorem_duplicate_exemptions.txt` no longer names `nonInterference_perCore_syscallDispatch` or `nonInterference_perCore_endpointReplyWithReversion`.

### SX55 — Lock admission bounds for the ticket lock and RwLock readers (D79)

> **Status (2026-12-26).** SX55.1–SX55.4, the first half of SX55.5 (the two pairing lemmas retired, replaced by the two ordering theorems over each lock's operations; the inventory stays at 31) and SX57 whole landed at `v0.37.205`. The rest of SX55.5 landed at `v0.37.211`: the claim-subject ledger's 32 lock entries (`lockStatementsUnstated`) are gone, each theorem renamed so its name leads with a constant its statement mentions — most under their structure's namespace (`KernelExecution.boundedWait_under_2pl`, `RwLockState.refined_by_queuedRwLock`, `KernelTransitionInstance.serializability_under_2pl`), the rest by the operation or definition they bound (`maxLockSetSize_bounds_ipcLockSets`, `stateLevelLock_written_by_capabilityOps`, `conflictPrecedes_acyclic`). SX55 is complete.

`lockPrimitives` describes `ticketLock_bounded_wait` and `rwLock_bounded_wait_read` as "WCRT ≤ (N-1) × T_cs", but each bounds queue occupancy only: `s.nextTicket ≤ s.serving + numCores` (`Kernel/Concurrency/Locks/TicketLock.lean` 1610) and `readers + waiters + writer ≤ numCores` (`Locks/RwLock.lean` 2346). The inventory's only admission bound is the writer's, under `FairTrace` (`rwLock_writer_liveness` 7595, in steps; `rwLock_writer_admitted_within_cycle_budget` 9128, in cycles; `rwLock_writer_cycle_budget_at_unit_cost` 9183).

Measured at `v0.37.82`:
- **RwLock readers.** The bounds exist but are not inventoried. `rwLock_reader_liveness` (8937) admits a queued reader as a reader within `readerWaitDepth × (maxDelay + 1)` steps. `rwLock_queued_admitted_within_cycle_budget` (9155) is the cycle bound at any mode. Their premises are the writer's: `FairTrace e maxDelay` (4904, a release within `maxDelay` steps of each acquire, for readers and writers), `e.initial = RwLockState.unheld`, the window inside the execution (`h_within`), no withdrawal in it (`RwLockExecution.noCancelIn`, 3034) and, for cycles, `RwLockExecution.BoundedCriticalSection tCs` (2933). `readerWaitDepth ≤ numCores - 1` is `readerWaitDepth_bounded` (7877). Missing: a reader instance of the cycle bound and its unit-cost refinement.
- **Ticket lock.** Nothing to build on: `TicketLock.lean` has a state, `TicketLockOp` (429: `tryAcquire`, `release`, `observeServing`), `applyOp` (497) and `Reachable` (`ticketLock_reachability` 1755), but no execution, no fairness assumption and no admission step. The premises to add mirror the RwLock's: a `TicketLockExecution` (initial state, ops, per-step cost), a `FairTrace` that releases each holder within `maxDelay` steps, an initial `unheld` state, the window inside the execution, and a bounded critical section for cycles. A core holding ticket `t` waits behind `t - serving ≤ numCores - 1` holders (`ticketLock_bounded_wait` with INV-T8, count parity), with no withdrawal to exclude.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX55.1 | The ticket lock's execution and `FairTrace`; a core that captured ticket `t` holds the lock within `(t - serving) × (maxDelay + 1)` steps, at most `(numCores - 1) × (maxDelay + 1)`, and within that many critical sections in cycles, with the unit-cost refinement | Ticket-lock admission in steps and cycles, `≤ (N-1)` critical sections | The suites' executions of the ticket lock carry a declared step cost |
| SX55.2 | The RwLock reader instance of the cycle bound and its unit-cost refinement; the ticket-lock and reader admission theorems added to `lockPrimitives` (six, the writer's three per lock), and `LOCK_THEOREM_COUNT` with it; the two occupancy entries described as what they state (queue occupancy, not a wait time) | The reader cycle bound | `lockPrimitives_count` and the Rust count, their size witnesses and suite assertions |

| SX55.3 | **A real ordering guarantee for each lock (D80).** For the ticket lock and the RwLock, the release operation's trace event is a release store to the lock's location, and the next holder's admitting load reads it, so consecutive critical sections are happens-before ordered; stated over the lock's operations and its trace, not over two arbitrary events at its location. Measured first: what `rust_ticketLock_refines_lean`, `rust_rwLock_refines_lean_honest` and `queuedRwLock_refines_rwLockSpec` already give about the events a release and an admission emit | Consecutive critical sections ordered, per lock | The two ordering theorems join `lockPrimitives` |
| SX55.4 | **Distinct lock instances never alias (D80).** The base assignment of lock locations (`AtomicLocation.servingOf`, `AtomicLocation.rwLockStateOf` and the instances' bases) proven disjoint between distinct instances | Base assignment disjoint | — |
| SX55.5 | **The pairing lemma kept once (D80).** The generic release-acquire pairing kept once in `MemoryModel`; `ticketLock_release_acquire_pairing` and `rwLock_release_acquire_pairing_read` (class (b) in the claim-subject ledger, `genericDefinitionInstances`) retired once SX55.3 lands, with their `lockPrimitives` entries, `LOCK_THEOREM_COUNT`, size witnesses and suite assertions. The ledger's lock-module entries (`lockStatementsUnstated`, 32 at `v0.37.205`, 38 when this row was written: the serializability, deadlock and lock-set theorems whose name's first word is not a lock constant, the two refinement theorems with `rust_` names, `queuedRwLock_*`, `rwLock_reader_liveness`) restated over their lock or renamed | — | The claim-subject ledger's class (b) and `lockStatementsUnstated` empty |

**Acceptance:** each lock's waiter has an inventoried admission bound under `FairTrace`, in steps and in cycles, and no inventory entry describes an occupancy bound as a wait time; each lock's consecutive critical sections are ordered by a theorem over its operations, distinct lock instances provably do not alias, and the claim-subject ledger has no class (b) or lock-module entry.

### SX56 — Listed claims restated over their subject (SX51's class (d))

The claim-subject census's ledger (`SeLe4n/Testing/ClaimSubjectCensus.lean`) holds, at `v0.37.83`, 305 listed theorems of class (d) outside the lock modules:
- **`committedStateSpelledOut`, 116.** A kernel entry's committed state is spelled out in the statement, and no constant names it: the `faultEntryState_*`, `fpAccessEntryState_*`, `unknownSyscallEntryState_*`, `perCoreTimerTickEntryState_*`, `syscallDispatchEntryState_*` and `perCoreRescheduleEntryState_*` families and their `…Committed_eq` theorems (`FaultEntry.lean` 832, 966, 997), `entryTailAt_*` and `settleThenActivate*` (`RunQueueAgreement/RemoteSave.lean` 166, 173; `YieldLinkedNotResident.lean` 169, 177; `CurrentNotResidentElsewhere.lean` 184); `interruptEntryState_*` states the unfolded body of `interruptEntryState` (`PerCoreSchedulerNonInterference.lean` 2052) through the `…At` forms.
- **`otherStatementsUnstated`, 189.** The statement does not mention the operation or function the name gives: the name abbreviates it (`bindTail_lowEquivalent_pair`, `NotificationLendTwoRun.lean` 401), the statement is about a neighbouring definition (`unknownSyscallEntry_sgis_eq_raised`, `FaultEntry.lean` 1015, over `unknownSyscallEntryStep`), or the name gives no constant (`labelingContextValid_*`-style property names, `composedNI_*`). Each entry's `file:line` is in the ledger's census report.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX56.1 | Each kernel entry's committed state given a definition, and the 116 statements restated over it (the proof unchanged by `show`) | — | Those ledger entries removed (stale entries fail) |
| SX56.2 | Each of the 189 restated over its subject, or renamed to name what its statement states; a theorem whose name and statement agree only after an abbreviation is renamed, never pinned | — | The ledger's class (d) outside the lock modules empty; the module list built |

**Acceptance:** `committedStateSpelledOut` and `otherStatementsUnstated` are empty.

### SX57 — The code map's `called` resolution matches Lean's (D77)

`scripts/generate_codebase_map.py` resolves each declaration's references by text (`scripts/lean_declarations.py`). Two of its resolutions are guesses Lean does not make. A dot shorthand (`.of_eq`, `.trans`) is matched to the one declaration of that leaf name under a type the declaration's text mentions, where Lean resolves it by the expected type; and a private name declared in two modules is one `full_name` in `called`, told apart only by a `private` flag on the declaration. The D76 cross-check found four left-deleted theorems on which the map and the liveness gate disagreed: `chainObjectsKept.of_eq` and `bankFrame.of_eq` (the shorthand), `default_getTcb?_none` (the shared private name) and `resolveEffectivePrioDeadline_fst_raisedBy` (an unused `simp` argument since removed). Measured at `v0.37.81`: 7,419 `called` entries come from a dot form the map resolves by text, 5,405 of them where the leaf names more than one declaration; 12 private names are declared in two modules (24 declarations) and named by 176 `called` entries. Consumes SX50.1.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX57.1 | A dot shorthand is resolved by the expected type, or the entry is marked unresolved instead of guessed; a private declaration's `called` entries carry its module, so two private declarations that share a name stay distinct. | none | The map's `called` set compared with the elaborated references of each declaration (the `.ilean` or the environment) over the tree, no entry the elaborator does not make; a planted pair of same-named private theorems and a planted `.of_eq` with two candidates, each resolved as Lean resolves it |

> **Status (2026-12-26).** Landed at `v0.37.205`: the reader resolves only through what is in scope at the reference's line and leaves out what it cannot place; a private target is written `_private.<Module>.0.<name>`; `scripts/check_codebase_map_references.py` (Tier 2, with its `--self-test` fixtures) holds every recorded target to the module's `.ilean`.

**Acceptance:** for every declaration, the code map names what the elaborated term names, and nothing it guessed.

### SX58 — The prose naming deleted theorems rewritten (D75, D76)

Moved out of SX49 (D76), so its scan runs over the deletions as they finally stand. The docstrings and comments that name a theorem SX46, SX48 or SX49 deleted, and SX49.3 did not restore, are rewritten to state what the kept code proves, or retired with the theorem they described. Measured at `v0.37.80`, before the restoration: 272 backticked mentions in 101 files. Consumes SX50.1.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX58.1 | Each mention of a left-deleted theorem rewritten to name the surviving evidence; no comment reworded to satisfy a scanner. | none | A one-off scan of the tree for each left-deleted name, empty; review holds the prose (no gate reads comments) |

**Acceptance:** no comment or docstring names a theorem that no declaration carries.

### SX59 — The largest transport families made generic (D74)

The five largest `<invariant>_of_<agreement>` transport families each restate one fact per invariant: an invariant that reads only what an agreement keeps holds on the agreeing state. This row comes before SX60–SX86 because it lowers their fan-out: each later row that adds or changes an invariant then discharges one reads-only premise under a generic lemma, not one family member per agreement. Measured at `v0.37.75`: `*_of_objectsAgreeOffTaint` 31 members with 37 referrers, `*_of_readViewAgreement` 26 with 102, `*_of_storeAgrees` 24 with 49, `*_of_objectsAgreeOffRunLinks` 30 with 232 (13 modules), and `*_of_ntfnLinksRewritten` 14 with 14. Remeasured at `v0.38.28`, before the work: 46 members with 73 referrers, 19 with 68, 12 with 13, 25 with 216 and 7 with 13, 109 members over 76 invariants. Consumes SX50.1's deletions.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX59.1 | A frame is a relation `R pre post`, and `ReadsOnly R inv` (`SeLe4n/Model/ReadsOnly.lean`) says `inv` holds after every step `R` relates to a state where it held, with `ReadsOnly.mono` (a frame that implies a kept one carries what it keeps). Each family's plain members become `<inv>_readsOnly_<frame>` facts against their frame: `objectStoreAgrees`, `ipcReadViewAgreement`, `ntfnLinksRewritten`, `SystemState.runLinksWritten` (the run-link agreement read forward), `SystemState.objectsAgreeOffTaint`, and `SystemState.taintWritten` (the objects-only taint step). Where an invariant also has a read-view fact, its store and run-link facts are deleted and their referrers go through `ReadsOnly.mono` with `ipcReadViewAgreement.of_getElem_eq` or `.of_objectsAgreeOffRunLinks`. The notification-link facts stay separate: that frame rewrites the run-lead words, which the read view keeps. A member that is not an invariant transport (a view equality or congruence) or whose invariant reads past its frame (an extra scheduler, register, capacity, derivation-tree or store-shape premise) stays, named below. | The reads-only facts; every referrer repointed | SX46.1's gate holds (no member left unreferenced); the module list built |

Result: 62 reads-only facts and 29 named exceptions replace the 109 members, and 18 members are deleted outright. The named exceptions: `asidPoolView_of_objectsAgreeOffTaint`, `budgetEligibleView_of_objectsAgreeOffRunLinks`, `capabilityInvariantBundle_of_objectsAgreeOffTaint`, `cdtCompleteness_of_objectsAgreeOffRunLinks`, `contextMatchesCurrent_of_objectsAgreeOffRunLinks`, `contextStackLinksShrink_of_objectsAgreeOffRunLinks`, `contextStackViewsAgree_of_objectsAgreeOffTaint`, `coreIpcInvariantBundle_of_objectsAgreeOffTaint`, `determineTargetCore_of_objectsAgreeOffRunLinks`, `forall_tcb_of_objectsAgreeOffTaint`, `ipcInvariantFull_of_readViewAgreement`, `ipcSchedulerContractPredicates_of_readViewAgreement`, `ipcSchedulerCouplingInvariantBundle_of_objectsAgreeOffTaint`, `keyInputsEq_of_objectsAgreeOffRunLinks`, `keyInputsEq_of_objectsAgreeOffTaint`, `lookupTcb_map_of_objectsAgreeOffRunLinks`, `projectObjects_of_objectsAgreeOffRunLinks`, `projectState_of_objectsAgreeOffTaint`, `proofLayerInvariantBundle_of_objectsAgreeOffTaint`, `refillsSound_of_objectsAgreeOffTaint`, `rendezvousDequeuedCall_of_objectsAgreeOffRunLinks`, `resolveAsidRoot_of_objectsAgreeOffTaint`, `ringFieldsAgree_of_objectsAgreeOffRunLinks`, `runQueueStage_of_ntfnLinksRewritten`, `schedKeyView_of_objectsAgreeOffRunLinks`, `schedulerInvariantBundle_of_readViewAgreement`, `tlbConsistent_of_objectsAgreeOffTaint`, `tlbEntryConsistent_of_objectsAgreeOffTaint`, `waitRingsConsistent_of_objectsAgreeOffRunLinks`.

**Acceptance:** the five families' members are gone but the named exceptions, and every referrer goes through the generic lemma.

### SX60 — The boot binds the initial threads' scheduling contexts (D37, D73, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX60.1 | seL4-MCS's boot gives the root thread its initial scheduling context, configured and bound (`create_initial_thread`, `configure_sched_context` on `rootserver.sc`). The checked boot bound no thread (`bootSafeTcbCheck` requires `.unbound`, refreshed 2026-12-31). This row makes each initial thread a pair, `InitialThread` (`thread`, `context`; `PlatformBinding.initialContexts` names one context per labeling witness): the start stage (`Platform/Boot/InitialThreads.lean`) configures the context with the boot time slice as budget and period, the whole budget in one refill released at boot (`initialContextOf`, seL4's round-robin `refill_new`), binds it to the thread (`bindInitialContextOnCore`), then starts the thread as before; it refuses the boot when the context is the reserved id, is not a stored scheduling context bound to no thread, or the thread already holds one (`initialContextBindable`, inside `initialThreadAdmitted`). The configuration supplies only the context object, unbound, at an id of the thread's label range; configured objects stay unbound (`bootSafeTcbCheck`). Every deployment names its initial threads' contexts (RPi5 and QEMU virt at id 16 and the untrusted domain's fifth id, both exercisers, the console-kept variants, the three simulation bindings), and each thread holds a capability to its context in the first slot its CNode leaves free (the root task's 20 on the Pi 5, 21 on QEMU virt, 31 in the exerciser; the untrusted thread's 4), which SX81 moves to seL4's `seL4_CapInitThreadSC` (slot 14, the Pi 5's scheduling control today) with boot info. The idle threads are bound in SX60.2. Each binding is a binding pair at equal labels (D37). The same threads run; their budget is charged to the context instead of the legacy slice. A bound root task makes the round-robin charge reachable on every yield, so this row also gives a round-robin context seL4-MCS's charge (`roundRobinCharge`: `commitTime` moves the time charged to the tail, `chargeBudget` folds the tail back when the head is used up, `refill_unblock_check` leaves the context alone), where the model had charged every context as sporadic and so postponed a round-robin thread's yield to its next period. Round robin is read as budget equal to period, which configure is the only writer of and seL4 stores as period 0. | The boot base case `bootFromPlatformCheckedStartedFor_bindingLabelsEqual` restated over the bound boot (each pair's labels equal); `schedContextBindingConsistent` a conjunct of the boot shape, kept by every stage (`schedContextBindingConsistent_of_bindingKept`); the deployments' pairs admitted (`bootFromPlatformCheckedWithIdleThreads_initialThreadAdmitted`) and the start stage a fold (`startInitialThreads_eq_foldl`). | `PlatformBootSuite`: both threads bound to their contexts at the boot slice, and an absent, reserved, mistyped or repeated context refused; QEMU boot at 0 on `virt` and `raspi5b`, the Pi 5 bench image included |
| SX60.2 | seL4-MCS binds each core's idle thread to its own scheduling context (`ksIdleThreadSC`, configured at boot with the boot time slice), and its idle thread is that core's `ksCurThread` when nothing else runs. The model's idle fallback makes the idle thread current (`dispatchIdleOnCore`) with no context, so a core running its idle thread runs a thread without one, the one such thread left after SX61.1. The idle store builds each core's idle context at a reserved id beside the idle threads and binds it, and the tick and charge paths leave the idle context alone as seL4's `chargeBudget` does (`ksCurSC != ksIdleSC`; the idle thread is never schedulable, so no time slice ends). Consumes SX60.1. Done 2027-01-01: the idle contexts sit at `idleSchedContextId c`, just past the idle threads' ids in the reserved window (`isIdleObjId` spans `2 * numCores` ids); the exemption is in `timerTickChargeCurrentOnCore`; the idle store's per-core preservation theorems take that the idle context slot holds no thread (`idleContextSlotThreadFree`), and the boot's binding-label base case takes each idle thread labelled as its idle context. | The idle store's theorems restated with the context stored and bound; `schedContextBindingConsistent` and the release-queue invariants with the idle context's case; the tick's and the charge's preservation over the idle exemption. | QEMU: the running-context check's idle exception deleted, every step at 0 on `virt` and `raspi5b`, within the operation cost budget |

### SX61 — Every thread that runs is given a scheduling context (D24, D73, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX61.1 | The first of three rows that make a thread with no scheduling context unschedulable (D24, "Match in SX11"): a thread whose context SX8.2 returned (`.unbound`) is still scheduled at its legacy priority, where seL4-MCS never runs a thread with no scheduling context. This row changes no kernel code: every QEMU partner thread that runs is bound to a context first, and the suites and fixtures follow in SX64.1, where placement refusing an unbound thread names each one that still runs. Consumes SX60's bound boot. Refreshed 2026-12-31: the QEMU exerciser binds a context to the root task and unbinds it again in about 36 scenarios (98 binds, 74 unbinds), because the root task was unbound; with SX60's bound root every one uses the root's own context and never unbinds it (after SX65 an unbound root never runs again), and the unbind scenarios move to partner threads. Done 2027-01-01: a server or receiver that takes a loan or a donation is a carved thread with no context of its own, run to its receive on a helper context the root task then takes back; a helper thread that yields holds a round-robin context, which a yield leaves runnable (a sporadic context's yield waits for the refill, and a configure keeps a running context's spent head, seL4's `refill_update`). | none | QEMU: the root task never unbound, every partner thread bound, and a running-context probe (`lean_running_context`) failing any step that leaves a thread without a context running, the idle threads excepted until SX60.2; every step at 0 |

### SX62 — seL4's Running state on the scheduler's paths (D73, D74)

Carried from SX53.3 part 2 (2026-12-06): nothing writes `Running` yet, so a thread SX4 resumed stays `.Restart` for life, and a preempted delete therefore reaches its caller through the seam's `.restarts` outcome, decided from the operation's own goal, rather than through seL4's protocol (`Restart` at every invocation's entry, `Running` on its success). Once this row makes `Running` real, check whether `.restarts` should switch to that protocol.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX62.1 | seL4 has no Ready state: `ThreadState_Running` means runnable, queued or current (`enum _thread_state`, `include/object/structures.h`), and seL4's dispatch (`schedule`, `switchToThread`, `src/kernel/thread.c`) writes no thread state. `Running` is written where a thread is woken and by `activateThread`'s `Restart` arm (`setThreadState(ksCurThread, ThreadState_Running)`). This row writes `Running` on the scheduler's side: `activateThreadOnCore`'s `Restart` arm, the wake and idle-enqueue paths, and the lifecycle suspend and resume, and retires `.Ready`. The dispatch and preemption write nothing, so their frames are untouched (D74). | The thread-state flag invariant (`threadInactiveFlagConsistent`) carried over every writer this row changes; the per-core current-thread theorems over the new state. | `smp_4core_scheduler.expected`; every dispatching path's heap pin re-run |

### SX63 — seL4's Running and Blocked states on the IPC paths (D73, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX63.1 | The IPC block, wake, cancellation and fault-suspend writers write seL4's states: `BlockedOnSend` (a Call's caller too: seL4 has no `BlockedCall`), `BlockedOnReceive`, `BlockedOnReply`, `BlockedOnNotification`, and `Running` at each wake (`sendIPC`, `receiveIPC`, `sendSignal`, `doReplyTransfer`). `threadStateConsistent` becomes an invariant, `syncThreadStates` retires, and the `docs/REGISTERED_DEBT.md` table A row "The scheduler's dispatch and the IPC rendezvous do not write `TCB.threadState`" closes. Consumes SX62.1. | `threadStateConsistent` over every IPC writer, with the `storeTcbIpcState` family restated. | `smp_4core_scheduler.expected`, `main_trace_smoke.expected` |

### SX64 — Placement refuses a thread with no scheduling context (D24, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX64.1 | The run queue admits no unbound thread: `enqueueRunnableOnCore`, `wakeThread` and `ensureRunnable` with its IPC callers place only a thread with a scheduling context, and every suite and fixture thread that runs (`main_trace_smoke`, `smp_4core_scheduler`, `smp_ipc_4core`) is bound to a context first. Consumes SX61.1. | The placement theorems over the new rule, with their compiled forms' `_eq`. | QEMU: a step for an unbound thread never placed, at 0 |

### SX65 — Selection runs no thread with no scheduling context (D24, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX65.1 | `hasSufficientBudget` answers false for `.unbound`, `chooseThread` selects no unbound thread, and the legacy-slice path (`timerTickBudgetOnCore`'s unbound arm) retires. Consumes SX64.1. | The selection theorems over the new run rule, with their compiled forms' `_eq`. | QEMU: a step for an unbound thread never running, at 0 |

### SX66 — The invoke phase of NBSendRecv and NBSendWait (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX66.1 | seL4 runs `handleInvocation(isCall = false, isBlocking = false, canDonate = true, firstPhase = true, dest)` and then `handleRecv`: `dest` is x8 for NBSendRecv and x6 for NBSendWait, and NBSendRecv's receive blocks. A lookup fault is dropped and an error discarded, and the receive still runs; only preemption skips it. The first phase refuses (dropped) a thread, CNode, scheduling-control or scheduling-context capability (`decodeInvocation`'s `firstPhase` arms), and seLe4n's audit-trail capability with them; every other type is the send's decode (`compoundSendPhase`, `Architecture/SyscallSelect.lean`). Its send passes `canDonate`: a send that meets a receiver with no scheduling context gives it the sender's (`sendIPC`, `endpoint.c`), with the authority Call's donation needs, stranding no refill; the sender may stay `Running` with no context, which SX64.1 and SX65.1 keep off every queue until a bind or a donation gives it one. The seam runs the first phase (`firstPhaseEntryChecked`) and then the receive on the state it leaves; a dropped refusal is recorded as a plain send's would be and leaks nothing through the receive. Refreshed 2026-12-31; consumes SX65.1. | Every family over `syscallEntryChecked` takes the two-phase case: the compiled entry (`RefusalCarryingEntry`, `syscallEntryRoutedK`, which runs the routed dispatch twice), the seam and its refusal record, `FineLockFlow`, `SyscallLockBracket` (both phases' sets), the per-entry stage lemmas and `FaultEntry`; the donation's preservation theorems as Call's. | `smp_ipc_4core.expected`; QEMU: each of the two with a send-phase fault, an error, a success and a donation, and its receive half, at 0; Call and ReplyRecv cost measured before and after |

### SX67 — The invoke phase of ReplyRecv on any other capability (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX67.1 | ReplyRecv's invoke phase on `dest` (x6) whenever the fused reply-receive does not run it whole (`replyRecvFused`: `x0` an endpoint and `x6` a reply capability): on any other capability it is SX66.1's first phase, and then the receive, whose reply lookup faults as `lookupReply` does (consumes SX66.1). Refreshed 2026-12-31: a ReplyRecv whose `x0` names a notification dropped the reply in `x6` silently (the wait arm reads no `x6`); seL4 replies, then waits, and this row runs that reply as the first phase. For a reply capability with `x0` an endpoint, the receive on the post-reply state is SX36.1's (D63). | The same families as SX66.1 take ReplyRecv's two-phase case. | QEMU: ReplyRecv on a non-reply capability with a send-phase fault, an error and a success, and ReplyRecv replying and then waiting on a notification, at 0 |

### SX68 — The MCS TCB calls (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX68.1 | A TCB timeout-handler slot, and `SetTimeoutEndpoint` (extra capability 0). | The slot invariants. | `sele4n-abi` `args/tcb.rs` |
| SX68.2 | `SetSchedParams`: the authority, scheduling context and fault endpoint as extra capabilities; MCP and priority as words. | The MCP authority and binding theorems. | the same |

**Acceptance:** `set-sched-params`.

- **SX68.1, `v0.38.14` (LANDED):** the timeout-handler slot is the TCB's fifth space slot (`TCB.timeoutHandlerSlot`, slot 4), and `TCB_SetTimeoutEndpoint` (invocation label 9, `OperationId.tcbSetTimeoutEndpoint`) copies its extra capability there with the fault handler's rights and validity check (`faultHandlerSourceAdmitted`: an empty slot, or an endpoint capability with send and a grant right; else `invalidCapability 1`; no extra capability is `truncatedMessage`). Delete, revoke, the derivation tree, the zombie walk and the information-flow rules cover slot 4 exactly as slot 3. **The handler is stored, not used:** no timeout fault is sent until SX69.1, and the conformance table records the row as a deviation owned by SX69.1.

### SX69 — Timeout faults (D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX69.1 | A running thread's budget overrun raises `seL4_Fault_Timeout` (MCS tag 5, with the context's badge and consumed time) only when its context is not round-robin and its timeout handler is valid, as seL4's `endTimeslice` (`can_timeout_fault && !isRoundRobin(sc) && validTimeoutHandler(thread)`, `src/kernel/thread.c`); otherwise the round-robin append or the postpone runs. The fault is the only change: the budget-expiry pass that timed out a blocked IPC was removed at `v0.37.219`, and the `ipcTimeout` error code (42) stays in the ABI. Consumes SX68.1's slot. | The budget and CBS theorems; `faultLabel_ne_timeout` retires into the timeout fault's label theorem. | `fault_handling_4core.expected`; `smp_4core_scheduler.expected` |

| SX69.2 | `doReplyTransfer`'s re-fault branch (`src/kernel/thread.c`) on the Reply arm: a reply to a thread whose context's refill is not ready raises a timeout fault from inside the reply when the thread has a valid timeout handler and the answered fault was not a timeout, as seL4 does; check first what seL4's SMP code does for an answered thread homed on another core, and design the lock set from that. The fault suite drives the Reply re-fault through the compiled arm; it has not yet run on a booted image, and SX69.3's QEMU scenario adds it. | The context is on a release queue whenever the branch would fire (no refill stranded); the reply arm's lock set and preservation with the nested fault delivery. | the fault suite's re-fault cases; the archive lane at zero allocations on the existing reply trips |
| SX69.3 | The same tail on the reply-receive arms: seL4's `handleReplyRecv` runs `doReplyTransfer`, tail included, before `receiveIPC`, so the tail sits between the caller's answer and the receive leg, in one shared step the composites take. Until it lands a ReplyRecv answer waits for the refill (the conformance row's deviation). A ReplyRecv answer to a thread with no budget leaves it off the run queue, as seL4's postpone. Depends on SX69.2. | The reply-receive arms' lock sets, write ledger and every preservation family with the nested fault delivery. | a QEMU scenario showing both re-faults (Reply and ReplyRecv) and the ReplyRecv answer with no budget staying off the run queue |

**Acceptance:** `timeout-fault-delivered`, `round-robin-overrun-not-faulted`,
`blocked-call-not-timed-out`.

- **SX69.1 (LANDED):** the tick that uses up a running thread's context raises
  the timeout fault (`timerTickTimeoutOnCore`, `timeoutFaultDueOnCore`), never
  donates, and queues the used-up context for its refill at the tick rather
  than at the reply, which no program can observe (the conformance row says
  why).  QEMU: `timeout-fault-delivered`, `timeout-no-donation-yield-to`,
  `timeout-refill-while-held-*`, `timeout-configure-queued-context`,
  `timeout-round-robin-overrun-not-faulted-*`, `blocked-call-not-timed-out`,
  all at zero allocations.  The re-fault branch is SX69.2 (Reply) and SX69.3 (ReplyRecv).

### SX70 — CNode Delete, Revoke and Mutate (D16, D17, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX70.1 | Delete and Revoke address their target by index and depth (`lookupTargetSlot`). | The two arms' decode and preservation. | `args/cspace.rs` |
| SX70.2 | Mutate: a Move with `updateCapData` preserving. A null result is IllegalOperation. The model's `cspaceMutate`, an in-place rewrite of rights and badge, retires in the same cut. | `cspaceMove`'s CDT, link and occupancy theorems over a rewritten capability. | the same |

**Acceptance:**
- `cnode-delete-index-depth` and `cnode-revoke-index-depth`.
- `cnode-mutate-guard` and `cnode-mutate-badged-refused`.

### SX71 — CNode Rotate (D16, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX71.1 | Rotate, per `cnode.c:231`. | The CDT, `cdtLinksAgree` and `CapTreeShape` preservation for two moves; the footprint (3 slots, 2 roots). | `args/cspace.rs` |

**Acceptance:** `cnode-rotate` and `cnode-rotate-pivot-is-source-refused`.

### SX72 — CNode CancelBadgedSends (D16, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX72.1 | CancelBadgedSends: all four endpoint rights; the senders with the badge are removed, and each is set to Restart and woken unless it carries a fault, which leaves it `Inactive` (MCS `removeAndRestartBadgedThread` and `restart_thread_if_no_fault`, `endpoint.c:403` and `:476`; the model's cancel-all arm already does this, `storeEndpointWaiterFaulted`); badge 0 does nothing (`endpoint.c:489`). | Endpoint queue well-formedness; run-queue insertion; non-interference for the arm. | `smp_ipc_4core.expected` |

**Acceptance:** `cnode-cancel-badged-sends`: only the matching senders
restart, and a matching sender carrying a fault is left `Inactive`.

### SX73 — seL4's error codes in the label (D1, D74)

This row needs F1 to hold. SX3, SX4, SX7 and SX69 made it hold.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX73.1 | `KernelError.sel4Error`, total (D1). The error frame's label is the seL4 code. `errorLabelBase` retires. | `receivePhase_noErrorFrame`: no receive-phase syscall returns an error frame. `sendInvocation_noErrorFrame`. The label round trip over seL4 codes with the payload. The `faultLabel_lt_errorLabelBase` family retires into these. | `abi_layout.expected` (`errorLabelBase` out); `syscall_return_abi.expected`; the `sele4n-types` error table; `test_rust_conformance.sh` |

**Acceptance:** every error scenario re-pinned to seL4's codes; a fault
handler's receive reads fault tags only.

### SX74 — seL4's remaining invocations: TCB registers (D23, D74)

SX8.1's conformance table marks every seL4 invocation label seLe4n does not
implement as absent; the ones no earlier row owns are SX74–SX80's, one group per row (D74). Each
invocation is implemented as seL4-MCS's decode and perform (aarch64, the default build) with
its specification, a proven-equal fast form, the flow gate before anything
observable, its NI and invariant obligations, an exact SMP lock set and zero
allocation per entry. `ARM_SMC_Call` stays absent, as in seL4's default build
(`CONFIG_ALLOW_SMC_CALLS` off).

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX74.1 | TCB `ReadRegisters`, `WriteRegisters` and `CopyRegisters` (`tcb.c`, the suspend and resume flags and the arch register order). Odo X13 waits on `WriteRegisters`: without it Odo's initialiser builds a program it cannot start. | Each invocation's preservation obligations (`ipcInvariantFull`, the scheduler bundle, the records and mapping stages, saved registers, slot confinement, cross-core NI) and its fast form's `_eq`. | the conformance suite; QEMU: each invocation's success and first refusal at 0 |

### SX75 — seL4's remaining invocations: TCB configuration (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX75.1 | TCB `Configure`, `SetTLSBase` and `SetFlags` (`UnbindNotification` is implemented already). | As SX74.1. | As SX74.1 |

### SX76 — seL4's remaining invocations: domains (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX76.1 | `DomainSet_Set` and the domain schedule invocations `DomainSet_ScheduleConfigure` and `DomainSet_ScheduleSetStart` (`DomainScheduleConfigure`, `DomainScheduleSetStart` in 17.0.0's `object-api.xml`; `src/object/domain.c`). | As SX74.1. | As SX74.1 |

### SX77 — seL4's remaining invocations: cache maintenance and GetAddress (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX77.1 | `ARM_VSpace_Clean_Data`, `Invalidate_Data` and `CleanInvalidate_Data` (`Unify_Instruction` is implemented already), and the page's `Clean_Data`, `Invalidate_Data`, `CleanInvalidate_Data`, `Unify_Instruction` and `GetAddress`. Odo X16 waits on the page's `Clean_Data` (a guest starts with its MMU off and reads past the cache), and Odo X18's SD card and USB drivers can use `Clean_Data` with `Invalidate_Data` until uncached RAM lands. Landed at `v0.38.12`: the unit `SeLe4n/Kernel/Architecture/CacheFlush/` (`vspaceFlush`, `pageFlush`, `CacheFlushStep`; seL4's check order and errors, no capability right, `Invalidate_Data` refused on a mapping that is not read-write and performed as clean and invalidate, the reasons in its `Spec`), `GetAddress` in `PageGetAddress/Spec.lean` (`pageGetAddressOnCore`, the base in x2), the ledger's tags 8 and 9 with their HAL operations, one write each (`WritesStage.cacheFlushStep`), and the old right-gated `(asid, vaddr)` unify retired. | As SX74.1. | As SX74.1 |
| SX77.2 | **Describe an untyped, and tell an empty slot from a full one (Odo X17; a seLe4n extension, as seL4 says an untyped's address and size only once, in its boot information).** `Untyped_Describe` (operation 63, label 91, no right) answers the invoked untyped's physical start, its size in bytes, whether it is a device untyped, and the invoked capability's free index (so its holder sees how much was carved); `CNode_SlotOccupied` (operation 64, label 92, the read right) answers whether a slot of the invoked CNode holds a capability. Both change only the caller's reply registers and read only the invoked capability's own object, so each answers its holder only about what it holds. Each is refused `flowDenied` on every call unless the object's label flows to the caller's, the slot query after its slot word decodes (seL4 checks the length first). Odo's VM manager rebuilds its records with them after a restart. **Landed `v0.38.25`.** | Each writes only the caller's reply registers; non-interference by the invoked object's label gate; the compiled arms allocate nothing | the conformance suite marks both as extensions; QEMU: each answer, the past-the-end slot and the short message, heap at 0 |

### SX78 — Done in SX53.2

`ARM_ASIDControl_MakePool` and `ARM_ASIDPool_Assign` landed with the ASID pools (SX53.2, `v0.37.105`).

### SX79 — seL4's remaining invocations: IRQ triggers (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX79.1 | `ARM_IRQ_IssueIRQHandlerTrigger` and, in the SMP build, `ARM_IRQ_IssueIRQHandlerTriggerCore`. | As SX74.1. | As SX74.1 |

### SX80 — seL4's remaining invocations: the retype's arguments (D23, D74)

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX80.1 | `Untyped_Retype` drops the extra `childId` word to seL4's six-word argument list (**done at `v0.37.97` by SX53.1 part 1**, the ids drawn from the untyped's id range, D87), the child placed at the untyped's free index as seL4 places it (label 1's argument list). With SX74–SX79, every absent conformance-table row of labels 2–5, 16, 17, 30–32, 39–41 and 48–56 of SX8.1's table is implemented, its decode, arity, return shape and errors checked by the suite. | The retype's decode round trip without `childId`, and the obligations of SX74.1 over the placement. | the conformance suite (every row implemented but `ARM_SMC_Call`); `abi_layout.expected` for the retype's arguments; QEMU: the retype steps re-encoded, at 0 |

**Acceptance:** the conformance table has no absent row but `ARM_SMC_Call`;
every new path measured at 0.

### SX81 — seL4's boot information frame (BootInfo)

The root task starts today with zeroed registers and nothing to read: its slot
numbers are compile-time constants shared by the deployments, the exercisers
and Odo, and an untyped's address and size are learned only by trying retypes.
seL4 starts its initial thread with x0 the address of `seL4_BootInfo`. The
owner's card of 2026-12-31 puts SX81–SX84 ahead of the kernel-wide
core-count change, which then adds its offline cores to this frame; none of
SX81–SX84 consumes an open row of SX69–SX80.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX81.1 | seL4's initial slots 0–15 (`seL4_NumInitialCaps`): IRQ control, ASID control and the boot ASID pool move to slots 4–6, the IPC buffer frame to 10, the BootInfo frame's capability to 9; slots seL4 leaves null are null; every other boot capability goes in a region after 15, and the root CNode's radix grows until the empty region is not empty | The boot's slot theorems restated at the new slots | Every deployment, boot suite, fixture and exerciser constant moved; Odo moves when it takes the pin |
| SX81.2 | The frame: one more page of the root server reservation, a read-only, never-executable frame mapped one page above the IPC buffer, filled once at boot from the boot state (header, `empty`, `untyped` and its descriptors, `schedcontrol`, `userImagePaging`, `ipcBuffer`), x0 its address | Decoding the page gives a record each of whose fields equals the boot state's; the regions are disjoint, above 15 and hold what they say; no kernel entry writes the frame | The exerciser reads every field from x0 and checks it against the kernel's behaviour, and its slot constants are deleted; `sele4n-sys` gains the layout, held to a Lean-generated fixture |

### SX82 — The root task from an ELF image

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX82.1 | The build packs a separately built ELF beside the kernel image (the Pi firmware loads it as a second file, QEMU with `-device loader`); the boot parses its program headers with a bounded parser, maps each loadable segment as frames by its ELF flags, refusing a writable-and-executable segment (boot policy: since `v0.38.35` Page_Map refuses none), gives the root task their capabilities (`userImageFrames`), sets the entry point and stack, and makes the thread runnable on the boot core. Kernel and program are linked separately | The parser total and bounded, every refused header named; segments inside the image and the user window, disjoint from the reservation and every untyped; no segment writable and executable | A malformed-image suite (overlapping, writable-and-executable, out-of-window and truncated segments refused); the boot map and image fixtures |

### SX83 — seL4's debug print in debug builds

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX83.1 | `seL4_DebugPutChar` on the debug build's console; the release build has no such call (its number answers as seL4's release kernel answers it) | The call writes only the console's state; the release dispatch has no arm for it | The release image's symbol check refuses the call's code |

### SX84 — A test root task

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX84.1 | A small Rust root task on `sele4n-sys`, built separately and loaded by SX82: it runs the Tier-4 gates that report NOT RUN for want of a user program, and measures each operation from user to user for WS-PF PF1's budgets | none | The NOT RUN gates run on `raspi5b` and `virt`; PF1's budgets gain entry and exit |

### SX85 — The lock-set ceiling set to the kernel's largest footprint

The owner's request (2026-11-25): "Remember to reduce the max lock set from 32
to what the max is after all the changes."  The row runs after every
other WS-SX change has landed, so the footprints it measures are final, and
before the closure (SX86). It runs after the first user program
(SX81–SX84), whose debug call it measures with the rest.

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX85.1 | **`Concurrency.maxLockSetSize` lowered from 32** (`SeLe4n/Kernel/Concurrency/Locks/LockSet.lean`) to the largest lock-set footprint the kernel can request with every WS-SX change in place. The value is derived from the code's static size theorems, not estimated: the `_size_le_maxLockSetSize` family (the per-operation lock-set bounds in the IPC, scheduler, CBS, timer and choose-thread footprints) and the CSpace walk's refusal (`declaredLockSetForCSpaceWalk_some_size_le`, the walk refusing a footprint past the ceiling). The largest of them is the new value. `retypeFanOutLimit` is defined from the ceiling (`maxLockSetSize - retypeBaseLocks`), so the row states what the retype fan-out becomes and checks it against the configured fan-out limit (`retypeFanOutLimit`, 26), not seL4's default `CONFIG_RETYPE_FAN_OUT_LIMIT` of 256, which the ceiling already refuses. The widest footprint is already `.replyRecv` at 32 (`maxLockSetSize`'s docstring), and SX66 and SX67's two-phase footprints may widen it, so the ceiling may not drop; it never rises past what the size theorems bound, and the row then records that 32, or the new largest, is the kernel's largest footprint (D74). | Every bound in the family and every consumer of `boundedWait_under_2pl` (`Locks/Deadlock.lean`) and the WCRT results re-proved at the new value. | A Tier 3 anchor pins `maxLockSetSize`'s value; the existing footprint anchors re-read at it |

**Acceptance:**
- `maxLockSetSize` equals the largest footprint the size theorems bound, and every bound and bounded-wait consumer is proved at that value.

### SX86 — Closure

| Sub-task | Change | Proofs | Gates and fixtures |
|---|---|---|---|
| SX86.1 | WS-CV's CV1.2, folded into WS-SX (maintainer's decision; WS-CV closes alongside WS-SX, at the minor version WS-SX closes with): the information-flow surface (`ObservableState.machineRegs`, the per-core fragments, `lowEquivalentSliceOnCoreCheckWithRegs`) moves to lawful equality, and `RegisterFile.beq_iff_eq'` / `beq_self` / `beq_symm` / `beq_trans` (`SeLe4n/Machine.lean:528-539`) retire with their last consumer. At `v0.37.75` that is 45 citing sites in 12 files besides the definitions in `Machine.lean` (51 when the row was written), and `beq_iff_eq'` is already `beq_iff_eq`: `RegisterFile`'s `BEq` is lawful, so the row is a mechanical rewrite (D74); the build enumerates the sites when the lemmas are deleted. The spec's information-flow equality passages and the evidence-index rows of the re-proved unwinding relations change in the same row. **Zero allocation**: proofs and the test-side `…CheckWithRegs` comparison only, no compiled entry. | The `machineRegs` unwinding relations re-proved on lawful equality; every `beq_*` citing site rewritten to `beq_iff_eq` / decidable equality before the lemmas are deleted. | Tier 3 anchor `machineRegs_beq_self` retires |
| SX86.2 | `docs/CLAIM_EVIDENCE_INDEX.md` gets a row per seL4 behaviour this plan follows. The spec's syscall-boundary section is rewritten to the seL4 ABI. The workstream is closed in `docs/REGISTERED_DEBT.md` and `docs/agent_guide/WORKSTREAM_CONTEXT.md`, and this plan moves to `docs/dev_history/planning/`. **Full documentation sweep against the final tree:** the spec, every GitBook chapter on the syscall ABI and CSpace, README metrics, `docs/DEVELOPMENT.md`, `docs/CLAIM_EVIDENCE_INDEX.md`, the `docs/REGISTERED_DEBT.md` index row, and `docs/agent_guide/WORKSTREAM_CONTEXT.md`, whose WS-SX section moves to `docs/dev_history/planning/CLOSED_WORKSTREAM_CONTEXT.md`. **Refresh every not-yet-started plan** against WS-SX's final tree: the remaining WS-UC rows UC6–UC12, `CONTEXT_BY_VALUE_PLAN.md`, `HIERARCHICAL_CBS_PLAN.md`, `LOCK_STATE_SEPARATION_PLAN.md`, and every other plan under `docs/planning/` — file:line citations, names, rows the new ABI makes obsolete or newly needs, and the decisions it affects. If the refresh is too large for SX86, it is the very next PR, landed before any next-row code. **WS-CV's closure (its CV5.2), in the same row** (consumes SX86.1): the `v0.36.47` register-file debt row is deleted from `docs/REGISTERED_DEBT.md`; the WS-CV section of `docs/agent_guide/WORKSTREAM_CONTEXT.md` moves to `docs/dev_history/planning/CLOSED_WORKSTREAM_CONTEXT.md`; `CONTEXT_BY_VALUE_PLAN.md` moves to `docs/dev_history/planning/`, every live link to it (a search for `CONTEXT_BY_VALUE_PLAN` outside `docs/dev_history/`) repointed to cite it by workstream ID; and `HIERARCHICAL_CBS_PLAN.md` is re-checked against it, which the plan refresh above covers. | none | `check_claim_evidence_citations.py` |

## 5. Estimate

| Row | Sessions |
|---|---|
| SX53 | 6–9 (measured at SX52 part 3, D81: 14 capability-creating transitions with a preservation proof each, a frame proof for every other writer, the boot check with a labelling context on the boot path), plus 5 for SX53.3's three parts and SX53.4's two (D90) |
| SX54 | 2–3 (moved from SX52.2 and SX52.3, D81) |
| SX55 | 2.5–3.5 (measured, D79), plus 2–3 for D80's ordering, disjointness and the lock ledger |
| SX56 | 3–4 (measured at SX51: 305 statements, by `show` or rename, D80) |
| SX57 | 0.5–1 (measured, D77) |
| SX58 | 1–1.5 (moved out of SX49, D76) |
| SX59 | 2.5–3 (measured, D74) |
| SX60 | 2.5–3.5 (measured, D74) |
| SX61 | 5–6 (measured, D74; refreshed 2026-12-31: the exerciser's root-task binds) |
| SX62 | 2.5–3 (measured, D74) |
| SX63 | 2.5–3 (measured, D74) |
| SX64 | about 3 (measured, D74) |
| SX65 | 2.5–3 (measured, D74) |
| SX66 | 4.5–5.5 (measured, D74; refreshed 2026-12-31: the first-phase refusals and the donating send) |
| SX67 | 2.5–3.5 (measured, D74; refreshed 2026-12-31: the reply before a notification wait) |
| SX68 | about 3 (measured, D74) |
| SX69 | 2.5–3 (measured, D74) |
| SX70 | 2–2.5 (measured, D74) |
| SX71 | 1.5–2 (measured, D74) |
| SX72 | about 3 (measured, D74) |
| SX73 | 1.5–2.5 (measured, D74) |
| SX74 | 3 (measured, D74) |
| SX75 | 2 (measured, D74) |
| SX76 | 2.5 (measured, D74) |
| SX77 | 2.5 (measured, D74) |
| SX79 | 2 (measured, D74) |
| SX80 | 3 (measured, D74) |
| SX81–SX84 | measured at each row's start |
| SX85 | 1–1.5 (measured, D74, as SX81) |
| SX86 | 2–2.5 (measured, D74, as SX82) |

The SX60–SX80, SX85 and SX86 figures are measured at `v0.37.74` (D74) at these rates, fitted
to SX41–SX44's own commits: QEMU steps 0.4 sessions per 10 new and 0.1 per 10
re-encoded; re-proved dependent theorems 1.1 per 100; new theorems 2 per 100; a
compiled allocation-free form with its `@[csimp]` and heap pin 0.5 each; a new
state field with its own invariant family 1.5–2; a new invocation about 1.2–1.5
when it writes state and about 0.4 when it does not. SX46's figure is the
deletion of about 4,400 theorems in some 390 modules by script with each
module rebuilt (1.5–2), the copies' referrers repointed (0.5) and the gate
(1–1.5); SX47–SX50's are measured at `v0.37.78` (D75) from the gate's sets, the deletions at SX46's rate and SX50's repointing at about 0.1 sessions per 100 use sites, a rename between equal types; SX59's is about 430 referrers repointed at the re-proof rate, with
the reads-only proofs as new theorems.

The figures are those measured when each row was planned; each is re-measured
at its row's start.

## 6. Asides recorded at planning

- `tcbSetAffinity` has no seL4-MCS counterpart: a thread's core follows its
  scheduling context's `SchedControl` core. SX7.1 gives it a model-only label.
  Retiring it is the owner's call, and it is not registered as debt.
- The `partialResolution` row of `docs/REGISTERED_DEBT.md` table C is
  unaffected. IPC keeps seL4's drop-on-failure, and invocations fault, as seL4
  does.
