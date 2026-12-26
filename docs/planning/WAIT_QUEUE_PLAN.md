# WS-WQ — Wait queues in seL4 MCS's shape

The endpoint and notification wait queues become seL4 MCS's: one queue per
object, waiters in priority order with first-come order within a priority
(`tcbAppend`, `include/object/tcb.h`; `reorderEP` / `reorderNTFN` on a
priority change), linked through one pair of thread links that the run queue
shares (`#define tcbEPNext tcbSchedNext`, `include/object/structures.h`). Two
seLe4n departures stay, each closing a gap in seL4: the queue is a **ring**, so
the object stores one word (the first waiter; the last is its predecessor), and
the insert walks only the **first waiter of each priority run**, so its step
count is bounded by the number of priorities (256), a kernel constant, where
seL4's walk is as long as the queue. The maintainer's choices (2026-12-24) are
the one-word queue, the shared link pair, priority order with first-come ties,
and a per-level bounded-wait theorem.

The design and its feasibility prototype (`insert_spec`, `remove_spec`,
`walk_spec`, `leaders_length_le`: 900 lines, 2.6 s) are in the project notes
`audit/queues/design.md` and `audit/queues/proto/`.

## 1. The tree today (measured at `v0.37.190`, Lean 4.37.1)

| Surface | Where | Size |
|---------|-------|------|
| Endpoint queue words | `Endpoint.sendHeadCode`/`sendTailCode`/`recvHeadCode`/`recvTailCode`, `Model/Object/Types.lean:2028` | 4 words; 138 files, 3,356 references |
| Endpoint thread links | `TCB.queuePrevCode`, `queuePPrevTag`, `queuePPrevThread`, `queueNextCode`, `Types.lean:56–65, 323` | 4 fields; `queuePPrev` 89 files / 1,012 refs, `queuePrev` 90 / 931, `queueNext` 133 / 2,329 |
| Notification queue words | `Notification.waitHeadCode`/`waitTailCode`, `Types.lean:2225` | 2 words; 66 files, 501 refs |
| Notification thread links | `TCB.ntfnPrevCode`/`ntfnNextCode`, `Types.lean:245–248` | 2 fields; 44 files, 666 refs |
| Run-queue thread links | `TCB.runPrevCode`/`runNextCode`, `Types.lean:264–266` | 2 fields; 15 files, 127 refs |
| Dual-queue operations | `Kernel/IPC/DualQueue/*.lean` | 8,340 lines |
| Queue invariants | `dualQueueSystemInvariant`, `tcbQueueLinkIntegrity`, `tcbQueueChainAcyclic`, `queueNextBlockingConsistent`, `endpointQueueNoDup` (`IPC/Invariant/Defs.lean`); `notificationWaiterConsistent` (`Defs.lean:1423`) | 41 files read the endpoint family, 34 the notification one |
| Order | first-come everywhere; `Endpoint.lean` cites the non-MCS `tcbEPAppend` | — |
| Priority change of a blocked thread | `setPriorityPerform` (`SchedContext/PriorityManagementPerCore.lean:366`) never touches a wait queue | — |

Every endpoint invariant above is pointwise (each link agrees with its
neighbour) plus reachability; none states that one of the two queues is empty,
which rendezvous makes true and nothing proves.

## 2. The target

- **Queue word.** `Endpoint` holds one word: the first waiter's id, with the
  direction (senders or receivers) in its top bits; 0 is an idle endpoint.
  `Notification` holds the first waiter's id in its queue word beside its
  existing state and badge words. The last waiter is the first one's
  predecessor.
- **Thread links.** One pair, `waitPrevCode`/`waitNextCode`, for whichever
  queue the thread is on: an endpoint's, a notification's, or its core's run
  queue. The thread's state says which. A second pair,
  `runLeadPrevCode`/`runLeadNextCode`, links the first waiter of each priority
  run, and is meaningful only on those. `queuePrev*`, `queuePPrev*`,
  `queueNext*`, `ntfnPrev*`, `ntfnNext*` and `runPrev*`/`runNext*` go:
  ten link words become four, and packing each pair into one word (WQ3.3) makes them two.
- **Invariant.** For every queue owner, there is a list `q` of exactly the
  threads its state names as waiting on it, and `Inv`: no repeats, the word
  names `q`'s head, `Ring next prev q`, `q` sorted by priority, and
  `Ring leadNext leadPrev (leaders q)`. It replaces the five endpoint
  predicates, `notificationWaiterConsistent`'s link clauses and
  `queueNextBlockingMatch`.
- **Operations.** Enqueue (`insert`: the leader walk, then one splice),
  dequeue from anywhere (`remove`: constant time, for cancel, timeout,
  suspend, finalise and the rendezvous pop), and re-prioritise (`remove`, then
  `insert`) wherever a waiter's priority changes.
- **Bounded wait.** A waiter at priority `p` is dequeued after at most the
  waiters ahead of it at enqueue time plus the higher-priority arrivals
  meanwhile; stated over the queue, with the arrival count as the hypothesis,
  which a caller discharges from budgets as `WCRT.lean`'s `hBandProgress` does.

## 3. Rows

Each PR is large but reviewable; full tiers run once per PR, on its final tree.

| Row | Work | Done when |
|-----|------|-----------|
| WQ1.1 (landed `v0.37.194`) | The ring library: `Chain`, `Ring`, rotation, splice and frame lemmas, `leaders`, the leader walk and its 256-step bound, `insert_spec`, `remove_spec`, the bounded-wait theorem; stated over link-reading functions so the object store's links instantiate them | the module builds; no `sorry` |
| WQ1.2 (landed `v0.37.194`) | Notifications on the ring: queue word only (tail derived), `waitPrev`/`waitNext` (renamed from `ntfnPrev`/`ntfnNext`) and the leader pair; wait inserts by priority, signal pops the head, cancel/finalise/timeout remove; `setPriority` on a notification-blocked thread re-inserts it (`reorderNTFN`) | `notificationWaiterConsistent` restated as `Inv`; every preservation theorem it fed re-proved; the in-place compiled forms joined by `@[csimp]`; heap and no-allocation gates unchanged or lower |
| WQ2.1 (landed `v0.37.199`) | Endpoints on the same pair: one word with direction bits; send/call/receive insert by priority, rendezvous pops, cancel removes; `reorderEP` | the dual queue, `IntrusiveQueue`, `queuePrev*`/`queuePPrev*`/`queueNext*` and the five endpoint predicates deleted; endpoint bounded-wait corollary |
| WQ3.1 | The ready queues become rings over the run links: the core's ready table keeps one head word per bucket (the last thread is the head's predecessor; 4,096 tail words, 32 KiB a core, go), a back and a front enqueue make the same link writes and differ only in the head word | `RunQueue.Layout` restated over rings (`IsRing`); enqueue, head enqueue and dequeue agreement re-proved; heap gate at 0 |
| WQ3.2 | The run queue on the wait pair (`runPrev*`/`runNext*` deleted). The thread's state says which side owns the pair, and each side's link writes leave a thread the other side owns untouched: a run-queue write skips a thread waiting on a ring, a ring write skips a thread queued to run. Each guard is one compare on a word in the cache line the write touches, and it keeps both families of frames free of hypotheses: the run-link erasure (`objectsAgreeOffRunLinks`) hides the pair exactly on threads not waiting on a ring, and a ring write leaves every core's run-queue view as it was. The admission check refuses a thread waiting on a ring | `runQueueRefined` and the ring invariants re-proved over the shared pair; the run writes' and ring writes' frame lemmas keep their present (hypothesis-free) statements; heap gate at 0 |
| WQ3.3 | Each link pair packed into one word, two 32-bit thread codes (the maintainer's choice, 2026-12-25: at most 2^32 objects). Retype pools already lie below 2^32 (`ObjIdPool.fits`); the kernel state gains the fact that every object id does, which every boot object and retype keeps, and the queue proofs read it where they write a thread's code | the wait pair and the leader pair are one word each (four link words become two); round-trip lemmas for the codec; heap and no-allocation gates unchanged or lower |
| WQ3.4 | Docs, website hand-off (the simulator mirrors first-come `epPopHead`/`ntfnPopHead`), MINOR bump at closure | docs synced; website thread told |

WQ1 is one PR, WQ2 one; WQ3.1–WQ3.2 one, WQ3.3–WQ3.4 one. Each row's proofs land with its transition
(no transition goes live ahead of its preservation proofs).
