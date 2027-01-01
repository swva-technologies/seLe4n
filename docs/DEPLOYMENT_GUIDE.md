# seLe4n Production Deployment Guide

**Status**: Pre-release — requires external threat-model review before
high-assurance deployment.  **The kernel does not boot yet**: producing a
bootable image is SM10.1's work, so this guide describes the deployment model
the kernel is being built to satisfy, not a procedure you can run today.  See
[`CLAIM_EVIDENCE_INDEX.md`](CLAIM_EVIDENCE_INDEX.md) §8 for what is and is not
claimed.

---

## 1. Security Model Overview

seLe4n implements a formally verified microkernel with machine-checked
information flow enforcement. Before deploying in production, deployers must
understand the security model's scope, design decisions, and known limitations
documented in this guide.

### 1.1 Information Flow Enforcement

The kernel enforces non-interference (NI) across the following subsystems:

- **IPC** (endpoint send/receive, call/reply, notifications)
- **Scheduling** (thread selection, yield, timer tick, domain rotation)
- **Capability operations** (insert, delete, revoke, mint)
- **Lifecycle** (thread suspend/resume, object retype)
- **Decode/dispatch** (syscall argument decode, capability-gated dispatch)

The NI model uses 31 `NonInterferenceStep` constructors
(`SeLe4n/Kernel/InformationFlow/Invariant/Composition.lean`) covering the
kernel-primitive transitions, and `PerCoreNonInterferenceStep`
(`PerCoreNonInterferenceStep.lean`) adds the 16 per-core scheduler
operations, with per-step and trace-level NI proofs.

**What NI does NOT cover** (see Section 3):

- Cache and timing side channels (hardware-level; see F-17 in audit)

### 1.2 Integrity Model — Non-BIBA Authority Flow (F-04)

seLe4n uses a **non-standard BIBA integrity model** optimized for capability
authority delegation. This is a deliberate design decision, not a bug.

| Flow direction | seLe4n | Standard BIBA |
|----------------|--------|---------------|
| Trusted -> Untrusted (write-down / authority delegation) | **ALLOWED** | Denied |
| Untrusted -> Trusted (write-up / privilege escalation) | **DENIED** | Allowed |
| Same trust level | Allowed | Allowed |

**Rationale**: In a capability system, authority flows downward via delegation.
Trusted code grants capabilities to untrusted code (write-down). The reverse
(untrusted code escalating to trusted) is the actual security threat and is
blocked.

**Formal witnesses** (`SeLe4n/Kernel/InformationFlow/Policy.lean`):

| Theorem | Purpose |
|---------|---------|
| `integrityFlowsTo_is_not_biba` | Proves seLe4n differs from BIBA |
| `integrityFlowsTo_prevents_escalation` | Proves escalation is denied |
| `securityFlowsTo_prevents_label_escalation` | Combined 2D label proof |

A standard BIBA reference implementation (`bibaIntegrityFlowsTo`) is
provided for comparison and could serve as a drop-in replacement if a deployment
requires strict BIBA semantics.

**RECOMMENDATION**: Commission an external threat-model review of the non-BIBA
integrity direction before deploying in high-assurance environments. The
authority-flow model is correct for capability-based systems but may not match
all deployment threat models.

### 1.3 Known Covert Channels (F-06)

The domain scheduling metadata is unconditionally visible to all observers,
creating a bounded covert channel.

**Channel source**: 4 scheduling scalar values (`activeDomain`,
`domainSchedule`, `domainScheduleIndex`, `domainTimeRemaining`)

**Bandwidth analysis**:

| Metric | Value |
|--------|-------|
| Observable values per observation | 4 scalars |
| Channel capacity | &le; log&#8322;(N &times; (Q+1)) &times; tickFreq bps, N = \|domainSchedule\|, Q = your countdown cap |
| Upper bound (N&le;16, Q&le;255, F = 1000 Hz tick) | &le; 12 bits per observation, &le; 12&nbsp;000 bits/second |
| Realizable rate | **Not bounded by this analysis** — budget against the upper bound |
| Without a countdown cap, or with an empty schedule | **Unbounded** — see below |
| Instances | **One per core** under SMP |

**Formal witnesses** (`SeLe4n/Kernel/InformationFlow/Projection.lean`):

| Theorem | Where | Purpose |
|---------|-------|---------|
| `acceptedCovertChannel_scheduling` | `Projection.lean` | Witnesses channel existence |
| `schedulingCovertChannel_bounded_width` | `Projection.lean` | Confirms the channel is transparent (the projections are the raw scheduler reads) — **not** a capacity bound |
| `schedulingChannel_not_bounded_by_scheduleLength` | `CovertChannelPerCore.lean` | Why Q is required: `domainTimeRemaining` is a full word carried unfiltered, so schedule length alone bounds nothing |
| `schedulingChannel_alphabet_bounded` | `CovertChannelPerCore.lean` | **The capacity bound**: the observation alphabet injects into `Fin (N × (Q+1))` |
| `schedulingObservationCode_injective` | `CovertChannelPerCore.lean` | Why that injection loses nothing |
| `schedulingChannel_full_observation_determined` | `CovertChannelPerCore.lean` | Extends the bound to `activeDomain`, under `domainConsistentOnCore` |
| `schedulingObservation_changes_on_domain_tick` | `CovertChannelPerCore.lean` | **Why the rate factor is the tick rate**: an ordinary tick decrements the observed countdown, so observations differ between domain switches |
| `schedulingChannel_trace_capacity` | `CovertChannelPerCore.lean` | The run-length bound: an n-observation trace is one of `alphabet ^ n` (`boundedCodeTraces`, whose length is exactly that) |

**Mitigation**: Temporal partitioning via domain scheduling (already present).
Each domain receives guaranteed time quanta.

**You must supply a non-empty schedule and a countdown cap Q.**  Both are
deployment obligations; the kernel discharges the other three conditions
(`domainScheduleIndexInBoundsOnCore`, `domainConsistentOnCore`, and an unchanged
`domainSchedule` — the model's one schedule mutator,
`setDomainScheduleChecked` in `Model/State.lean`, is exercised only from
test harnesses and no syscall routes to it).  The full list
is `schedulingCapacityPreconditions` / `schedulingCapacityComparable` in
`CovertChannelPerCore.lean`; `docs/SECURITY_ADVISORY.md` §SA-3 tabulates who
discharges each.  An empty schedule (single-domain mode) makes the index-bounds
invariant vacuous, so the observed index is unbounded and no figure applies.

**No "practical bandwidth" figure is offered.**  Earlier revisions claimed
sub-bit-per-second at the same rates this table costs at thousands of
bits/second; that claim had no derivation and has been removed rather than
re-justified.

**Budget against the tick rate, not the switch rate.**  An earlier revision of
this table multiplied the per-observation figure by the domain-*switch*
frequency.  `domainTimeRemaining` is one of the observed components and every
ordinary timer tick decrements it, so a receiver can read a fresh value once per
tick — three orders of magnitude more often on the canonical 1 ms
configuration.  `schedulingObservation_changes_on_domain_tick` is the proof.

**You must supply Q.**  The capacity figure above holds only for a deployment
that caps `domainTimeRemaining`; without such a cap this analysis gives **no**
bound, and `schedulingChannel_not_bounded_by_scheduleLength` is the proof of
that rather than a caveat about it.  An earlier revision of this guide quoted
&le; log&#8322;(\|domainSchedule\|) &times; switchFreq with no Q factor — that
figure was false as stated, and a revision after it swung the other way and
claimed no bound at all.  Both are superseded by the proven bound.

**seL4 precedent**: This covert channel matches seL4's accepted design
(Murray et al., "seL4: From General Purpose to a Proof of Information Flow
Enforcement", IEEE S&P 2013). Full elimination requires hardware-level temporal
isolation beyond the kernel model's scope.

---

## 2. Required Configuration

### 2.1 Security Labeling Override (F-07) -- MANDATORY

The `defaultLabelingContext` labels every entity `publicLabel`, so **no
information flow is restricted** — proved by `defaultLabelingContext_insecure`
and `defaultLabelingContext_all_threads_observable`
(`SeLe4n/Kernel/InformationFlow/Policy.lean`). The advisory is
[SA-2 in `SECURITY_ADVISORY.md`](SECURITY_ADVISORY.md#sa-2-default-labeling-context-defeats-information-flow-enforcement-m-2).

**Production deployments MUST override `defaultLabelingContext`** with a
domain-specific labeling policy. Failure to do so negates all information-flow
enforcement guarantees.

#### Override Example: Two-Domain Labeling Policy

```lean
import SeLe4n.Kernel.InformationFlow.Policy

/-- Example: two-domain labeling policy.
    Domain A (trusted): objects 0-3, threads 0-3, endpoints 0-1
    Domain B (untrusted): all other entities -/
def productionLabelingContext : LabelingContext :=
  { objectLabels := .threshold 4 SecurityLabel.kernelTrusted SecurityLabel.publicLabel
    threadLabels := .threshold 4 SecurityLabel.kernelTrusted SecurityLabel.publicLabel
    endpointLabels := .threshold 2 SecurityLabel.kernelTrusted SecurityLabel.publicLabel }
```

The `LabelingContext` structure (`Policy.lean`) is data the boot installs,
not functions: three label tables (`objectLabels`, `threadLabels`,
`endpointLabels`, each a `LabelMap` — one label byte per id, and one rule
for the ids past the table, so a threshold split needs no table at all;
`LabelMap.ofFn n f` tabulates a function), an optional `memoryOwnership`
(owned regions and a domain label table) for memory projection, and three
policy knobs: `endpointPolicy` and `declassMask` (§2.3) and
`auditMonitorClearance` — the audit-trail read/drain gate a declassifying
deployment must configure (§2.3).  Code and proofs read the tables through
`objectLabelOf`, `threadLabelOf` and `endpointLabelOf`.  Held as data, the
context gives the kernel's flow gates nothing to call, so a gate reads a
label byte where it once applied a closure.

See also: `docs/SECURITY_ADVISORY.md` SA-2.

### 2.2 Platform Binding

Hardware-specific configuration is required for production deployment:

- **MachineConfig**: CPU parameters, memory layout, timer configuration
- **MMIO regions**: BCM2712 addresses for Raspberry Pi 5 (see
  `SeLe4n/Platform/RPi5/Board.lean`)
- **PlatformBinding**: Typeclass instance providing boot, runtime, and
  interrupt contracts (see `SeLe4n/Platform/Contract.lean`)

The simulation platform (`SeLe4n/Platform/Sim/`) provides permissive contracts
for testing. Production deployments must use hardware-specific contracts (e.g.,
`SeLe4n/Platform/RPi5/Contract.lean` for Raspberry Pi 5).

### 2.3 Endpoint flow overrides

One `LabelingContext` field governs flows the base lattice would otherwise
decide on its own.  **It defaults to the safe value, so a deployment that does
not configure it behaves exactly as it did before it existed.**

#### `endpointPolicy` — per-endpoint flow overrides

`LabelingContext.endpointPolicy` gives each endpoint an optional
`DomainFlowPolicy` (read as `endpointPolicy.endpointPolicy oid`), held as a
16-bit mask per endpoint over the flows among the four domains a label embeds
to.  The all-allow mask stands for no override — the two admit the same
flows — so an override that allows everything reads back as none.  Build one
with `EndpointFlowPolicy.ofFn` or `EndpointFlowPolicy.uniform`.  The live IPC gates read it through `endpointFlowGate`,
which **conjoins** the override with the global lattice check:

```
endpointFlowGate ctx ep src dst  =  twoWayLabelGate src dst  &&  override ep src dst
twoWayLabelGate a b              =  securityFlowsTo a b  &&  securityFlowsTo b a   -- a = b
```

The lattice conjunct is **two-way** (since `v0.37.37`): an endpoint carries
traffic only between threads of its own label, and so does a notification's
wait queue and bound thread (`notificationFlowGate`).  Plan cross-label traffic
on notifications: `Signal` keeps the one-way check (`thread ⊑ notification`)
and the receiving side waits at the notification's own label.  A deployment
whose components called or sent across labels on one endpoint now gets
`flowDenied` there.

The conjunction is the security property, not an implementation detail.  It
means an override can only ever **narrow**:

* A *narrowing* override refuses traffic the lattice would have allowed — the
  intended use (an endpoint that only two of five permitted domains may use).
* A *widening* override — one that permits a pair the lattice denies — has **no
  effect**.  `endpointGateRestricted_always` proves the gate is restricted for
  every context with no well-formedness hypothesis, and
  `endpointGateRestricted_survives_widening_override` is the witness that a
  misconfigured, V6-G-violating policy still cannot open a flow.

So a misconfiguration here can cause a **denial of service** (traffic refused
that policy intended to allow); it cannot cause a **leak**.  Review overrides
for availability, not for isolation.

**Scope**: `endpointPolicy` governs flows *crossing an endpoint*.  It does not
reach the notification gates (a notification is not an endpoint) or the reply
leg of `replyRecv` (a thread-to-thread flow crossing no endpoint) — checked
facts, not conventions: `notificationSignalChecked_endpointPolicy_independent`,
`notificationWaitChecked_endpointPolicy_independent`,
`endpointReplyChecked_endpointPolicy_independent`.

### 2.4 Declassifying with a trusted user-level program

The kernel has no call that declassifies, and keeps no log of downgrades: as in
seL4, it enforces the flow policy, and a trusted user-level program decides what
may cross it.  The kernel's calls that did so, `declassify`, `declassify_signal`,
`audit_read` and `audit_drain`, were removed in this version.

**What the program is.**  It receives from the secret side, checks or cleans
what it received, sends the result to the public side, and keeps its own log.
Nothing in the kernel checks that decision, so the program is in the
deployment's trusted base: keep it small, give it no other job, and give it
nothing but the capabilities listed here.

**How to build it under today's gates.**  A label that may hear the secret side
and may also talk to the public one does not exist in the lattice, since the
flow relation is transitive.  Use two threads in one address space:

1. A *reader* thread at the secret side's label.  It takes messages from the
   secret side on an endpoint of that label, or reads a shared frame.
2. A *writer* thread at the public side's label.  It sends on an endpoint of
   the public label, or writes a frame shared with the public side.
3. The frames the two threads share.  The reader writes the cleaned result
   there and the writer takes it from there.  This memory is the one place where
   content crosses, and only this program maps it.

Each kernel call either thread makes stays inside one label, so every gate
admits it and no gate is bypassed.  The reader cannot wake the writer with a
notification, because that signal would itself be a flow the policy denies; the
writer polls the shared memory, or sleeps on a timer of its own label.

**What the setup must do**, beside the setup rules in `THREAT_MODEL.md` §6:

- Create both threads, their address space and the shared frames from the
  initialiser, before either domain runs.  The address space and the frames
  have to be mapped for both threads, which no thread of one label should be
  able to arrange later.
- Give each thread its own CSpace, at its own label, holding only its endpoint
  and its reply object.  Neither thread gets a capability to the frames, to the
  address space or to the other thread.
- Keep one more capability to each shared object in a CNode no domain can reach
  (rule 3), so that no delete by either side is ever the last one.
- Give neither domain a capability that reaches the program.

**What the proof will have to allow.**  The kernel does not check these
authorities yet.  When it does (`SEL4_ABI_FIDELITY_PLAN.md`, SX53.6 to SX53.9),
the program must be expressible, as it is in seL4, whose information-flow policy
need not be transitive:

- The flow policy over configured domains (SX53.6) accepts a domain of its own
  for the program, with an edge from the secret domain to it and one from it to
  the public domain, and no edge from secret to public.  So the well-formedness
  it asks for cannot demand transitivity through such a domain, as
  `DomainFlowPolicy.wellFormed` does today.
- `pasRefined` (SX53.7) then needs no exception: the program's capabilities are
  ordinary authority along those two edges, and one thread suffices in place of
  the two above.
- The non-interference theorem still holds between every two domains with no
  path between them.  What the public domain learns of the secret one is what
  the program sends, which is the program's responsibility and not the kernel's.

---

## 3. NI Boundary Scope (F-05)

The kernel's non-interference guarantees have an explicitly documented boundary.

### 3.1 What Is Covered

The 31 `NonInterferenceStep` constructors in
`SeLe4n/Kernel/InformationFlow/Invariant/Composition.lean` cover all kernel
primitive transitions. Per-step NI proofs and trace-level composition theorems
ensure that information flows only through policy-authorized channels.

### 3.2 What Is NOT Covered

**Service discovery** is not a kernel operation: as in seL4, the kernel keeps
no service registry, and a client reaches a service through an endpoint
capability it was given.  A name server, where a deployment has one, is a
user-level component whose endpoints are labelled like any other.

**Not covered**: what services exchange over their own IPC, which the
deployment analyses as it would any other user-level protocol.

**Additional exclusions**:

- **Cache/timing side channels** (F-17): Not modeled; requires hardware-level
  measurement and mitigation (partitioned caches, separate timer domains)
- **MMIO volatile non-determinism** (F-16): Bounded by `MmioSafe` hypothesis;
  deferred to hardware binding (H3)

---

## 4. Pre-Deployment Checklist

- [ ] **Custom LabelingContext configured** (F-07) -- override
  `defaultLabelingContext` with domain-specific labels; verify with
  `defaultLabelingContext_insecure` theorem as negative test
- [ ] **Integrity model reviewed** (F-04) -- assess whether the non-BIBA
  authority-flow model matches your deployment's threat model; consider
  external review for high-assurance environments
- [ ] **Covert channel bandwidth acceptable** (F-06) -- budget the
  scheduling covert channel against the proven upper bound in §1.3 (your
  N, Q and tick rate; &le;12,000 bits/second at the canonical bounds — no
  smaller "practical" figure is offered) and confirm it is within your
  security policy
- [ ] **Service-layer NI analyzed separately** (F-05) -- kernel NI does not
  cover service orchestration; conduct independent analysis if service
  isolation is required
- [ ] **Platform binding validated** -- use hardware-specific `PlatformBinding`
  instance (not simulation contracts) for target hardware
- [ ] **Notification labels coherent** -- every thread a configuration binds to
  or queues on a notification carries the notification's label; the boot
  refuses any other configuration (`notificationLabelsCoherent`) before it
  installs anything
- [ ] **Endpoint overrides reviewed for availability** (SM8.C) -- a widening
  `endpointPolicy` override cannot leak (the gate conjoins), but a narrowing one
  can refuse traffic policy intended to allow; review §2.3
- [ ] **Downgrades decided** -- the kernel declassifies nothing; if secret
  content must reach a public domain, build and review the trusted program of
  §2.4
- [ ] **Security advisory reviewed** -- read `docs/SECURITY_ADVISORY.md`
  (SA-1: starvation, SA-2: labeling, SA-3: covert channel)
- [ ] **Test suite passed** -- run `./scripts/test_full.sh` with production
  configuration

---

## 5. Cross-References

| Document | Content |
|----------|---------|
| [`docs/SECURITY_ADVISORY.md`](SECURITY_ADVISORY.md) | SA-1 (starvation), SA-2 (labeling override), SA-3 (covert channel) |
| [`docs/THREAT_MODEL.md`](THREAT_MODEL.md) | Trust boundaries, attack surface analysis |
| [`docs/spec/SELE4N_SPEC.md`](spec/SELE4N_SPEC.md) | Formal specification, NI boundary scope |
| [`docs/HARDWARE_BOUNDARY_CONTRACT_POLICY.md`](HARDWARE_BOUNDARY_CONTRACT_POLICY.md) | Hardware/software boundary contracts |
| `SeLe4n/Kernel/InformationFlow/Policy.lean` | Security label lattice, flow policies, labeling context |
| `SeLe4n/Kernel/InformationFlow/Projection.lean` | NI projection, covert channel analysis |

---

*Created as part of WS-AD Phase AD3 (v0.25.13). Addresses findings F-04
(HIGH), F-05 (HIGH), F-06 (HIGH), F-07 (MEDIUM) from the pre-release audit.*
