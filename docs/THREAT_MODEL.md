# Threat Model and Security Hardening Baseline (WS-B9)

## 1) Purpose and scope

This document defines the canonical threat model for seLe4n and the baseline hardening controls
required by **WS-B9** in the Comprehensive Audit 2026-02 execution slice.

Scope includes:

- repository source and formal artifacts,
- local and CI bootstrap/update paths,
- documentation and release metadata integrity,
- baseline automated security scanning posture.

Out of scope for this phase:

- hardware runtime exploit mitigation on deployed targets,
- cryptographic attestation of generated machine code,
- full noninterference theorem closure (tracked in WS-B7+ follow-on work).

## 2) Assets and security goals

Primary assets:

1. **Formal semantics and proofs** (`SeLe4n/*`, theorem surfaces, invariants).
2. **Executable evidence artifacts** (`Main.lean`, trace fixtures, tier scripts).
3. **Supply-chain bootstrap path** (`scripts/setup_lean_env.sh`, Lean toolchain setup).
4. **Repository integrity and CI policy state** (workflows, docs/spec synchronization).

Security goals:

- preserve integrity of model/proof artifacts and milestone claims,
- reduce accidental credential leakage in repository history,
- prevent silent bootstrap-script tampering in setup flow,
- keep security scanning posture explicit and reproducible.

## 3) Threat actors and capabilities

1. **Opportunistic external attacker**
   - Can inspect public repository and submitted patches.
   - Attempts secret harvesting, malicious dependency/script injection, or CI abuse.
2. **Compromised upstream channel**
   - Delivers altered installer/bootstrap script content over trusted URLs.
3. **Accidental insider error**
   - Commits local secret files, ad-hoc scanner output, or stale policy text.
4. **Fork-origin CI constraints**
   - Security-event upload permissions unavailable for untrusted fork runs.

## 4) Trust boundaries

1. **Boundary A: Repository source ↔ contributor workstations**
   - Risk: accidental commit of local secret/config files.
   - Control: expanded `.gitignore` secret/artifact denylist.
2. **Boundary B: Local setup script ↔ external installer content**
   - Risk: tampered remote installer script.
   - Control: mandatory SHA-256 verification for downloaded elan installer before execution.
3. **Boundary C: Repository policy ↔ CI execution environment**
   - Risk: drift between documented policy and workflow behavior.
   - Control: CI policy documentation + Tier 3 anchor checks against workflow names/semantics.
4. **Boundary D: Lean kernel ↔ Rust HAL (user memory words)**
   - Risk: the HAL hands the decode a word other than the one in RAM at the
     address the kernel computed, so a proof about the decoded message holds
     of a different message.
   - Control: the kernel computes every address and reads only the captured
     (address, word) pairs; `ipcBufferReadMr_captured` states the HAL's
     duty as the hypothesis `PairsHoldMemory` (no axiom); the QEMU heap
     exerciser checks each captured word against the word the test wrote.
     Verifying the capture routine itself (Kani or Verus) is later work.
5. **Boundary E: Lean kernel ↔ Rust HAL (objects built in their range)**
   - Risk: the HAL's builder for a carved thread, endpoint, notification,
     reply, CNode, scheduling context, page table, VSpace root or ASID pool
     (`sele4n_build_carved_object`) writes
     outside the range the kernel named, or leaves cells other than the
     object the Lean body computes, so the stored object is not the one every
     theorem is about.
   - Control: the extern's Lean body is the specification's object
     (`buildCarvedObject_eq`) and the carve's state is the specification's
     (`CarveRequest.storedW_eq`); the HAL runs that body, compiled, with its
     allocator confined to `[base, base + 2^log2)`, and the range map halts on
     a range begun over live cells.  A table's range declares its walked page
     in the range header (WS-UC UC10): no cell is built into it, and a zero
     of exactly that page, the carve's or a table unmap's clear, is the only
     write the range map admits inside a live range (`admit_page_zero`; the
     host tests plant the header page, a cell page, an undeclared page, part
     of the page, the page with the one below it and a cell on it).  The duty is stated, not proved: the QEMU
     heap gate checks each build's cells against the object's own and reads
     the object back after the commit.  That no core still translates the
     range when it is handed out is WS-PK's B2 (`shootdownQuiescent`).
   - The same boundary covers a frame's or a child untyped's record
     (`sele4n_build_object_record`, WS-UC UC10.3): the HAL builds it in the
     boot record table's place for the child's id, its allocator confined to
     that place; it refuses a table whose place or state size differs from
     its own, and halts on a second begin of a live place, the run-time
     backstop beside `windowObjId_recordPlace_fresh`.
6. **Boundary F: Lean definitions ↔ the code that runs on the board**
   - Risk: every theorem is about a Lean definition; each part below stands
     between that definition and the machine and is trusted, not proved.
   - This is the one list of the trusted base. Each part names what checks it
     today and the check WS-AS adds
     ([`BELOW_THE_PROOFS_ASSURANCE_PLAN.md`](planning/BELOW_THE_PROOFS_ASSURANCE_PLAN.md)).

     | Trusted part | Checked today by | Check to add |
     |---|---|---|
     | Lean's compiler (Lean to IR to C) | gates over the IR's shape: reach, allocation, loops, state holds | AS1: compiled kernel against the compiled specification copies |
     | The C compiler and the target | QEMU runs of the cross-built image | AS2: host with UBSan/ASan against the aarch64 image, `-O0` against `-O3` |
     | The Lean runtime remainder | Rust tests and Miri | bounded model checking, in the minimal trusted Rust plan |
     | The HAL's Rust and assembly | oracles (boot tables, ticket lock), QEMU gates, Boundaries D and E | AS7: Kani proofs of each primitive's contract |
     | Hardware facts (caches, TLB, barriers, ordering) | named assumptions; QEMU models no caches | AS8: stress and litmus tests on the Pi 5, one per fact |
     | The specification's agreement with seL4 | the per-label seL4 conformance table | AS6: one test program on seL4 and seLe4n, answers compared |

## 5) Implemented WS-B9 controls

1. **Canonical threat model artifact**
   - This document (`docs/THREAT_MODEL.md`) is now the normative security-assumption ledger.
2. **Repository hygiene hardening**
   - `.gitignore` now excludes common local secret formats (`.env*`, key/cert bundles, `secrets/`) and
     scanner outputs (`.trivy/`, `trivy-report*.json`, `gitleaks-report*.json`).
3. **Bootstrap integrity verification**
   - `scripts/setup_lean_env.sh` no longer pipes remote installer content directly to shell.
   - It downloads to a temporary file, verifies `ELAN_INSTALLER_SHA256`, and aborts on mismatch.
4. **CI/security policy synchronization**
   - `docs/CI_POLICY.md` records baseline scanner controls and the CodeQL blocking-gate policy.
   - Tier 3 anchors enforce presence of threat-model and installer-checksum hardening symbols.
5. **SHA-pinning**
   - Every GitHub Actions workflow reference uses a pinned commit SHA (WS-E1 F-14).
     The repository's GitHub Actions policy, "Require actions to be pinned to a
     full-length commit SHA", enforces it: GitHub refuses, at run time, any
     workflow run that uses an unpinned action.  Container, service and
     `docker://` images are pinned to an `@sha256:` digest as a review rule
     (the tree has none today); see `docs/CI_POLICY.md` §9.

## 6) Residual risk and follow-on work

Residual risks accepted in this phase:

- pinned installer checksum requires manual rotation when upstream installer changes,
- no cryptographic signature verification for installer provenance yet,
- CodeQL is a blocking gate: the analyze step carries no `continue-on-error` (see `docs/CI_POLICY.md` §8).
- **Refusal bits across labels.** Until seL4's authority invariant (`pasRefined`, WS-SX SX53.6-SX53.10, decision D81) ties every capability to the label policy, a thread holding a capability to an object of another label learns at least one bit of that object's state per invocation from the answer: whether a suspend, a resume, a delete, a retype, a map, a cache operation, an interrupt or a scheduling-context call is refused, and a capability lookup's fault through another label's CNode. No such invocation returns the object's data or moves another object's contents into it unchecked: every call that does is gated in each direction in which it moves contents or writes state (the spec's flow-gate rule, `v0.38.23`). Left to D81 are the capability-only calls, which write their target on the capability alone, and what any caller learns only from success, refusal or scheduling, listed by name in that rule: the CNode Delete, Revoke and MintReplyCap; Untyped Retype (its heap-admission bit, CC-9, retired at `v0.38.32`: a retype reads only its untyped's memory and the id range its untyped lies in, which carries one label); the VSpace Map and Unmap and the eight cache operations; the scheduling context's Configure, Unbind and UnbindObject; the IRQ handler's Ack, SetNotification and Clear, the IRQ control's Get; the ASID control's MakePool; the TCB's UnbindNotification, Suspend, Resume, SetPriority, SetMCPriority, SetIPCBuffer, SetAffinity, SetSpace and SetTimeoutEndpoint; every capability lookup through another label's CNode (its guard and bits-left fault); the scheduling effect of Resume and of WriteRegisters' and CopyRegisters' resume flag, which may take the caller's core; and the write to the source slot that CNode Copy, Mint and Move make only on success (the derivation link, an untyped source set full, the emptied source). The boot does not yet refuse a configuration that hands a thread such a capability, so the initialiser decides.
- **Derivations across labels.** Until the same invariant covers the derivation tree (SX53.7), no flow check looks at the labels of the two ends of a derivation. Revoking a capability deletes every capability derived from it, whoever holds it, so the holder of the parent signals the holder of the child: its slot empties, which `CNode_SlotOccupied` answers and a Copy, Mint or Move into the slot reveals. Each derived capability carries one bit. In the other direction the holder of an untyped's capability learns whether any capability derived from it remains, a copy of the untyped or a capability to an object carved from it: a Copy or Mint of the untyped is refused while one does (`revocationRequired`), and a retype starts again at the region's beginning once none does. So whoever deletes the last such capability signals the untyped's holder. A plain delete, and the deletion of a CNode or a thread, hands the children of each slot it empties to that slot's parent and empties no slot outside what is deleted, so these carry only this second signal. A thread's own slots are emptied the same way as a CNode's. Revoke and delete stay unchecked on purpose, since an owner must be able to take back what it gave. Rules 1 and 2 below avoid both signals.
- **Objects shared by copies across labels.** A delete tears an object down when no other capability names it, so a holder at one label decides, by keeping or deleting its copy, whether another holder's delete is the last one: whether the blocked threads of an endpoint wake with their call restarted, and whether the object is gone. No parent or child edge need join the two copies. It applies to any object with capabilities at two labels, the ordinary one-way shared frame included. seL4 has the same channel, and its information-flow proof excludes it by configuration: a CNode no partition runs in keeps a copy of every capability that crosses partitions, so none is ever the last. Rule 3 is that configuration.
- **Interrupt and ASID control.** The issued interrupt lines and the table of ASID pools are shared by every holder of the control capabilities, so holders at two labels learn of each other's use from refusals (`IRQControl_Get` answers `revocationRequired` for an issued line, `ASIDControl_MakePool` refuses once its table is full). Two holders of one interrupt handler's capability act on one line, and the last one's delete frees it. Rule 5 avoids both.
- **Declassification is user space's.** The kernel has no call that lets content cross labels against the policy, and keeps no log of it. A deployment that must release secret content builds a trusted user-level program for it, which is then part of its trusted base: `docs/DEPLOYMENT_GUIDE.md` §2.4 gives its shape and its setup.
- **Setup rules until SX53.7.** A setup thread that gives capabilities to domains of different labels keeps these four rules; nothing in the kernel checks them yet.
  1. Never move a capability that has derivations to a CNode whose label may not flow to the label of every CNode holding one.
  2. Keep an untyped capability, its copies and every capability to an object carved from it under one label, or delete the untyped's capability once those are handed out. Untypeds carved from one boot id range share its free ids, so their holders see each other's carves in `objectStoreCapacityExceeded`: give each label untypeds only from the id ranges labelled for it (`idPoolsLabelled`, which the non-interference theorems take as a premise).
  3. For every object two labels hold capabilities to, keep one more capability to it in a CNode no domain can reach, and never delete or revoke it.
  4. Give no domain an IRQControl or ASIDControl capability, and give each interrupt handler's capability to one label only.
- **Non-interference for a visible caller covers the calls that act only on objects they name, and only under stated premises.** Since `v0.38.31` a second family of theorems (`SeLe4n/Kernel/InformationFlow/VisibleCaller/`, names ending `_answersAlike`) takes two states the observer cannot tell apart and a caller it can see, and proves that the call is refused for the same reason or done in both, leaving two states it still cannot tell apart. The calls covered, the calls not yet covered and the premises are in `docs/CLAIM_EVIDENCE_INDEX.md` §4. Two premises mark real limits: without `slotShown` a caller that sees a CNode learns whether a slot holding a capability to a hidden object is occupied (`hiddenSlot_occupancy_differs`), and without `derivesAlike` it learns whether an untyped has derivations elsewhere, as above. SX53.7 owes both.
- **The view the theorems observe shows a visible thread's registers; it rests on stated premises.** Since `v0.38.30` the projection shows a visible thread's saved registers, FP context and pending message, and which visible thread each core still holds in hardware, so a step by a hidden thread is proved not to change them. IPC buffers stay outside the view (WS-PK's open proof item), and a blocked sender's badge, grant and fault bits stay erased. The theorems for a hidden caller assume three things a deployment or a later proof must supply: a register save lands in a hidden TCB or one already holding the bank; the executing core's resident thread is hidden at its save and settle; and a thread's label is its TCB's. That every yield link names a context whose label flows to the yielder's is proved at boot and across every entry (`syscallDispatchEntryState_preserves_yieldLinksLabelled`).
- **User pages may be writable and executable at once.** Since `v0.38.35` the kernel maps a user page as seL4 maps it: rights and attributes masked by the frame capability's, with no refusal of a writable and executable request and no per-frame write-or-execute mode. The kernel's own pages are protected by their descriptors alone, not by `SCTLR_EL1.WXN` (now clear, as seL4 leaves it): every word of every boot table is a table descriptor or a leaf that EL0 never executes and that is read-only or never executable at EL1, for every board and every image layout (`BootTranslation.bootTableWord_safe`, checked by the build; the HAL's `no_page_is_writable_and_executable_and_the_text_executes` checks the tables it writes). Keeping user code from being writable and executable at once is user space's policy: Odo must not map a guest or component page both ways, and a loader that writes code must call `Page_Unify_Instruction` on it before running it.

Follow-on work ownership:

- **WS-B10:** CI maturity policy ✅ completed (CodeQL policy and telemetry baseline codified).
- **WS-B11:** scenario framework hardening for security-tagged replay coverage is implemented via the canonical scenario catalog in `tests/scenarios/scenario_catalog.json` and nightly seed replay integration in `scripts/test_tier4_nightly_candidates.sh`.
- **Future IF slices:** formalize confidentiality/integrity guarantees against this threat model.

## 7) Validation hooks

Hardening changes are validated by the standard gates:

- `./scripts/test_fast.sh`
- `./scripts/test_full.sh`

Tier 3 invariant surface anchors additionally check for:

- setup-script checksum verification symbols,
- SHA-pinning of GitHub Actions workflow references (Tier 3 positively
  anchors the four original workflows; the all-workflows guarantee is the
  repository's GitHub Actions policy, which refuses any unpinned action at
  run time, not a script in this tree).

## 8) Related security documents

- [`docs/SECURITY_ADVISORY.md`](SECURITY_ADVISORY.md) — the documented security
  advisories (SA-1 … SA-4).
- [`docs/DEPLOYMENT_GUIDE.md`](DEPLOYMENT_GUIDE.md) — the production deployment
  guide: security model, the mandatory labeling-context override, and the
  pre-deployment checklist.
- [`docs/hardware_validation/speculation_barriers.md`](hardware_validation/speculation_barriers.md)
  — the HAL's Spectre v1/v2 mitigations (CSDB, SB, FEAT_CSV2) on Cortex-A76.
- [`docs/INFORMATION_FLOW_ROADMAP.md`](INFORMATION_FLOW_ROADMAP.md) — the
  information-flow trajectory.
- [`docs/CI_POLICY.md`](CI_POLICY.md) and
  [`docs/CI_TELEMETRY_BASELINE.md`](CI_TELEMETRY_BASELINE.md) — scanner controls
  and CI observability.
