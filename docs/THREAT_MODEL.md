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
- **Refusal bits across labels.** Until seL4's authority invariant (`pasRefined`, WS-SX SX53.6-SX53.10, decision D81) ties every capability to the label policy, a thread holding a capability to an object of another label learns at least one bit of that object's state per invocation from the answer: whether a suspend, a resume, a delete, a retype, a map, a cache operation, an interrupt or a scheduling-context call is refused, and a capability lookup's fault through another label's CNode. No such invocation returns the object's data or moves another object's contents into it unchecked: every call that does is gated in each direction in which it moves contents or writes state (the spec's flow-gate rule, `v0.38.23`). Left to D81 are the capability-only calls, which write their target on the capability alone, and what any caller learns only from success, refusal or scheduling, listed by name in that rule: the CNode Delete, Revoke and MintReplyCap; Untyped Retype (CC-9 is its registered heap bit); the VSpace Map and Unmap and the eight cache operations; the scheduling context's Configure, Unbind and UnbindObject; the IRQ handler's Ack, SetNotification and Clear, the IRQ control's Get; the ASID control's MakePool; the TCB's UnbindNotification, Suspend, Resume, SetPriority, SetMCPriority, SetIPCBuffer, SetAffinity, SetSpace and SetTimeoutEndpoint; every capability lookup through another label's CNode (its guard and bits-left fault); the scheduling effect of Resume and of WriteRegisters' and CopyRegisters' resume flag, which may take the caller's core; and the write to the source slot that CNode Copy, Mint and Move make only on success (the derivation link, an untyped source set full, the emptied source). The boot does not yet refuse a configuration that hands a thread such a capability, so the initialiser decides.
- **Derivations across labels.** Until the same invariant covers the derivation tree (SX53.7), no flow check looks at the labels of the two ends of a derivation. Revoking a capability deletes every capability derived from it, whoever holds it, so the holder of the parent signals the holder of the child: its slot empties, which `CNode_SlotOccupied` answers and a Copy, Mint or Move into the slot reveals. Each derived capability carries one bit. In the other direction the holder of an untyped's capability learns whether derivations of it remain, from the refusal of a Copy or Mint (`revocationRequired`), so deleting a derived untyped capability signals the parent's holder. Plain delete, and the deletion of a CNode, empty no slot outside what is deleted; they carry only this second signal, for the untyped capabilities they delete. Revoke and delete stay unchecked on purpose, since an owner must be able to take back what it gave. Until SX53.7 lands, a setup thread that serves several labels must keep two rules: never move a capability that already has derivations to a CNode whose label may not flow to every CNode holding one, and keep an untyped capability and its derivations under one label, by moving an untyped to its domain instead of copying it, or by deleting the parent's capability once its children are handed out.
- **Non-interference for a visible caller is not yet proved.** The theorems show that a step whose acting thread and targets the observer cannot see leaves the observer's view unchanged. No theorem yet shows that a step by a thread the observer can see answers the same on two states the observer cannot tell apart; that statement is the next information-flow PR.
- **The view the theorems observe shows a visible thread's registers, but rests on stated premises.** Since `v0.38.30` the projection shows a visible thread's saved registers, FP context and pending message, and which visible thread each core still holds in hardware, so a step by a hidden thread is proved not to change them. IPC buffers stay outside the view (WS-PK's open proof item), and a blocked sender's badge, grant and fault bits stay erased. The theorems assume four things a deployment or a later proof must supply: a register save lands in a hidden TCB or one already holding the bank; the executing core's resident thread is hidden at its save and settle; every yield link names a context whose label flows to the yielder's (proved at boot and across every entry except the syscall entry, where it is still an assumption); and a thread's label is its TCB's. That a visible caller's answer depends only on what its label may read is the next information-flow PR.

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
