<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n Logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Sicherheit" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="Lizenz" /></a>
</p>

<p align="center">
  Ein Mikrokernel geschrieben in Lean 4 mit maschinengeprüften Beweisen,
  inspiriert von der <a href="https://sel4.systems">seL4</a>-Architektur. Erstes Hardware-Ziel:
  <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    Mit Bedacht erstellt mit Hilfe von:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>DIESEN KERNEL ENTSPRECHEND BEHANDELN</strong>
  </div>
</p>

<p align="center">
  <a href="../zh-CN/README.md">简体中文</a> ·
  <a href="../es/README.md">Español</a> ·
  <a href="../ja/README.md">日本語</a> ·
  <a href="../ko/README.md">한국어</a> ·
  <a href="../ar/README.md">العربية</a> ·
  <a href="../fr/README.md">Français</a> ·
  <a href="../pt-BR/README.md">Português</a> ·
  <a href="../ru/README.md">Русский</a> ·
  **Deutsch** ·
  <a href="../hi/README.md">हिन्दी</a> ·
  <a href="../uk/README.md">Українська</a>
</p>

---

## Was ist seLe4n?

seLe4n ist ein Mikrokernel, der von Grund auf in Lean 4 gebaut ist. Jeder
Kernel-Übergang ist eine ausführbare reine Funktion, und jede Invariante wird
vom Lean-Kernel geprüft: Die produktive Beweisoberfläche enthält null `sorry`
und null `axiom`. Derselbe Lean-Code wird zu nativem Code kompiliert und
zusammen mit einer kleinen Hardwareschicht zum Kernel-Image gelinkt, das auf
dem Zielsystem bootet. Diese Schicht ist heute in Rust geschrieben und wandert
nach Lean (siehe unten, „Laufende Arbeit“).

Das Projekt behält das capability-basierte Sicherheitsmodell von seL4 und
zunehmend auch dessen für Nutzer sichtbare ABI bei, beweist mit Lean mehr
darüber und härtet es dort, wo seL4 eine Lücke lässt. Die vollständige
Spezifikation ist [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md); die
folgenden Punkte verweisen darauf.

### Die ABI von seL4

- **Die Systemaufrufe von seL4-MCS** — die elf MCS-Aufrufe (`Call` … `Yield`),
  in `x7` so nummeriert wie in seL4; die Operation wird aus dem Aufruf, dem Typ
  der aufgerufenen Capability und dem Nachrichtenlabel gewählt
  (`Syscall.selectOperation`), wie in seL4
- **Die Fehler- und Fault-Nutzlasten von seL4** — `LookupFault`, die
  Nutzlastwörter des Fehlerrahmens in der Message-Register-Reihenfolge von
  seL4, Capability-Faults auf der Empfangsseite, der Zustand `Restart`,
  Capability-Argumente als zusätzliche Capabilities und der Guard in der
  Capability mit einem einzigen `resolveAddressBits`
- **Die Invocations von seL4** — CNode, Untyped-Retype und -Reset, Frame und
  Seitentabelle, ASID-Control und -Pool (einschließlich Löschen des Pools),
  Cache-Wartung und `GetAddress`, IRQ, die Scheduling-Kontext-Invocations
  sowie die TCB-Invocations für Priorität, Adressraum, IPC-Puffer, Suspend,
  Resume, Notification und Timeout-Endpoint, unter den Labels von seL4, jede
  mit dem Recht, das seL4 prüft (oder keinem, wo seL4 keines prüft). Eine
  Zeile je seL4-Systemaufruf und Invocation-Label, mit dem Stand in seLe4n,
  enthält die Konformitätstabelle
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean),
  die `sel4LabelRows_agree` gegen den Kernel prüft
- Der Rest der seL4-ABI-Arbeit ist der aktive Workstream WS-SX: die
  Thread-Zustände von seL4, die Zustellung von Timeout-Faults (der Slot für den
  Timeout-Handler und `TCB_SetTimeoutEndpoint` sind bereits da), das
  Fehlerlabel als seL4-Code und die verbleibenden TCB- und
  Domänen-Invocations. Seine Zeilen stehen in
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### Scheduling und Echtzeit

- **Scheduling-Kontexte als Capabilities** — CPU-Zeit ist ein Kernel-Objekt.
  Ein `SchedContext` hält Budget, Periode und Refills von seL4-MCS, wird über
  die `SchedControl`-Autorität des Kerns konfiguriert und über Capabilities an
  Threads gebunden; seine Invarianten (`budgetWithinBounds`,
  `refillsConserved`) gehören zum obersten Bündel. Die Bandbreitenisolation
  ist `refill_window_bound`: Ein Kontext läuft in keinem Fenster einer Periode
  länger als sein Budget, die Sliding-Window-Garantie von seL4-MCS. Ein
  hierarchischer Constant-Bandwidth-Scheduler mit EDF-Wurzel, der die
  Umkehrung ergänzt (ein zugelassener Server erhält sein Budget in jedem
  Fenster), ist der geplante Workstream WS-CB
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **Passive Server** — ein Server läuft auf dem Scheduling-Kontext, den sein
  Client während der IPC spendet; `donationChainAcyclic` schließt zirkuläre
  Spenden aus
- **Scheduling in konstanter Zeit** — eine Bereitschaftsliste je Domäne und
  Priorität mit einer Bitmap, wie in seL4: Auswählen, Einreihen und Entfernen
  eines Threads brauchen eine feste Zahl von Schritten, und die Auswahl ist
  bewiesen die mit der höchsten Priorität
  (`chooseThreadEffectiveOnCore_selects_highest`)
- **Beschränkte Latenz** — eine parametrische Schranke für die
  Worst-Case-Antwortzeit, `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, mit einer Form pro Kern), bewiesen über
  die Module in `SeLe4n/Kernel/Scheduler/Liveness/`

### Kernel-Objekte und Speicher

- **Objekte aus Untyped-Speicher geschnitten** — Retype schneidet ein Objekt
  aus der Region einer Untyped-Capability, und das Zurücksetzen eines Untyped
  ist das von seL4 (es leert die Region unterbrechbar vor dem nächsten Retype
  einer Capability ohne Kinder). Threads, Endpoints, Notifications, Replies,
  Scheduling-Kontexte und CNodes werden im eigenen Bereich ihres Untyped
  gebaut (`carvesIntoRange`), ihr Schneiden braucht also keinen Kernel-Heap;
  die übrigen Arten dorthin zu verlegen und die Heap-Prüfung des Kernels
  (`CarveRequest.heapAdmitted`) abzuschaffen, ist der Rest des aktiven
  Workstreams WS-UC
- **Ein Kernel-Eintritt alloziert nichts** — die kompilierten Systemaufruf-,
  Fault- und Interrupt-Einträge machen keine Heap-Allokation; das Schneiden
  eines Retype alloziert höchstens die Zellen des neuen Objekts und keine für
  eine Art, die im Bereich ihres Untyped gebaut wird. Das QEMU-Heap-Gate
  (`scripts/test_qemu_heap_allocations_per_syscall.sh`) misst jeden Eintrag
  auf dem gebooteten Image und schlägt bei jeder anderen Zahl fehl
- **Datenstrukturen** — der Objektspeicher ist ein nach Objekt-ID indiziertes
  Array (`ObjectStore`), ein Lesen oder Schreiben berührt also eine Zelle; die
  Mappings jedes Adressraums liegen in seinen Übersetzungstabellen, die der
  Kernel durchläuft und an Ort und Stelle schreibt; ein CNode ist ein flaches
  Array aus `2^radix` Slots, wie in seL4; Run-Queues, Endpoint- und
  Notification-Warteschlangen und Reply-Wartende sind Ringe, die über die TCBs
  verkettet sind, jeweils mit einer abstrakten Geister-Warteschlange, deren
  Übereinstimmung mit den Verweisen bewiesen ist. Ein Endpoint ist ein
  Warte-Ring mit dem Zustandsbit von seL4 (Sender oder Empfänger warten), und
  Wartende stehen nach Priorität, wie in seL4-MCS
  (`WaitRing.insertByPriority`)
- **Prüfen vor dem Schreiben** — eine Kernel-Operation entscheidet jede
  Ablehnung vor ihrem ersten Schreiben, ein abgelehnter Aufruf ändert also
  nichts, und der kompilierte Kernel hält den alten Zustand nie über ein
  Schreiben hinweg fest; das State-Hold-Gate (`tests/StateHoldGate.lean`)
  lehnt jedes solche Festhalten ab
- **Über die Slots verketteter Capability-Ableitungsbaum** — jeder Slot hält
  seine Verweise auf Eltern, erstes Kind und Geschwister (die Mapping-Datenbank
  von seL4), bewiesen übereinstimmend mit dem Baum; Löschen, Widerruf (die
  `cteRevoke`-Schleife von seL4) und Slot-Transfer laufen über die Verweise
- **VSpace** — ARMv8-Seitentabellen mit W^X pro Frame und
  Speichertyp-Prüfungen, die einen ungecachten Alias von RAM ablehnen

### Sicherheit und Verifikation

- **Informationsfluss mit N Domänen** — parametrisierte Flussrichtlinien über
  beliebig viele Sicherheitsdomänen; eine Durchsetzungsgrenze, deren Länge
  `enforcementBoundaryExtended_count` festlegt (und
  `enforcementBoundaryPerCore_count` für die Grenze pro Kern); ein
  Nichtinterferenz-Theorem für jeden Konstruktor von `NonInterferenceStep`
  (Flüsse über die IPC-Puffer-Schreibzugriffe des Kernels sind noch nicht
  abgedeckt: siehe [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md)
  §4); und ein beschränkter, fail-closed Audit-Pfad für Deklassifizierungen,
  gelesen über eine `auditTrail`-Capability
- **Zusammengesetzte Beweisschicht** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) verbindet das
  Invariantenbündel jedes Subsystems (Scheduler, Capabilities, IPC und seine
  Kopplung an den Scheduler, Lebenszyklus, VSpace,
  subsystemübergreifend, TLB- und Instruktionscache-Kohärenz, TLB-Shootdown,
  Deklassifizierungs-Auditlog und die Übereinstimmung jeder verketteten
  Struktur mit ihrem Geist) zu einer einzigen Verpflichtung, die vom Boot an
  durch jede Operation getragen wird
- **Mehrkern** — Scheduling pro Kern, kernübergreifende IPC und Aufwecken
  sowie TLB-Shootdown in Spuren je Auslöser; jeder Kernel-Eintritt läuft unter
  einem einzigen Ticket-Lock, wie der SMP-Kernel von seL4 unter seinem großen
  Lock. Die Beweise gelten für jede Kernzahl bis `maxCoreCount`
  (`numCores_pos`, `numCores_le_max`), und beide Deployments laufen auf vier
  Kernen; der SMP-Abschluss-Workstream (WS-SM) läuft
- **Boot aus einem geprüften Builder** — der Boot baut den Anfangszustand
  durch `Builder`-Operationen auf einem `IntermediateState`, die jeweils die
  Invariantenzeugen des Zustands mitführen, und installiert dann den gebauten
  Zustand; die Boot-Prüfungen lehnen eine Plattformkonfiguration ab, die sie
  verletzen würde

## Laufende Arbeit

Jeder der folgenden Punkte wird etwas ändern, das dieses README sagt. Der
Stand steht in
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
und [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

- **Die Hardwareschicht wandert nach Lean** — die Systembefehle des Kernels
  werden Inline-Primitive des von Lean erzeugten C-Codes
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`; bisher die
  TLB-Wartung und der Kernindex), und der Boot berechnet seine
  Übersetzungstabellen in Lean (`BootTranslation.lean`). Ziel ist ein
  Kernel-Image ohne Rust, hinter Schnittstellen für Architektur,
  Interrupt-Controller, Timer und Board, damit der Kernel auf andere Hardware
  wechseln kann; Rust bleibt in den Userspace-Wrapper-Crates. Die
  Schnittstellen beschreibt
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **Jedes Objekt im Untyped-Speicher** (WS-UC) — die übrigen Arten ziehen in
  den Bereich ihres Untyped, Objekt-IDs werden 32-Bit-Wörter, und die
  Heap-Prüfung des Kernels entfällt
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **Der Rest der ABI von seL4** (WS-SX) — die Zustellung von Timeout-Faults,
  die Thread-Zustände von seL4, das Fehlerlabel als seL4-Code, die
  TCB-Invocations für Register und Konfiguration und die
  Domänen-Invocations, danach der Abschluss des Workstreams
- **Virtualisierung für Odo** (WS-VZ) — der Kernel auf EL2 (seit v0.38.18 bereits auf Kernen mit den Host-Erweiterungen), Gast-Adressräume unter Stage-2-Übersetzung
  (der Deskriptor ist in `SeLe4n/Kernel/Architecture/Stage2Descriptor/`
  modelliert), virtuelle CPUs, Gast-Exits, virtuelle Interrupts und Zeit sowie
  Geräte hinter einer Arm-SMMUv3, die der Kernel besitzt
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **Die Kernzahl beim Boot gelesen** — die Beweise gelten bereits für jede
  Zahl; die Deployments legen noch vier fest
- **Danach, in dieser Reihenfolge** — die über Einträge getragene Invariante
  (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  hierarchische Constant-Bandwidth-Server (WS-CB), ungecachter RAM für Geräte,
  die die Caches nicht beobachten (WS-UR), und eine bewiesene Zeitschranke für
  jeden Kernel-Eintritt (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## Aktueller Stand

| Attribut | Wert |
|----------|------|
| **Lean-Toolchain** | `v4.37.1` |
| **Rust-Crates** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (Userspace-Wrapper), `sele4n-hal` (die Hardwareschicht und das Image des Kernels), `sele4n-lean-runtime` (die freistehende Laufzeit, gegen die von Lean kompilierter Code linkt) und der Host-Test `sele4n-lean-boundary` |
| **Zielhardware** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Boot-Lanes** | Jede QEMU-Lane bootet zuerst das Raspberry-Pi-5-Image auf der Maschine `raspi5b` von [rpi5_machine](https://github.com/swva-technologies/rpi5_machine), dann das `virt`-Image auf QEMUs `virt`; `scripts/rpi5_bench.sh` bootet das Image aus der CI auf einem echten Board |
| **Workstreams** | Stand jedes offenen Workstreams: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md); Index und Schuldenregister: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **Audits** | [`docs/audits/`](../../../docs/audits/README.md) — die Artefakte des aktiven Audits; frühere Audits sind archiviert |
| **Codebase-Karte** | `codebase_map.json`, das maschinenlesbare Deklarationsinventar: nie committet; die CI veröffentlicht es bei jedem Push auf `main` als Artefakt `codebase-map` |

Die aktuelle Version und die Kennzahlen des Codes stehen im [englischen README](../../../README.md#current-state).

## Schnellstart

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` baut nur, was `Main.lean` und die Test-Executables erreichen; bauen
Sie vor dem Commit einer `.lean`-Datei ihr Modul namentlich
(`lake build <Module.Path>`). Der vollständige Ablauf steht in
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md), die Regeln für alle Mitwirkenden
in [`CLAUDE.md`](../../../CLAUDE.md).

## Dokumentation

| Hier beginnen | Danach |
|---------------|--------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — Ablauf, Validierung, PR-Checkliste | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — Spezifikation und Meilensteine |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — vollständiges Handbuch | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — Referenzsemantik von seL4 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — jede öffentliche Aussage, mit der Prüfung, die sie hält | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — jeder aufgeschobene Punkt, mit Verantwortlichem |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — Ablauf von Beiträgen | [`CHANGELOG.md`](../../../CHANGELOG.md) — Index der Einträge je Version in [`docs/changelog/`](../../../docs/changelog/) |

## Validierungsbefehle

```bash
./scripts/test_fast.sh      # Tier 0+1: hygiene + build
./scripts/test_smoke.sh     # + Tier 2: trace + negative-state
./scripts/test_full.sh      # + Tier 3: invariant surface anchors + Lean #check
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh  # + Tier 4: nightly determinism

./scripts/test_rust.sh                 # host Rust: build, tests, fmt, clippy
./scripts/test_aarch64_cross_build.sh  # the kernel HAL's real target

./scripts/test_qemu.sh                 # boot the image on raspi5b, then on virt
./scripts/test_qemu.sh --lean-kernel   # the Lean-linked images, on four cores
./scripts/test_qemu_release_console.sh # the silent release image hands its console over

./scripts/rpi5_bench.sh boot           # a real Raspberry Pi 5, from the computer beside it
```

Führen Sie vor jedem PR mindestens `test_smoke.sh` aus und `test_full.sh`, wenn
Sie Theoreme, Invarianten oder Tier-3-Anker ändern. Ein Tier stoppt bei seiner
ersten fehlschlagenden Prüfung; mit `--continue` sammeln Sie alle Fehler in
einem Durchlauf.

Nach jeder Änderung unter `rust/` führen Sie **beide** Rust-Lanes aus. Sie
decken disjunkte Hälften derselben Crate ab: Auf dem Host wird jeder
`#[cfg(target_arch = "aarch64")]`-Block entfernt, bevor rustc oder clippy ihn
sehen, sodass die Host-Lane die bedingten Blöcke, `asm!`-Stellen und
`.S`-Quellen nicht sieht, die den Großteil der HAL ausmachen. Die Cross-Lane
baut `sele4n-hal` für `aarch64-unknown-none-softfloat` in beiden Profilen,
prüft, dass die Assembler-Quellen wirklich assembliert wurden, lintet das
Cross-Ziel und disassembliert die Release-Objekte, um zu beweisen, dass sie
kein FP/SIMD-Register verwenden. Die QEMU-Lanes bauen rpi5_machine beim ersten
Einsatz an dem in `scripts/setup_rpi5_machine.sh` festgelegten Commit; eine
Lane, der eine Voraussetzung fehlt, meldet NOT RUN statt eines Erfolgs. Die
vollständige Liste steht in [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

Der Prüfstand steuert ein echtes Board, das vom Rechner daneben über das Netz
bootet, auf seiner Debug-UART ausgibt und über eine smarte Steckdose mit Strom
versorgt wird, sodass ein Lauf niemanden am Board braucht.
`scripts/rpi5_bench_host_setup.sh` richtet diesen Rechner einmal ein und
`scripts/rpi5_bench_eeprom.sh` den Bootloader des Boards; die Bedienung steht
am Anfang von `scripts/rpi5_bench.sh`. Ein Release-Build (ohne das HAL-Feature
`kernel_console`) gibt nichts aus und übergibt den Debug-Port des Boards an
ein Benutzerprogramm; jedes Test-Image ist der Debug-Build, der ihn behält.

## Architektur

seLe4n ist als geschichtete Verträge organisiert, jeder mit ausführbaren
Übergängen und maschinell geprüften Beweisen der Invariantenerhaltung:

```
┌──────────────────────────────────────────────────────────────────────┐
│   Kernel entries  (syscall, fault, interrupt, per-core timer tick)   │
│                 Kernel API  (SeLe4n/Kernel/API.lean)                 │
├──────────────┬─────────────┬────────────┬────────────────────────────┤
│  Scheduler   │  Capability │    IPC     │         Lifecycle          │
│   RunQueue   │  CSpace/CDT │  WaitRing  │          Untyped           │
│ SchedContext │             │  Donation  │           Retype           │
├──────────────┴─────────────┴────────────┴────────────────────────────┤
│         Information Flow  (Policy, Projection, Enforcement)          │
├──────────────────────────────────────────────────────────────────────┤
│ Architecture (VSpace, tables, TLB/cache, decode, AArch64 primitives) │
├──────────────────────────────────────────────────────────────────────┤
│         Concurrency  (locks, memory model, per-core state)           │
├──────────────────────────────────────────────────────────────────────┤
│                     Model  (Object, State, CDT)                      │
├──────────────────────────────────────────────────────────────────────┤
│             Foundations  (Prelude, Machine, MachineConfig)           │
├──────────────────────────────────────────────────────────────────────┤
│ Platform (Contract, Boot, Console, Sim, RPi5, QemuVirt)  ← bindings  │
├──────────────────────────────────────────────────────────────────────┤
│  Hardware layer (rust/sele4n-hal: boot, traps, GIC, MMU, SMP, image) │
└──────────────────────────────────────────────────────────────────────┘
```

## Quellcode-Struktur

```
SeLe4n/
├── Prelude.lean                 Typed identifiers, KernelM monad
├── Machine.lean                 Register file, memory, timer
├── Model/                       Object types, SystemState, object store, slot links, boot builder
├── Kernel/
│   ├── API.lean                 Unified public API + apiInvariantBundle
│   ├── *Entry.lean              Compiled syscall, fault, interrupt and per-core timer entries
│   ├── Scheduler/               Run queues, selection, domains, liveness (WCRT)
│   ├── SchedContext/            Scheduling contexts, seL4-MCS refills, SchedControl
│   ├── Capability/              CSpace operations, derivation tree, authority proofs
│   ├── IPC/                     Priority wait rings, donation, faults, cross-core IPC
│   ├── Lifecycle/               Untyped retype, carve and reset, thread suspend/resume
│   ├── Architecture/            VSpace (W^X), page tables, TLB/cache, decode, AArch64 primitives
│   ├── InformationFlow/         N-domain policy, projection, enforcement, NI proofs
│   ├── Concurrency/             Lock model, memory model, per-core runtime
│   └── CrossSubsystem.lean      Cross-subsystem invariant composition
├── Platform/
│   ├── Contract.lean            PlatformBinding typeclass and boundary contracts
│   ├── Boot.lean, Boot/         Boot sequence: root server, initial threads, IRQ nodes
│   ├── FFI.lean                 The Lean side of the HAL boundary
│   ├── Console.lean             Console binding: kept (debug build) or handed over (release)
│   ├── Exerciser.lean, Exerciser/  The allocation exerciser's deployment (QEMU heap gate)
│   ├── Sim/                     Simulation platform (permissive contracts for testing)
│   ├── RPi5/                    Raspberry Pi 5 (BCM2712, GIC-400, MMIO, boot VSpace)
│   └── QemuVirt/                QEMU `virt` binding and boot entry
├── Testing/                     Test harness, state builder, invariant checks, censuses
Main.lean                        Executable entry point
tests/                           Executable test suites + fixtures
rust/                            sele4n-types, sele4n-abi, sele4n-sys, sele4n-hal, sele4n-lean-runtime, sele4n-lean-boundary
```

Jedes Subsystem folgt der **Operations/Invariant-Trennung**: Übergänge in
`Operations.lean`, Beweise in `Invariant.lean`. Das vereinheitlichte
`apiInvariantBundle` fasst alle Subsystem-Invarianten zu einer einzigen
Beweisverpflichtung zusammen. Die Subsystemkarte ist
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5; das vollständige Inventar pro
Datei steht in der Codebase-Karte.

## Vergleich mit seL4

| Merkmal | seL4 | seLe4n |
|---------|------|--------|
| **Systemaufruf-ABI** | MCS-Aufrufe, Invocation-Labels, Fehler- und Fault-Nutzlasten | Dieselben Aufrufe, dieselbe Nummerierung und per Label gewählte Invocations, Zeile für Zeile durch die Konformitätstabelle an seL4 17.0.0 gehalten, und die Nutzlastwörter der Fehler von seL4; das Fehlerlabel als seL4-Code und die verbleibenden Invocations sind Zeilen von WS-SX |
| **Scheduling** | MCS-Scheduling-Kontexte mit Sporadic-Server-Refills | Dieselbe Refill-Engine, mit bewiesener Erhaltungsinvariante und der Schranke von einem Budget pro Fenster (`refill_window_bound`); ein hierarchischer CBS mit EDF-Wurzel ist geplant (WS-CB) |
| **Passive Server** | SchedContext-Spende | Verifizierte Spende mit der Invariante `donationChainAcyclic` |
| **IPC** | Eine Warteschlange pro Endpoint, über die TCBs verkettet | Dieselbe Form: ein Warte-Ring pro Endpoint mit dem Zustandsbit von seL4, über die TCBs verkettet und nach Priorität geordnet wie in seL4-MCS, mit Entfernen in O(1) an jeder Position und bewiesener Übereinstimmung der Verweise mit einer Geister-Warteschlange |
| **Informationsfluss** | Intransitive Nichtinterferenz zwischen den Partitionen eines konfigurierten Systems | Konfigurierbare Richtlinie mit N Domänen, eine durch `enforcementBoundaryExtended_count` festgelegte Durchsetzungsgrenze, ein Nichtinterferenz-Theorem pro Schritt und ein capability-gesteuerter Audit-Pfad für jede genehmigte Deklassifizierung |
| **Beschränkte Latenz** | Keine formale WCRT-Schranke | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, bewiesen über die Liveness-Module |
| **Objektspeicher** | Objekte an physischen Adressen, im Speicher ihres Untyped | Ein nach Objekt-ID indiziertes Array: Lesen oder Schreiben ist eine Zelle; CNodes sind flache Slot-Arrays wie in seL4; Threads, Endpoints, Notifications, Replies, Scheduling-Kontexte und CNodes werden im Bereich ihres Untyped gebaut, die übrigen Arten folgen in WS-UC |
| **Speicher-Mapping** | W^X vom Kernel nicht erzwungen | W^X pro Frame als Invariante erzwungen; Speichertyp-Prüfungen lehnen einen ungecachten Alias von RAM ab |
| **Beweise** | Isabelle/HOL, über den C-Code per Verfeinerung | Lean 4, neben den ausführbaren Übergängen; null sorry/axiom (Anzahl in der Tabelle oben) |
| **Plattform** | HAL auf C-Ebene | Typklasse `PlatformBinding` mit typisierten Grenzverträgen; eine Hardwareschicht in Rust, deren Befehle nach Lean wandern (`AArch64Primitives`) |

## Lizenz und Drittanbieter-Attributionen

seLe4n selbst steht unter der GNU General Public License v3.0 oder später
(GPLv3+); den vollständigen Text enthält [`LICENSE`](../../../LICENSE).
Build-Abhängigkeiten von Drittanbietern (`cc`, `find-msvc-tools`, `shlex`, alle
doppelt lizenziert unter `MIT OR Apache-2.0`) werden unter der MIT-Option
verwendet; ihre ursprünglichen Copyright- und Erlaubnisvermerke sind wörtlich in
[`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md) wiedergegeben. Das
Kernel-Binary enthält keinen zur Laufzeit gelinkten Drittanbietercode — der HAL
ist `#![no_std]` und verwendet nur `core::*`.

Ausgenommen sind die Userspace-Crates `sele4n-types`, `sele4n-abi` und `sele4n-sys` unter `rust/`:
Sie und Beiträge zu ihnen stehen unter der MIT-Lizenz.

---

> Dieses Dokument ist eine Übersetzung der [englischen README](../../../README.md).
> Bei Abweichungen ist die englische Fassung maßgeblich.
