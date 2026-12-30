<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="Logo seLe4n" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Sécurité" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="Licence" /></a>
</p>

<p align="center">
  Un micro-noyau écrit en Lean 4 avec des preuves vérifiées par machine,
  inspiré de l'architecture <a href="https://sel4.systems">seL4</a>. Première cible matérielle :
  <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    Conçu avec soin grâce à :
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>TRAITEZ CE KERNEL EN CONSÉQUENCE</strong>
  </div>
</p>

<p align="center">
  <a href="../../../README.md">English</a> ·
  <a href="../zh-CN/README.md">简体中文</a> ·
  <a href="../es/README.md">Español</a> ·
  <a href="../ja/README.md">日本語</a> ·
  <a href="../ko/README.md">한국어</a> ·
  <a href="../ar/README.md">العربية</a> ·
  <strong>Français</strong> ·
  <a href="../pt-BR/README.md">Português</a> ·
  <a href="../ru/README.md">Русский</a> ·
  <a href="../de/README.md">Deutsch</a> ·
  <a href="../hi/README.md">हिन्दी</a> ·
  <a href="../uk/README.md">Українська</a>
</p>

---

## Qu'est-ce que seLe4n ?

seLe4n est un micro-noyau conçu de zéro en Lean 4. Chaque transition du noyau
est une fonction pure exécutable, et chaque invariant est vérifié par le noyau
de Lean : la surface de preuve de production compte zéro `sorry` et zéro
`axiom`. Ce même code Lean est compilé en code natif et lié, avec une petite
couche matérielle, à l'image du noyau qui démarre sur la cible. Cette couche
est aujourd'hui écrite en Rust et passe en Lean (voir « Travaux en cours »
ci-dessous).

Le projet conserve le modèle de sécurité par capacités de seL4 et, de plus en
plus, l'ABI de seL4 visible par l'utilisateur, tout en utilisant Lean pour en
prouver davantage et le durcir là où seL4 laisse une lacune. La spécification
complète est [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) ; les
points ci-dessous y renvoient.

### L'ABI de seL4

- **Les appels système de seL4-MCS** — les onze appels MCS (`Call` … `Yield`),
  numérotés dans `x7` comme seL4 les numérote ; l'opération est choisie à partir
  de l'appel, du type de la capacité invoquée et de l'étiquette du message
  (`Syscall.selectOperation`), comme dans seL4
- **Les charges d'erreur et de faute de seL4** — `LookupFault`, les mots de
  charge de la trame d'erreur dans l'ordre des registres de message de seL4,
  les fautes de capacité côté réception, l'état `Restart`, les arguments de
  capacité passés comme capacités supplémentaires, et la garde portée par la
  capacité avec un seul `resolveAddressBits`
- **Les invocations de seL4** — CNode, retype et remise à zéro d'untyped,
  cadre et table de pages, contrôle et pool d'ASID (suppression du pool
  comprise), maintenance des caches et `GetAddress`, IRQ, les invocations de
  contexte d'ordonnancement, et les invocations de TCB de priorité, d'espace
  d'adressage, de tampon IPC, de suspension, de reprise, de notification et
  d'endpoint de délai, aux étiquettes de seL4, chacune vérifiant le droit que
  vérifie seL4 (ou aucun, là où seL4 n'en vérifie aucun). Une ligne par appel
  système et par étiquette d'invocation de seL4, avec l'état dans seLe4n, forme
  la table de conformité
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean),
  vérifiée contre le noyau par `sel4LabelRows_agree`
- Le reste du travail sur l'ABI de seL4 est le flux de travail actif WS-SX :
  les états de thread de seL4, la livraison des fautes de délai (l'emplacement
  du gestionnaire de délai et `TCB_SetTimeoutEndpoint` sont en place),
  l'étiquette d'erreur comme code de seL4, et les invocations de TCB et de
  domaine restantes. Ses lignes sont dans
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### Ordonnancement et temps réel

- **Contextes d'ordonnancement comme capacités** — le temps CPU est un objet
  noyau. Un `SchedContext` porte le budget, la période et les recharges de
  seL4-MCS, se configure via l'autorité `SchedControl` du cœur et se lie aux
  threads par des capacités ; ses invariants (`budgetWithinBounds`,
  `refillsConserved`) font partie du faisceau de premier niveau. L'isolation de
  bande passante est `refill_window_bound` : un contexte ne consomme pas plus
  que son budget dans toute fenêtre d'une période, la garantie à fenêtre
  glissante de seL4-MCS. Un ordonnanceur hiérarchique à bande passante
  constante avec une racine EDF, qui ajoute la réciproque (un serveur admis
  reçoit son budget à chaque fenêtre), est le flux de travail prévu WS-CB
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **Serveurs passifs** — un serveur s'exécute sur le contexte d'ordonnancement
  que son client lui donne pendant l'IPC ; `donationChainAcyclic` exclut les
  donations circulaires
- **Ordonnancement en temps constant** — une file d'attente par domaine et
  priorité avec une table de bits, comme dans seL4 : choisir, insérer et retirer
  un thread prennent un nombre fixe d'étapes, et le choix est prouvé être le plus
  prioritaire (`chooseThreadEffectiveOnCore_selects_highest`)
- **Latence bornée** — une borne paramétrique du temps de réponse au pire cas,
  `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, avec une forme par cœur), prouvée sur
  les modules de `SeLe4n/Kernel/Scheduler/Liveness/`

### Objets noyau et mémoire

- **Objets taillés dans la mémoire untyped** — le retype taille un objet dans
  la région d'une capacité untyped, et la remise à zéro d'un untyped est celle
  de seL4 (elle efface la région de façon préemptible avant le retype suivant
  d'une capacité sans enfant). Les threads, endpoints, notifications, replies,
  contextes d'ordonnancement et CNodes sont construits dans la plage même de
  leur untyped (`carvesIntoRange`), si bien que leur taille ne prend rien au
  tas du noyau ; y amener les autres sortes et retirer le contrôle de tas du
  noyau (`CarveRequest.heapAdmitted`) est le reste du flux de travail actif
  WS-UC
- **Une entrée du noyau n'alloue rien** — les entrées compilées d'appel
  système, de faute et d'interruption ne font aucune allocation sur le tas ; la
  taille d'un retype alloue au plus les cellules du nouvel objet, et aucune pour
  une sorte construite dans la plage de son untyped. La porte de tas QEMU
  (`scripts/test_qemu_heap_allocations_per_syscall.sh`) mesure chaque entrée
  sur l'image démarrée et échoue sur tout autre compte
- **Structures de données** — le magasin d'objets est un tableau indexé par
  identifiant d'objet (`ObjectStore`), si bien qu'une lecture ou une écriture
  touche une seule cellule ; les mappages de chaque espace d'adressage résident
  dans ses tables de traduction, que le noyau parcourt et écrit en place ; un
  CNode est un tableau plat de `2^radix` emplacements, comme dans seL4 ; les
  files d'exécution, les files d'endpoint et de notification et les attentes
  de réponse sont des anneaux chaînés à travers les TCB, chacun avec une file
  abstraite fantôme dont l'accord avec les liens est prouvé. Un endpoint est
  un anneau d'attente avec le bit d'état de seL4 (ce sont les émetteurs ou les
  récepteurs qui attendent), et les attentes sont rangées par priorité, comme
  dans seL4-MCS (`WaitRing.insertByPriority`)
- **Vérifier avant d'écrire** — une opération du noyau décide de chaque refus
  avant sa première écriture, si bien qu'un appel refusé ne change rien et que
  le noyau compilé ne retient jamais l'ancien état à travers une écriture ; la
  porte de rétention d'état (`tests/StateHoldGate.lean`) refuse toute
  rétention de ce genre
- **Arbre de dérivation des capacités chaîné par les emplacements** — chaque
  emplacement porte ses liens parent, premier enfant et frère (la base de
  mappage de seL4), dont l'accord avec l'arbre est prouvé ; la suppression, la
  révocation (la boucle `cteRevoke` de seL4) et le transfert d'emplacement
  parcourent les liens
- **VSpace** — tables de pages ARMv8 avec W^X imposé par cadre et contrôles du
  type de mémoire qui refusent un alias non mis en cache de la RAM

### Sécurité et vérification

- **Flux d'information à N domaines** — politiques de flux paramétrées sur un
  nombre quelconque de domaines de sécurité ; une frontière d'application dont
  la longueur est épinglée par `enforcementBoundaryExtended_count` (et par
  `enforcementBoundaryPerCore_count` pour la frontière par cœur) ; un théorème
  de non-interférence pour chaque constructeur de `NonInterferenceStep` (les
  flux passant par les écritures du noyau dans les tampons IPC ne sont pas
  encore couverts : voir
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4) ; et une
  piste d'audit de déclassification bornée et fail-closed, lue via une capacité
  `auditTrail`
- **Couche de preuve composée** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) conjoint le faisceau
  d'invariants de chaque sous-système (ordonnanceur, capacités, IPC et son
  couplage à l'ordonnanceur, cycle de vie, VSpace,
  inter-sous-systèmes, cohérence TLB et cache d'instructions, shootdown TLB,
  journal d'audit de déclassification, et accord de chaque structure chaînée
  avec son fantôme) en une seule obligation portée du démarrage à travers
  chaque opération
- **Multicœur** — ordonnancement par cœur, IPC et réveil inter-cœurs, et
  shootdown TLB par voies propres à chaque initiateur ; chaque entrée du noyau
  s'exécute sous un unique ticket lock, comme le noyau SMP de seL4 sous son
  grand verrou. Les preuves valent pour tout nombre de cœurs jusqu'à
  `maxCoreCount` (`numCores_pos`, `numCores_le_max`), et les deux déploiements
  tournent sur quatre cœurs ; le flux de travail d'achèvement SMP (WS-SM) est
  en cours
- **Démarrage depuis un constructeur vérifié** — le démarrage construit l'état
  initial par des opérations `Builder` sur un `IntermediateState`, chacune
  portant les témoins d'invariants de l'état, puis installe l'état construit ;
  les contrôles de démarrage refusent une configuration de plateforme qui les
  violerait

## Travaux en cours

Chaque point ci-dessous changera quelque chose que dit ce README. L'état est
dans [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
et [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

- **La couche matérielle passe en Lean** — les instructions système du noyau
  deviennent des primitives en ligne du C que génère Lean
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean` ; pour l'instant la
  maintenance du TLB et l'indice de cœur), et le démarrage calcule ses tables
  de traduction en Lean (`BootTranslation.lean`). Le but est une image du noyau
  sans Rust, derrière des interfaces d'architecture, de contrôleur
  d'interruptions, de minuterie et de carte, pour que le noyau puisse passer à
  d'autres matériels ; Rust reste dans les crates d'enveloppes en espace
  utilisateur. Les interfaces sont décrites dans
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **Tout objet en mémoire untyped** (WS-UC) — les autres sortes passent dans la
  plage de leur untyped, les identifiants d'objet deviennent des mots de
  32 bits, et le contrôle de tas du noyau est retiré
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **Le reste de l'ABI de seL4** (WS-SX) — la livraison des fautes de délai,
  les états de thread de seL4, l'étiquette d'erreur comme code de seL4, les
  invocations de TCB de registres et de configuration et celles de domaine,
  puis la clôture du flux de travail
- **La virtualisation pour Odo** (WS-VZ) — le noyau en EL2 (déjà depuis v0.38.18 sur les cœurs dotés des extensions d'hôte), des espaces d'adressage invités sous traduction
  d'étage 2 (le descripteur est modélisé dans
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/`), des CPU virtuels, les
  sorties de l'invité, les interruptions et le temps virtuels, et des
  périphériques derrière un SMMUv3 Arm que possède le noyau
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **Le nombre de cœurs lu au démarrage** — les preuves valent déjà pour tout
  nombre ; les déploiements en fixent encore quatre
- **Ensuite, dans cet ordre** — l'invariant porté d'une entrée à l'autre
  (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  les serveurs hiérarchiques à bande passante constante (WS-CB), la RAM non
  mise en cache pour les périphériques qui n'espionnent pas les caches (WS-UR)
  et une borne de temps prouvée pour chaque entrée du noyau (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## État actuel

| Attribut | Valeur |
|----------|--------|
| **Chaîne d'outils Lean** | `v4.37.1` |
| **Crates Rust** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (enveloppes en espace utilisateur), `sele4n-hal` (la couche matérielle et l'image du noyau), `sele4n-lean-runtime` (le runtime autonome contre lequel se lie le code compilé par Lean), et le test hôte `sele4n-lean-boundary` |
| **Matériel cible** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Voies de démarrage** | Chaque voie QEMU démarre d'abord l'image Raspberry Pi 5 sur la machine `raspi5b` de [rpi5_machine](https://github.com/swva-technologies/rpi5_machine), puis l'image `virt` sur la machine `virt` de QEMU ; `scripts/rpi5_bench.sh` démarre l'image de la CI sur une vraie carte |
| **Flux de travail** | État de chaque flux de travail ouvert : [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md) ; index et registre de dette : [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **Audits** | [`docs/audits/`](../../../docs/audits/README.md) — les artefacts de l'audit actif ; les audits antérieurs sont archivés |
| **Carte de la base de code** | `codebase_map.json`, l'inventaire des déclarations lisible par machine : jamais versionné ; la CI le publie à chaque push sur `main` comme artefact `codebase-map` |

La version actuelle et les chiffres du code figurent dans le [README anglais](../../../README.md#current-state).

## Démarrage rapide

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` ne construit que ce qu'atteignent `Main.lean` et les exécutables
de test ; avant de valider un fichier `.lean`, construisez son module par son
nom (`lake build <Module.Path>`). Le flux de travail complet est dans
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md), et les règles que suit chaque
contributeur sont dans [`CLAUDE.md`](../../../CLAUDE.md).

## Documentation

| Commencer ici | Ensuite |
|---------------|---------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — flux de travail, validation, liste de contrôle des PR | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — spécification et jalons |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — manuel complet | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — sémantique de référence de seL4 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — chaque affirmation publique, avec le contrôle qui la tient | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — chaque élément différé, avec un responsable |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — mécanique de contribution | [`CHANGELOG.md`](../../../CHANGELOG.md) — index des entrées par version dans [`docs/changelog/`](../../../docs/changelog/) |

## Commandes de validation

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

Exécutez au moins `test_smoke.sh` avant toute PR, et `test_full.sh` lorsque
vous modifiez des théorèmes, des invariants ou des ancres de Tier 3. Un tier
s'arrête à son premier contrôle en échec ; passez `--continue` pour collecter
tous les échecs en une passe.

Après tout changement sous `rust/`, exécutez **les deux** voies Rust. Elles
couvrent des moitiés disjointes de la même crate : sur l'hôte, chaque bloc
`#[cfg(target_arch = "aarch64")]` est retiré avant que rustc ou clippy ne le
voie, si bien que la voie hôte ne voit pas les blocs conditionnels, les sites
`asm!` et les sources `.S` qui forment l'essentiel du HAL. La voie croisée
construit `sele4n-hal` pour `aarch64-unknown-none-softfloat` dans les deux
profils, vérifie que les sources assembleur ont bien été assemblées, analyse la
cible croisée et désassemble les objets release pour prouver qu'ils n'utilisent
aucun registre FP/SIMD. Les voies QEMU construisent rpi5_machine au commit
épinglé dans `scripts/setup_rpi5_machine.sh` au premier usage ; une voie dont
un prérequis manque est signalée NOT RUN plutôt que réussie. La liste complète
est dans [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

Le banc pilote une vraie carte qui démarre par le réseau depuis l'ordinateur
voisin, écrit sur son UART de débogage et est alimentée par une prise
connectée, si bien qu'une exécution n'a besoin de personne près de la carte.
`scripts/rpi5_bench_host_setup.sh` prépare cet ordinateur une fois et
`scripts/rpi5_bench_eeprom.sh` le chargeur d'amorçage de la carte ; le mode
d'emploi est en tête de `scripts/rpi5_bench.sh`. Une compilation de release
(sans la fonctionnalité `kernel_console` du HAL) n'écrit rien et remet le port
de débogage de la carte à un programme utilisateur ; chaque image de test est
la compilation de débogage, qui le garde.

## Architecture

seLe4n est organisé en contrats en couches, chacun avec des transitions
exécutables et des preuves de préservation d'invariants vérifiées par machine :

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

## Structure du code source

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

Chaque sous-système suit la **séparation Operations/Invariant** : les
transitions dans `Operations.lean`, les preuves dans `Invariant.lean`. Le
`apiInvariantBundle` unifié agrège tous les invariants des sous-systèmes en une
seule obligation de preuve. La carte des sous-systèmes est
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5 ; pour l'inventaire complet
par fichier, voir la carte de la base de code.

## Comparaison avec seL4

| Caractéristique | seL4 | seLe4n |
|-----------------|------|--------|
| **ABI des appels système** | Appels MCS, étiquettes d'invocation, charges d'erreur et de faute | Les mêmes appels, la même numérotation et des invocations choisies par étiquette, tenus ligne par ligne à seL4 17.0.0 par la table de conformité, et les mots de charge d'erreur de seL4 ; l'étiquette d'erreur comme code de seL4 et les invocations restantes sont des lignes de WS-SX |
| **Ordonnancement** | Contextes d'ordonnancement MCS avec recharges de serveur sporadique | Le même moteur de recharge, avec son invariant de conservation et la borne d'un budget par fenêtre (`refill_window_bound`) prouvés ; un CBS hiérarchique à racine EDF est prévu (WS-CB) |
| **Serveurs passifs** | Donation de SchedContext | Donation vérifiée avec l'invariant `donationChainAcyclic` |
| **IPC** | Une file par endpoint, chaînée à travers les TCB | La même forme : un anneau d'attente par endpoint avec le bit d'état de seL4, chaîné à travers les TCB et rangé par priorité comme dans seL4-MCS, avec retrait en O(1) depuis toute position et l'accord des liens avec une file fantôme prouvé |
| **Flux d'information** | Non-interférence intransitive entre les partitions d'un système configuré | Politique configurable à N domaines, frontière d'application épinglée par `enforcementBoundaryExtended_count`, un théorème de non-interférence par étape et une piste d'audit contrôlée par capacité pour chaque déclassification autorisée |
| **Latence bornée** | Aucune borne WCRT formelle | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, prouvée sur les modules de vivacité |
| **Magasin d'objets** | Objets à des adresses physiques, dans la mémoire de leur untyped | Un tableau indexé par identifiant d'objet : une lecture ou une écriture est une cellule ; les CNodes sont des tableaux plats d'emplacements comme dans seL4 ; threads, endpoints, notifications, replies, contextes d'ordonnancement et CNodes sont construits dans la plage de leur untyped, et les autres sortes suivent dans WS-UC |
| **Mappage mémoire** | W^X non imposé par le noyau | W^X imposé par cadre comme invariant ; les contrôles du type de mémoire refusent un alias non mis en cache de la RAM |
| **Preuves** | Isabelle/HOL, sur le C par raffinement | Lean 4, co-localisées avec les transitions exécutables ; zéro sorry/axiom (nombre dans le tableau ci-dessus) |
| **Plateforme** | HAL au niveau C | Classe de types `PlatformBinding` avec contrats de frontière typés ; une couche matérielle en Rust dont les instructions passent en Lean (`AArch64Primitives`) |

## Licence et attributions tierces

seLe4n lui-même est distribué sous la GNU General Public License v3.0 ou
ultérieure (GPLv3+) ; voir [`LICENSE`](../../../LICENSE) pour le texte intégral.
Les dépendances de compilation tierces (`cc`, `find-msvc-tools`, `shlex`, toutes
sous double licence `MIT OR Apache-2.0`) sont utilisées sous l'option MIT ;
leurs avis de copyright et de permission d'origine sont reproduits à
l'identique dans [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md).
Aucun code tiers lié à l'exécution n'est présent dans le binaire du noyau — le
HAL est `#![no_std]` et n'utilise que `core::*`.

Font exception les crates de l'espace utilisateur `sele4n-types`, `sele4n-abi` et `sele4n-sys`,
dans `rust/` : elles sont sous licence MIT, ainsi que les contributions qui leur sont apportées.

---

> Ce document est une traduction du [README anglais](../../../README.md).
> En cas de divergence, la version anglaise fait foi.
