<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Security" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="License" /></a>
</p>

<p align="center">
  Un microkernel escrito en Lean 4 con demostraciones verificadas por máquina,
  inspirado en la arquitectura de <a href="https://sel4.systems">seL4</a>. Primer objetivo de hardware:
  <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    Creado cuidadosamente con la ayuda de:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>TRATE ESTE KERNEL EN CONSECUENCIA</strong>
  </div>
</p>

<p align="center">
  <a href="../../../README.md">English</a> ·
  <a href="../zh-CN/README.md">简体中文</a> ·
  <strong>Español</strong> ·
  <a href="../ja/README.md">日本語</a> ·
  <a href="../ko/README.md">한국어</a> ·
  <a href="../ar/README.md">العربية</a> ·
  <a href="../fr/README.md">Français</a> ·
  <a href="../pt-BR/README.md">Português</a> ·
  <a href="../ru/README.md">Русский</a> ·
  <a href="../de/README.md">Deutsch</a> ·
  <a href="../hi/README.md">हिन्दी</a> ·
  <a href="../uk/README.md">Українська</a>
</p>

---

## ¿Qué es seLe4n?

seLe4n es un micronúcleo construido desde cero en Lean 4. Cada transición del
núcleo es una función pura ejecutable, y cada invariante lo comprueba el núcleo
de Lean: la superficie de pruebas de producción tiene cero `sorry` y cero
`axiom`. El mismo código Lean se compila a código nativo y se enlaza, junto con
una pequeña capa de hardware, en la imagen del núcleo que arranca en el
objetivo. Esa capa está hoy escrita en Rust y se está trasladando a Lean (véase
«Trabajo en curso», más abajo).

El proyecto conserva el modelo de seguridad basado en capacidades de seL4 y,
cada vez más, la ABI de seL4 visible para el usuario, a la vez que usa Lean para
demostrar más sobre ella y endurecerla donde seL4 deja un hueco. La
especificación completa es [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md);
los puntos siguientes remiten a ella.

### La ABI de seL4

- **Las llamadas al sistema de seL4-MCS** — las once llamadas MCS (`Call` …
  `Yield`), numeradas en `x7` como las numera seL4; la operación se elige a
  partir de la llamada, el tipo de la capacidad invocada y la etiqueta del
  mensaje (`Syscall.selectOperation`), como en seL4
- **Las cargas de error y de fallo de seL4** — `LookupFault`, las palabras de
  carga de la trama de error en el orden de registros de mensaje de seL4, los
  fallos de capacidad del lado receptor, el estado `Restart`, los argumentos de
  capacidad pasados como capacidades adicionales, y la guarda guardada en la
  capacidad con un único `resolveAddressBits`
- **Las invocaciones de seL4** — CNode, retype y reinicio de untyped, marco y
  tabla de páginas, control y pool de ASID (incluido el borrado del pool),
  mantenimiento de caché y `GetAddress`, IRQ, las invocaciones de contexto de
  planificación y las invocaciones de TCB de prioridad, espacio de
  direcciones, búfer IPC, suspensión, reanudación, notificación y endpoint de
  timeout, con las etiquetas de seL4, cada una comprobando el derecho que
  comprueba seL4 (o ninguno, donde seL4 no comprueba ninguno). Una fila por
  llamada al sistema y etiqueta de invocación de seL4, con el estado en
  seLe4n, forma la tabla de conformidad
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean),
  que `sel4LabelRows_agree` comprueba contra el núcleo
- El resto del trabajo sobre la ABI de seL4 es el flujo de trabajo activo
  WS-SX: los estados de hilo de seL4, la entrega de fallos de timeout (la
  ranura del manejador de timeout y `TCB_SetTimeoutEndpoint` ya están), la
  etiqueta de error como código de seL4, y las invocaciones de TCB y de
  dominio que faltan. Sus filas están en
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### Planificación y tiempo real

- **Contextos de planificación como capacidades** — el tiempo de CPU es un
  objeto del núcleo. Un `SchedContext` contiene el presupuesto, el periodo y las
  recargas de seL4-MCS, se configura mediante la autoridad `SchedControl` del
  núcleo de CPU y se vincula a los hilos mediante capacidades; sus invariantes
  (`budgetWithinBounds`, `refillsConserved`) forman parte del conjunto de nivel
  superior. El aislamiento de ancho de banda es `refill_window_bound`: un
  contexto no ejecuta más que su presupuesto en ninguna ventana de un periodo,
  la garantía de ventana deslizante de seL4-MCS. Un planificador jerárquico de
  ancho de banda constante con raíz EDF, que añade la recíproca (un servidor
  admitido recibe su presupuesto en cada ventana), es el flujo de trabajo
  previsto WS-CB
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **Servidores pasivos** — un servidor se ejecuta con el contexto de
  planificación que su cliente le dona durante el IPC; `donationChainAcyclic`
  excluye las donaciones circulares
- **Planificación en tiempo constante** — una cola de listos por dominio y
  prioridad con un mapa de bits, como en seL4: elegir, encolar y quitar un hilo
  cuesta un número fijo de pasos, y se demuestra que el elegido es el de mayor
  prioridad (`chooseThreadEffectiveOnCore_selects_highest`)
- **Latencia acotada** — una cota paramétrica del tiempo de respuesta en el peor
  caso, `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, con una forma por núcleo), demostrada
  sobre los módulos de `SeLe4n/Kernel/Scheduler/Liveness/`

### Objetos del núcleo y memoria

- **Objetos tallados en memoria untyped** — el retype talla un objeto en la
  región de una capacidad untyped, y el reinicio de un untyped es el de seL4
  (borra la región de forma interrumpible antes del siguiente retype de una
  capacidad sin hijos). Los hilos, endpoints, notificaciones, replies,
  contextos de planificación y CNodes se construyen dentro del propio rango de
  su untyped (`carvesIntoRange`), así que su tallado no usa el heap del
  núcleo; llevar allí las demás clases y retirar la comprobación de heap del
  núcleo (`CarveRequest.heapAdmitted`) es el resto del flujo de trabajo activo
  WS-UC
- **Una entrada al núcleo no asigna nada** — las entradas compiladas de
  llamada al sistema, fallo e interrupción no hacen ninguna asignación en el
  heap; el tallado de un retype asigna como mucho las celdas del nuevo objeto,
  y ninguna para una clase construida en el rango de su untyped. La puerta de
  heap de QEMU (`scripts/test_qemu_heap_allocations_per_syscall.sh`) mide cada
  entrada en la imagen arrancada y falla ante cualquier otro recuento
- **Estructuras de datos** — el almacén de objetos es un arreglo indexado por
  identificador de objeto (`ObjectStore`), así que una lectura o escritura toca
  una sola celda; los mapeos de cada espacio de direcciones viven en sus tablas
  de traducción, que el núcleo recorre y escribe en su sitio; un CNode es un
  arreglo plano de `2^radix` ranuras, como en seL4; las colas de ejecución, las
  colas de endpoint y de notificación y las esperas de respuesta son anillos
  enlazados a través de los TCB, cada uno con una cola abstracta fantasma cuyo
  acuerdo con los enlaces está demostrado. Un endpoint es un anillo de espera
  con el bit de estado de seL4 (esperan emisores o receptores), y los que
  esperan se ordenan por prioridad, como en seL4-MCS
  (`WaitRing.insertByPriority`)
- **Comprobar antes de escribir** — una operación del núcleo decide todo
  rechazo antes de su primera escritura, así que una llamada rechazada no
  cambia nada y el núcleo compilado nunca retiene el estado anterior a través
  de una escritura; la puerta de retención de estado
  (`tests/StateHoldGate.lean`) rechaza cualquier retención así
- **Árbol de derivación de capacidades enlazado por las ranuras** — cada ranura
  guarda sus enlaces de padre, primer hijo y hermano (la base de datos de mapeo
  de seL4), cuyo acuerdo con el árbol está demostrado; el borrado, la
  revocación (el bucle `cteRevoke` de seL4) y la transferencia de ranuras
  recorren los enlaces
- **VSpace** — tablas de páginas ARMv8 con W^X impuesto por marco y
  comprobaciones del tipo de memoria que rechazan un alias sin caché de la RAM

### Seguridad y verificación

- **Flujo de información de N dominios** — políticas de flujo parametrizadas
  sobre cualquier número de dominios de seguridad; una frontera de aplicación
  cuya longitud fija `enforcementBoundaryExtended_count` (y
  `enforcementBoundaryPerCore_count` para la frontera por núcleo); un teorema
  de no interferencia para cada constructor de `NonInterferenceStep` (los
  flujos a través de las escrituras del núcleo en los búferes IPC aún no están
  cubiertos: véase
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4); y una
  traza de auditoría de desclasificación acotada y fail-closed, leída mediante
  una capacidad `auditTrail`
- **Capa de pruebas compuesta** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) une el conjunto de invariantes
  de cada subsistema (planificador, capacidades, IPC y su acoplamiento con el
  planificador, ciclo de vida, VSpace, entre
  subsistemas, coherencia de TLB y de caché de instrucciones, shootdown de TLB,
  registro de auditoría de desclasificación, y el acuerdo de cada estructura
  enlazada con su fantasma) en una única obligación que se mantiene desde el
  arranque a través de cada operación
- **Multinúcleo** — planificación por núcleo, IPC y despertar entre núcleos,
  y shootdown de TLB en carriles por iniciador; cada entrada al núcleo corre
  bajo un único ticket lock, como el núcleo SMP de seL4 corre bajo su gran
  cerrojo. Las pruebas valen para cualquier número de núcleos hasta
  `maxCoreCount` (`numCores_pos`, `numCores_le_max`), y ambos despliegues usan
  cuatro núcleos; el flujo de trabajo de finalización SMP (WS-SM) está en
  curso
- **Arranque desde un constructor comprobado** — el arranque construye el
  estado inicial mediante operaciones `Builder` sobre un `IntermediateState`,
  cada una con los testigos de invariantes del estado, y luego instala el
  estado construido; las comprobaciones de arranque rechazan una configuración
  de plataforma que los rompería

## Trabajo en curso

Cada punto siguiente cambiará algo de lo que dice este README. El estado está
en [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
y [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

- **La capa de hardware pasa a Lean** — las instrucciones de sistema del
  núcleo se convierten en primitivas en línea del C que genera Lean
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`; por ahora el
  mantenimiento de TLB y el índice de núcleo), y el arranque calcula sus tablas
  de traducción en Lean (`BootTranslation.lean`). El objetivo es una imagen del
  núcleo sin Rust, detrás de interfaces de arquitectura, controlador de
  interrupciones, temporizador y placa, para que el núcleo pueda pasar a otro
  hardware; Rust queda en las crates de envoltorios en espacio de usuario. Las
  interfaces se describen en
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **Todo objeto en memoria untyped** (WS-UC) — las demás clases pasan al rango
  de su untyped, los identificadores de objeto pasan a palabras de 32 bits y
  se retira la comprobación de heap del núcleo
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **El resto de la ABI de seL4** (WS-SX) — la entrega de fallos de timeout, los
  estados de hilo de seL4, la etiqueta de error como código de seL4, las
  invocaciones de TCB de registros y configuración y las de dominio, y luego el
  cierre del flujo de trabajo
- **Virtualización para Odo** (WS-VZ) — el núcleo en EL2 (ya desde v0.38.18 en los núcleos con las extensiones de anfitrión), espacios de direcciones de invitado bajo
  traducción de etapa 2 (el descriptor está modelado en
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/`), CPU virtuales, salidas del
  invitado, interrupciones y tiempo virtuales, y dispositivos detrás de un
  SMMUv3 de Arm propiedad del núcleo
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **El número de núcleos leído en el arranque** — las pruebas ya valen para
  cualquier número; los despliegues aún fijan cuatro
- **Después, en este orden** — el invariante llevado entre entradas (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  servidores jerárquicos de ancho de banda constante (WS-CB), RAM sin caché
  para dispositivos que no fisgan las cachés (WS-UR) y una cota de tiempo
  demostrada para cada entrada al núcleo (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## Estado actual

| Atributo | Valor |
|----------|-------|
| **Toolchain de Lean** | `v4.37.1` |
| **Crates de Rust** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (envoltorios en espacio de usuario), `sele4n-hal` (la capa de hardware y la imagen del núcleo), `sele4n-lean-runtime` (el runtime autónomo con el que se enlaza el código que compila Lean) y la prueba de host `sele4n-lean-boundary` |
| **Hardware objetivo** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Carriles de arranque** | Cada carril de QEMU arranca primero la imagen de Raspberry Pi 5 en la máquina `raspi5b` de [rpi5_machine](https://github.com/swva-technologies/rpi5_machine) y después la imagen `virt` en la máquina `virt` de QEMU; `scripts/rpi5_bench.sh` arranca la imagen de la CI en una placa real |
| **Flujos de trabajo** | Estado de cada flujo de trabajo abierto: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md); índice y registro de deuda: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **Auditorías** | [`docs/audits/`](../../../docs/audits/README.md) — los artefactos de la auditoría activa; las anteriores están archivadas |
| **Mapa del código** | `codebase_map.json`, el inventario de declaraciones legible por máquina: nunca se confirma en git; la CI lo publica en cada push a `main` como el artefacto `codebase-map` |

La versión actual y las cifras del código están en el [README en inglés](../../../README.md#current-state).

## Inicio rápido

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` solo construye lo que alcanzan `Main.lean` y los ejecutables de
prueba; antes de confirmar un archivo `.lean`, construya su módulo por nombre
(`lake build <Module.Path>`). El flujo de trabajo completo está en
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md), y las reglas que sigue cada
colaborador están en [`CLAUDE.md`](../../../CLAUDE.md).

## Documentación

| Empiece aquí | Después |
|--------------|---------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — flujo de trabajo, validación, lista de PR | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — especificación e hitos |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — manual completo | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — semántica de referencia de seL4 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — cada afirmación pública, con la comprobación que la sostiene | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — cada elemento aplazado, con un responsable |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — mecánica de contribución | [`CHANGELOG.md`](../../../CHANGELOG.md) — índice de las entradas por versión en [`docs/changelog/`](../../../docs/changelog/) |

## Comandos de validación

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

Ejecute al menos `test_smoke.sh` antes de cualquier PR, y `test_full.sh` al
cambiar teoremas, invariantes o anclas de Tier 3. Un tier se detiene en su
primera comprobación fallida; pase `--continue` para reunir todos los fallos de
una vez.

Tras cualquier cambio bajo `rust/`, ejecute **ambos** carriles de Rust. Cubren
mitades disjuntas de la misma crate: en el host se elimina cada bloque
`#[cfg(target_arch = "aarch64")]` antes de que rustc o clippy lo vean, así que
el carril de host no ve los bloques condicionales, los sitios `asm!` ni las
fuentes `.S` que forman la mayor parte del HAL. El carril cruzado construye
`sele4n-hal` para `aarch64-unknown-none-softfloat` en ambos perfiles, verifica
que las fuentes en ensamblador se ensamblaron, analiza el objetivo cruzado y
desensambla los objetos de release para demostrar que no usan ningún registro
FP/SIMD. Los carriles de QEMU construyen rpi5_machine en el commit fijado en
`scripts/setup_rpi5_machine.sh` en el primer uso; un carril al que le falta un
requisito se informa como NOT RUN en lugar de aprobarse. La lista completa está
en [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

El banco de pruebas maneja una placa real que arranca por red desde el
ordenador de al lado, imprime por su UART de depuración y recibe corriente a
través de un enchufe inteligente, así que una ejecución no necesita a nadie
junto a la placa. `scripts/rpi5_bench_host_setup.sh` prepara ese ordenador una
vez y `scripts/rpi5_bench_eeprom.sh` el cargador de arranque de la placa; el
uso está al principio de `scripts/rpi5_bench.sh`. Una compilación de release
(sin la característica `kernel_console` del HAL) no imprime nada y entrega el
puerto de depuración de la placa a un programa de usuario; toda imagen de
prueba es la compilación de depuración, que lo conserva.

## Arquitectura

seLe4n se organiza en contratos por capas, cada uno con transiciones
ejecutables y pruebas de preservación de invariantes verificadas por máquina:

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

## Estructura del código fuente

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

Cada subsistema sigue la **separación Operations/Invariant**: las transiciones
en `Operations.lean`, las pruebas en `Invariant.lean`. El `apiInvariantBundle`
unificado agrega todos los invariantes de los subsistemas en una única
obligación de prueba. El mapa de subsistemas es
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5; para el inventario completo
por archivo, véase el mapa del código.

## Comparación con seL4

| Característica | seL4 | seLe4n |
|----------------|------|--------|
| **ABI de llamadas al sistema** | Llamadas MCS, etiquetas de invocación, cargas de error y de fallo | Las mismas llamadas, numeración e invocaciones elegidas por etiqueta, sujetas fila a fila a seL4 17.0.0 por la tabla de conformidad, y las palabras de carga de error de seL4; la etiqueta de error como código de seL4 y las invocaciones que faltan son filas de WS-SX |
| **Planificación** | Contextos de planificación MCS con recargas de servidor esporádico | El mismo motor de recargas, con su invariante de conservación y la cota de un presupuesto por ventana (`refill_window_bound`) demostrados; se prevé un CBS jerárquico con raíz EDF (WS-CB) |
| **Servidores pasivos** | Donación de SchedContext | Donación verificada con el invariante `donationChainAcyclic` |
| **IPC** | Una cola por endpoint, enlazada a través de los TCB | La misma forma: un anillo de espera por endpoint con el bit de estado de seL4, enlazado a través de los TCB y ordenado por prioridad como en seL4-MCS, con eliminación en O(1) desde cualquier posición y el acuerdo de los enlaces con una cola fantasma demostrado |
| **Flujo de información** | No interferencia intransitiva entre las particiones de un sistema configurado | Política configurable de N dominios, una frontera de aplicación fijada por `enforcementBoundaryExtended_count`, un teorema de no interferencia por paso y una traza de auditoría controlada por capacidad para cada desclasificación autorizada |
| **Latencia acotada** | Sin cota WCRT formal | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, demostrada sobre los módulos de vivacidad |
| **Almacén de objetos** | Objetos en direcciones físicas, en la memoria de su untyped | Un arreglo indexado por identificador de objeto: una búsqueda o escritura es una celda; los CNodes son arreglos planos de ranuras como en seL4; hilos, endpoints, notificaciones, replies, contextos de planificación y CNodes se construyen en el rango de su untyped, y las demás clases siguen en WS-UC |
| **Mapeo de memoria** | W^X no impuesto por el núcleo | W^X impuesto por marco como invariante; las comprobaciones del tipo de memoria rechazan un alias sin caché de la RAM |
| **Pruebas** | Isabelle/HOL, sobre el C por refinamiento | Lean 4, junto a las transiciones ejecutables; cero sorry/axiom (recuento en la tabla anterior) |
| **Plataforma** | HAL a nivel de C | Clase de tipos `PlatformBinding` con contratos de frontera tipados; una capa de hardware en Rust cuyas instrucciones pasan a Lean (`AArch64Primitives`) |

## Licencia y atribuciones de terceros

seLe4n se distribuye bajo la GNU General Public License v3.0 o posterior
(GPLv3+); consulte [`LICENSE`](../../../LICENSE) para el texto completo. Las
dependencias de compilación de terceros (`cc`, `find-msvc-tools`, `shlex`,
todas con doble licencia `MIT OR Apache-2.0`) se usan bajo la opción MIT; sus
avisos originales de copyright y de permiso se reproducen literalmente en
[`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). El binario del
kernel no contiene código de terceros enlazado en tiempo de ejecución: el HAL
es `#![no_std]` y solo usa `core::*`.

La excepción son los crates de espacio de usuario `sele4n-types`, `sele4n-abi` y `sele4n-sys`,
en `rust/`: tanto ellos como las contribuciones a ellos están bajo la licencia MIT.

---

> Este documento es una traducción del [README en inglés](../../../README.md).
