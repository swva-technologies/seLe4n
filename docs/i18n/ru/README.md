<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Безопасность" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="Лицензия" /></a>
</p>

<p align="center">
  Микроядро, написанное на Lean 4 с машинно-проверяемыми доказательствами,
  вдохновлённое архитектурой <a href="https://sel4.systems">seL4</a>.
  Первая аппаратная платформа: <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    Создано с заботой при участии:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>ОТНОСИТЕСЬ К ЭТОМУ ЯДРУ СООТВЕТСТВЕННО</strong>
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
  **Русский** ·
  <a href="../de/README.md">Deutsch</a> ·
  <a href="../hi/README.md">हिन्दी</a> ·
  <a href="../uk/README.md">Українська</a>
</p>

---

## Что такое seLe4n?

seLe4n — микроядро, построенное с нуля на Lean 4. Каждый переход ядра — это
исполняемая чистая функция, и каждый инвариант проверяется ядром Lean:
производственная поверхность доказательств содержит ноль `sorry` и ноль
`axiom`. Тот же код на Lean компилируется в машинный код и вместе с небольшим
аппаратным слоем компонуется в образ ядра, который загружается на целевой
платформе. Сегодня этот слой написан на Rust и переносится на Lean (см. ниже
«Текущая работа»).

Проект сохраняет модель безопасности seL4 на основе capability и всё в большей
степени — видимый пользователю ABI seL4, используя Lean, чтобы доказать о нём
больше и укрепить его там, где seL4 оставляет пробел. Полная спецификация —
[`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md); пункты ниже ссылаются
на неё.

### ABI seL4

- **Системные вызовы seL4-MCS** — одиннадцать вызовов MCS (`Call` … `Yield`),
  пронумерованные в `x7` так же, как в seL4; операция выбирается по вызову,
  типу вызываемой capability и метке сообщения (`Syscall.selectOperation`),
  как в seL4
- **Полезные данные ошибок и отказов seL4** — `LookupFault`, слова полезных
  данных кадра ошибки в порядке регистров сообщений seL4, отказы capability на
  стороне приёма, состояние `Restart`, аргументы-capability, передаваемые как
  дополнительные capability, и guard внутри capability с единственным
  `resolveAddressBits`
- **Вызовы объектов seL4** — CNode, retype и сброс untyped, кадр и таблица
  страниц, управление ASID и пул ASID (включая удаление пула), обслуживание
  кэшей и `GetAddress`, IRQ, вызовы контекстов планирования и вызовы TCB для
  приоритета, адресного пространства, буфера IPC, приостановки, возобновления,
  уведомлений и endpoint тайм-аута — под метками seL4, каждый с той проверкой
  права, что делает seL4 (или без неё, где seL4 её не делает). Строка на
  каждый системный вызов и каждую метку вызова seL4, с состоянием в seLe4n, —
  это таблица соответствия
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean),
  которую `sel4LabelRows_agree` сверяет с ядром
- Остальная работа над ABI seL4 — активный поток работ WS-SX: состояния
  потоков seL4, доставка отказов по тайм-ауту (слот обработчика тайм-аута и
  `TCB_SetTimeoutEndpoint` уже есть), метка ошибки как код seL4 и оставшиеся
  вызовы TCB и доменов. Его строки в
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### Планирование и реальное время

- **Контексты планирования как capability** — процессорное время является
  объектом ядра. `SchedContext` хранит бюджет, период и пополнения seL4-MCS,
  настраивается через полномочие `SchedControl` ядра процессора и
  привязывается к потокам через capability; его инварианты
  (`budgetWithinBounds`, `refillsConserved`) входят в верхний набор.
  Изоляция полосы пропускания — это `refill_window_bound`: контекст не
  выполняется дольше своего бюджета ни в одном окне длиной в период — гарантия
  скользящего окна seL4-MCS. Иерархический планировщик с постоянной полосой
  пропускания и корнем EDF, добавляющий обратное утверждение (допущенный
  сервер получает свой бюджет в каждом окне), — запланированный поток WS-CB
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **Пассивные серверы** — сервер работает на контексте планирования, который
  ему передаёт клиент во время IPC; `donationChainAcyclic` исключает
  циклические передачи
- **Планирование за постоянное время** — одна очередь готовых на домен и
  приоритет с битовой картой, как в seL4: выбор, постановка и удаление потока
  занимают фиксированное число шагов, и доказано, что выбран поток с наивысшим
  приоритетом (`chooseThreadEffectiveOnCore_selects_highest`)
- **Ограниченная задержка** — параметрическая граница времени отклика в худшем
  случае, `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, с вариантом на ядро), доказанная над
  модулями `SeLe4n/Kernel/Scheduler/Liveness/`

### Объекты ядра и память

- **Объекты, вырезаемые из untyped-памяти** — retype вырезает объект из
  области untyped-capability, а сброс untyped устроен как в seL4 (он с
  точками вытеснения очищает область перед следующим retype capability без
  потомков). Потоки, endpoint, уведомления, reply, контексты планирования и
  CNode строятся внутри собственного диапазона своего untyped
  (`carvesIntoRange`), так что их вырезание не берёт кучу ядра; перенос туда
  остальных видов и отказ от проверки кучи ядра (`CarveRequest.heapAdmitted`)
  — остаток активного потока работ WS-UC
- **Вход в ядро ничего не выделяет** — скомпилированные входы системных
  вызовов, отказов и прерываний не делают выделений в куче; вырезание при
  retype выделяет не больше ячеек нового объекта и ни одной для вида, который
  строится в диапазоне своего untyped. Проверка кучи в QEMU
  (`scripts/test_qemu_heap_allocations_per_syscall.sh`) измеряет каждый вход
  на загруженном образе и падает при любом другом значении
- **Структуры данных** — хранилище объектов — массив, индексируемый
  идентификатором объекта (`ObjectStore`), поэтому поиск или запись затрагивает
  одну ячейку; отображения каждого адресного пространства хранятся в его
  таблицах трансляции, которые ядро обходит и записывает на месте; CNode —
  плоский массив из `2^radix` слотов, как в seL4; очереди готовности, очереди
  endpoint и уведомлений и ожидающие ответа — кольца, связанные через TCB,
  каждое с призрачной абстрактной очередью, согласие которой со ссылками
  доказано. Endpoint — одно кольцо ожидания с битом состояния seL4 (ждут
  отправители или получатели), а ожидающие упорядочены по приоритету, как в
  seL4-MCS (`WaitRing.insertByPriority`)
- **Проверка до записи** — операция ядра решает каждый отказ до своей первой
  записи, поэтому отклонённый вызов ничего не меняет, а скомпилированное ядро
  никогда не удерживает старое состояние через запись; проверка удержания
  состояния (`tests/StateHoldGate.lean`) отвергает любое такое удержание
- **Дерево производных capability, связанное через слоты** — каждый слот
  хранит ссылки на родителя, первого потомка и соседа (база отображений seL4),
  согласие которых с деревом доказано; удаление, отзыв (цикл `cteRevoke` seL4)
  и перенос слота идут по ссылкам
- **VSpace** — таблицы страниц ARMv8 с W^X для каждого кадра и проверками типа
  памяти, отвергающими некэшируемый псевдоним ОЗУ

### Безопасность и верификация

- **Информационные потоки с N доменами** — параметризованные политики потоков
  над любым числом доменов безопасности; граница применения, длину которой
  закрепляет `enforcementBoundaryExtended_count` (и
  `enforcementBoundaryPerCore_count` для границы на ядро); теорема о
  невмешательстве для каждого конструктора `NonInterferenceStep` (потоки через
  записи ядра в буферы IPC пока не покрыты: см.
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4); и
  ограниченный, fail-closed журнал аудита рассекречивания, читаемый через
  capability `auditTrail`
- **Составной слой доказательств** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) объединяет набор инвариантов
  каждой подсистемы (планировщик, capability, IPC и его связь с
  планировщиком, жизненный цикл, VSpace, межподсистемные,
  когерентность TLB и кэша инструкций, shootdown TLB, журнал аудита
  деклассификации и согласие каждой связанной структуры с её призраком) в одно
  обязательство, сохраняемое от загрузки через каждую операцию
- **Многоядерность** — планирование на каждом ядре, межъядерные IPC и
  пробуждение, а также TLB shootdown по полосам отдельных инициаторов; каждый
  вход в ядро выполняется под одной ticket-блокировкой, как SMP-ядро seL4 под
  своей большой блокировкой. Доказательства верны для любого числа ядер до
  `maxCoreCount` (`numCores_pos`, `numCores_le_max`), а оба развёртывания
  работают на четырёх ядрах; поток работ по завершению SMP (WS-SM) идёт
- **Загрузка через проверенный построитель** — загрузка строит начальное
  состояние операциями `Builder` над `IntermediateState`, каждая из которых
  несёт свидетельства инвариантов состояния, а затем устанавливает построенное
  состояние; проверки загрузки отвергают конфигурацию платформы, которая бы их
  нарушила

## Текущая работа

Каждый пункт ниже изменит что-то из сказанного в этом README. Состояние — в
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
и [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

- **Аппаратный слой переходит на Lean** — системные инструкции ядра
  становятся встроенными примитивами C-кода, который генерирует Lean
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`; пока обслуживание TLB
  и номер ядра), а загрузка вычисляет свои таблицы трансляции на Lean
  (`BootTranslation.lean`). Цель — образ ядра без Rust, за интерфейсами
  архитектуры, контроллера прерываний, таймера и платы, чтобы ядро можно было
  перенести на другое оборудование; Rust остаётся в крейтах-обёртках
  пространства пользователя. Интерфейсы описаны в
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **Каждый объект в untyped-памяти** (WS-UC) — остальные виды переходят в
  диапазон своего untyped, идентификаторы объектов становятся 32-битными
  словами, а проверка кучи ядра уходит
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **Остаток ABI seL4** (WS-SX) — доставка отказов по тайм-ауту, состояния
  потоков seL4, метка ошибки как код seL4, вызовы TCB для регистров и
  настройки и вызовы доменов, затем закрытие потока работ
- **Виртуализация для Odo** (WS-VZ) — ядро на EL2 (уже с v0.38.18 на ядрах с расширениями хоста), гостевые адресные пространства с трансляцией второй
  стадии (дескриптор смоделирован в
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/`), виртуальные процессоры,
  выходы гостя, виртуальные прерывания и время, а также устройства за Arm
  SMMUv3, которым владеет ядро
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **Число ядер, читаемое при загрузке** — доказательства уже верны для любого
  числа; развёртывания пока задают четыре
- **Затем, по порядку** — инвариант, переносимый между входами (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  иерархические серверы с постоянной полосой (WS-CB), некэшируемая ОЗУ для
  устройств, не отслеживающих кэши (WS-UR), и доказанная граница времени для
  каждого входа в ядро (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## Текущее состояние

| Атрибут | Значение |
|---------|----------|
| **Тулчейн Lean** | `v4.37.1` |
| **Крейты Rust** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (обёртки пространства пользователя), `sele4n-hal` (аппаратный слой и образ ядра), `sele4n-lean-runtime` (автономная среда выполнения, с которой компонуется код, скомпилированный Lean) и хостовый тест `sele4n-lean-boundary` |
| **Целевое оборудование** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Линии загрузки** | Каждая линия QEMU сначала загружает образ Raspberry Pi 5 на машине `raspi5b` из [rpi5_machine](https://github.com/swva-technologies/rpi5_machine), затем образ `virt` на машине `virt` QEMU; `scripts/rpi5_bench.sh` загружает образ из CI на настоящей плате |
| **Потоки работ** | Состояние каждого открытого потока: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md); индекс и реестр долга: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **Аудиты** | [`docs/audits/`](../../../docs/audits/README.md) — артефакты активного аудита; предыдущие аудиты в архиве |
| **Карта кодовой базы** | `codebase_map.json`, машиночитаемый перечень деклараций: никогда не коммитится; CI публикует её при каждом push в `main` как артефакт `codebase-map` |

Текущая версия и показатели кода приведены в [английском README](../../../README.md#current-state).

## Быстрый старт

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` собирает только то, что достижимо из `Main.lean` и тестовых
исполняемых файлов; перед коммитом файла `.lean` соберите его модуль по имени
(`lake build <Module.Path>`). Полный процесс описан в
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md), а правила для всех участников —
в [`CLAUDE.md`](../../../CLAUDE.md).

## Документация

| Начните здесь | Затем |
|---------------|-------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — процесс, проверка, чек-лист PR | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — спецификация и вехи |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — полное руководство | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — эталонная семантика seL4 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — каждое публичное утверждение и проверка, которая его держит | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — каждый отложенный пункт с ответственным |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — как вносить вклад | [`CHANGELOG.md`](../../../CHANGELOG.md) — указатель записей по версиям в [`docs/changelog/`](../../../docs/changelog/) |

## Команды проверки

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

Перед любым PR запускайте как минимум `test_smoke.sh`, а `test_full.sh` — при
изменении теорем, инвариантов или якорей Tier 3. Уровень останавливается на
первой неудачной проверке; передайте `--continue`, чтобы собрать все ошибки за
один проход.

После любого изменения в `rust/` запускайте **обе** линии Rust. Они покрывают
непересекающиеся половины одного крейта: на хосте каждый блок
`#[cfg(target_arch = "aarch64")]` удаляется до того, как его увидят rustc или
clippy, поэтому хостовая линия не видит условных блоков, мест `asm!` и
исходников `.S`, составляющих большую часть HAL. Кросс-линия собирает
`sele4n-hal` для `aarch64-unknown-none-softfloat` в обоих профилях, проверяет,
что ассемблерные исходники действительно собраны, прогоняет линтер по
кросс-цели и дизассемблирует release-объекты, доказывая, что они не используют
регистры FP/SIMD. Линии QEMU при первом запуске собирают rpi5_machine на
коммите, закреплённом в `scripts/setup_rpi5_machine.sh`; линия без нужного
условия сообщает NOT RUN, а не успех. Полный список — в
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

Стенд управляет настоящей платой, которая загружается по сети с соседнего
компьютера, пишет в свой отладочный UART и получает питание через умную
розетку, так что запуску никто не нужен рядом с платой.
`scripts/rpi5_bench_host_setup.sh` один раз готовит этот компьютер, а
`scripts/rpi5_bench_eeprom.sh` — загрузчик платы; использование описано в
начале `scripts/rpi5_bench.sh`. Релизная сборка (без возможности HAL
`kernel_console`) ничего не печатает и передаёт отладочный порт платы
программе пользователя; каждый тестовый образ — отладочная сборка, которая
его сохраняет.

## Архитектура

seLe4n организован как многоуровневые контракты, каждый с исполняемыми
переходами и машинно проверенными доказательствами сохранения инвариантов:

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

## Структура исходного кода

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

Каждая подсистема следует **разделению Operations/Invariant**: переходы в
`Operations.lean`, доказательства в `Invariant.lean`. Единый
`apiInvariantBundle` собирает все инварианты подсистем в одно обязательство
доказательства. Карта подсистем — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
§5; полный перечень по файлам — в
карте кодовой базы.

## Сравнение с seL4

| Характеристика | seL4 | seLe4n |
|----------------|------|--------|
| **ABI системных вызовов** | Вызовы MCS, метки вызовов, данные ошибок и отказов | Те же вызовы, нумерация и выбор вызова по метке, построчно сверенные с seL4 17.0.0 таблицей соответствия, и слова данных ошибок seL4; метка ошибки как код seL4 и оставшиеся вызовы — строки WS-SX |
| **Планирование** | Контексты планирования MCS с пополнениями спорадического сервера | Тот же механизм пополнений с доказанными инвариантом сохранения и границей в один бюджет на окно (`refill_window_bound`); запланирован иерархический CBS с корнем EDF (WS-CB) |
| **Пассивные серверы** | Передача SchedContext | Проверенная передача с инвариантом `donationChainAcyclic` |
| **IPC** | Одна очередь на endpoint, связанная через TCB | Та же форма: одно кольцо ожидания на endpoint с битом состояния seL4, связанное через TCB и упорядоченное по приоритету, как в seL4-MCS, с удалением за O(1) из любой позиции и доказанным согласием ссылок с призрачной очередью |
| **Информационные потоки** | Нетранзитивное невмешательство между разделами сконфигурированной системы | Настраиваемая политика с N доменами, граница применения, закреплённая `enforcementBoundaryExtended_count`, теорема о невмешательстве для каждого шага и управляемый capability журнал аудита для каждого разрешённого рассекречивания |
| **Ограниченная задержка** | Нет формальной границы WCRT | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, доказано над модулями живости |
| **Хранилище объектов** | Объекты по физическим адресам, в памяти своего untyped | Массив, индексируемый идентификатором объекта: поиск или запись — одна ячейка; CNode — плоские массивы слотов, как в seL4; потоки, endpoint, уведомления, reply, контексты планирования и CNode строятся в диапазоне своего untyped, остальные виды последуют в WS-UC |
| **Отображение памяти** | W^X ядром не обеспечивается | W^X для каждого кадра как инвариант; проверки типа памяти отвергают некэшируемый псевдоним ОЗУ |
| **Доказательства** | Isabelle/HOL, над кодом на C через уточнение | Lean 4, рядом с исполняемыми переходами; ноль sorry/axiom (количество в таблице выше) |
| **Платформа** | HAL на уровне C | Класс типов `PlatformBinding` с типизированными контрактами границы; аппаратный слой на Rust, инструкции которого переходят на Lean (`AArch64Primitives`) |

## Лицензия и атрибуция сторонних компонентов

Сам seLe4n распространяется по лицензии GNU General Public License v3.0 или
более поздней версии (GPLv3+); полный текст — в [`LICENSE`](../../../LICENSE).
Сторонние зависимости сборки (`cc`, `find-msvc-tools`, `shlex`, все под
двойной лицензией `MIT OR Apache-2.0`) используются на условиях MIT; их
исходные уведомления об авторских правах и разрешениях воспроизведены
дословно в [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). В
двоичном файле ядра нет стороннего кода, связываемого во время выполнения, —
HAL является `#![no_std]` и использует только `core::*`.

Исключение — крейты пользовательского пространства `sele4n-types`, `sele4n-abi` и `sele4n-sys`
в `rust/`: они и вклад в них распространяются по лицензии MIT.

---

> Этот документ является переводом [README на английском языке](../../../README.md).
> В случае расхождений приоритет имеет английский оригинал.
