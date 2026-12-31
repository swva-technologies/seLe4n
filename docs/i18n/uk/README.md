<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Безпека" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="Ліцензія" /></a>
</p>

<p align="center">
  Мікроядро, написане на Lean 4 з машинно-перевіреними доведеннями,
  натхненне архітектурою <a href="https://sel4.systems">seL4</a>.
  Перша апаратна платформа: <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    Створено з турботою за участі:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>СТАВТЕСЯ ДО ЦЬОГО ЯДРА ВІДПОВІДНО</strong>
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
  <a href="../de/README.md">Deutsch</a> ·
  <a href="../hi/README.md">हिन्दी</a> ·
  **Українська**
</p>

---

## Що таке seLe4n?

seLe4n — мікроядро, побудоване з нуля на Lean 4. Кожен перехід ядра — це
виконувана чиста функція, і кожен інваріант перевіряє ядро Lean: виробнича
поверхня доведень містить нуль `sorry` і нуль `axiom`. Той самий код на Lean
компілюється в машинний код і разом із невеликим апаратним шаром компонується
в образ ядра, який завантажується на цільовій платформі. Сьогодні цей шар
написаний на Rust і переноситься на Lean (див. нижче «Поточна робота»).

Проєкт зберігає модель безпеки seL4 на основі capability і дедалі більше —
видимий користувачу ABI seL4, використовуючи Lean, щоб довести про нього
більше та посилити його там, де seL4 залишає прогалину. Повна специфікація —
[`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md); пункти нижче
посилаються на неї.

### ABI seL4

- **Системні виклики seL4-MCS** — одинадцять викликів MCS (`Call` … `Yield`),
  пронумеровані в `x7` так само, як у seL4; операція обирається за викликом,
  типом викликаної capability та міткою повідомлення
  (`Syscall.selectOperation`), як у seL4
- **Корисні дані помилок і збоїв seL4** — `LookupFault`, слова корисних даних
  кадру помилки в порядку регістрів повідомлень seL4, збої capability на боці
  приймання, стан `Restart`, аргументи-capability, що передаються як додаткові
  capability, і guard усередині capability з єдиним `resolveAddressBits`
- **Виклики об'єктів seL4** — CNode, retype і скидання untyped, кадр і таблиця
  сторінок, керування ASID і пул ASID (зокрема видалення пулу), обслуговування
  кешів і `GetAddress`, IRQ, виклики контекстів планування та виклики TCB для
  пріоритету, адресного простору, буфера IPC, призупинення, відновлення,
  сповіщень і endpoint тайм-ауту — під мітками seL4, кожен із тією перевіркою
  права, яку робить seL4 (або без неї, де seL4 її не робить). Рядок на кожен
  системний виклик і кожну мітку виклику seL4, зі станом у seLe4n, — це
  таблиця відповідності
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean),
  яку `sel4LabelRows_agree` звіряє з ядром
- Решта роботи над ABI seL4 — активний потік робіт WS-SX: стани потоків seL4,
  доставка збоїв за тайм-аутом (слот обробника тайм-ауту та
  `TCB_SetTimeoutEndpoint` уже є), мітка помилки як код seL4 і решта викликів
  TCB і доменів. Його рядки в
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### Планування та реальний час

- **Контексти планування як capability** — процесорний час є об'єктом ядра.
  `SchedContext` зберігає бюджет, період і поповнення seL4-MCS,
  налаштовується через повноваження `SchedControl` ядра процесора та
  прив'язується до потоків через capability; його інваріанти
  (`budgetWithinBounds`, `refillsConserved`) входять до верхнього набору.
  Ізоляція смуги пропускання — це `refill_window_bound`: контекст не
  виконується довше за свій бюджет у жодному вікні завдовжки в період —
  гарантія ковзного вікна seL4-MCS. Ієрархічний планувальник зі сталою смугою
  пропускання та коренем EDF, що додає обернене твердження (допущений сервер
  отримує свій бюджет у кожному вікні), — запланований потік WS-CB
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **Пасивні сервери** — сервер працює на контексті планування, який йому
  передає клієнт під час IPC; `donationChainAcyclic` виключає циклічні
  передачі
- **Планування за сталий час** — одна черга готових на домен і пріоритет з
  бітовою картою, як у seL4: вибір, додавання та вилучення потоку займають
  фіксовану кількість кроків, і доведено, що вибрано потік з найвищим
  пріоритетом (`chooseThreadEffectiveOnCore_selects_highest`)
- **Обмежена затримка** — параметрична межа часу відгуку в найгіршому
  випадку, `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, з варіантом на ядро), доведена над
  модулями `SeLe4n/Kernel/Scheduler/Liveness/`

### Об'єкти ядра та пам'ять

- **Об'єкти, вирізані з untyped-пам'яті** — retype вирізає об'єкт з області
  untyped-capability, а скидання untyped влаштоване як у seL4 (воно з точками
  витіснення очищає область перед наступним retype capability без нащадків).
  Потоки, endpoint, сповіщення, reply, контексти планування та CNode
  будуються всередині власного діапазону свого untyped (`carvesIntoRange`),
  тож їхнє вирізання не бере купу ядра; перенесення туди решти видів і відмова
  від перевірки купи ядра (`CarveRequest.heapAdmitted`) — решта активного
  потоку робіт WS-UC
- **Вхід у ядро нічого не виділяє** — скомпільовані входи системних викликів,
  збоїв і переривань не роблять виділень у купі; вирізання під час retype
  виділяє не більше комірок нового об'єкта і жодної для виду, що будується в
  діапазоні свого untyped. Перевірка купи в QEMU
  (`scripts/test_qemu_heap_allocations_per_syscall.sh`) вимірює кожен вхід на
  завантаженому образі й падає за будь-якого іншого значення
- **Структури даних** — сховище об'єктів — масив, індексований ідентифікатором
  об'єкта (`ObjectStore`), тож пошук чи запис торкається однієї комірки;
  відображення кожного адресного простору зберігаються в його таблицях
  трансляції, які ядро обходить і записує на місці; CNode — плаский масив із
  `2^radix` слотів, як у seL4; черги готовності, черги endpoint і сповіщень та
  ті, хто чекає на відповідь, — кільця, зв'язані через TCB, кожне з
  примарною абстрактною чергою, узгодженість якої з посиланнями доведено.
  Endpoint — одне кільце очікування з бітом стану seL4 (чекають відправники
  або отримувачі), а ті, хто чекає, впорядковані за пріоритетом, як у seL4-MCS
  (`WaitRing.insertByPriority`)
- **Перевірка до запису** — операція ядра вирішує кожну відмову до свого
  першого запису, тож відхилений виклик нічого не змінює, а скомпільоване ядро
  ніколи не утримує старий стан через запис; перевірка утримання стану
  (`tests/StateHoldGate.lean`) відхиляє будь-яке таке утримання
- **Дерево похідних capability, зв'язане через слоти** — кожен слот зберігає
  посилання на батька, першого нащадка й сусіда (база відображень seL4),
  узгодженість яких із деревом доведено; видалення, відкликання (цикл
  `cteRevoke` seL4) і перенесення слота йдуть за посиланнями
- **VSpace** — таблиці сторінок ARMv8 з W^X для кожного кадру та перевірками
  типу пам'яті, що відхиляють некешований псевдонім ОЗП

### Безпека та верифікація

- **Інформаційні потоки з N доменами** — параметризовані політики потоків над
  будь-якою кількістю доменів безпеки; межа застосування, довжину якої
  закріплює `enforcementBoundaryExtended_count` (і
  `enforcementBoundaryPerCore_count` для межі на ядро); теорема про
  невтручання для кожного конструктора `NonInterferenceStep` (потоки через
  записи ядра в буфери IPC ще не покриті: див.
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4); і
  обмежений, fail-closed журнал аудиту розсекречування, що читається через
  capability `auditTrail`
- **Складений шар доведень** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) об'єднує набір інваріантів
  кожної підсистеми (планувальник, capability, IPC та його зв'язок із
  планувальником, життєвий цикл, VSpace, міжпідсистемні,
  когерентність TLB і кешу інструкцій, shootdown TLB, журнал аудиту
  декласифікації та узгодженість кожної зв'язаної структури з її примарою) в
  одне зобов'язання, що зберігається від завантаження через кожну операцію
- **Багатоядерність** — планування на кожному ядрі, міжядерні IPC і
  пробудження, а також TLB shootdown смугами окремих ініціаторів; кожен вхід у
  ядро виконується під одним ticket-блокуванням, як SMP-ядро seL4 під своїм
  великим блокуванням. Доведення справджуються для будь-якої кількості ядер до
  `maxCoreCount` (`numCores_pos`, `numCores_le_max`), а обидва розгортання
  працюють на чотирьох ядрах; потік робіт із завершення SMP (WS-SM) триває
- **Завантаження через перевірений будівник** — завантаження будує початковий
  стан операціями `Builder` над `IntermediateState`, кожна з яких несе
  свідчення інваріантів стану, а потім встановлює побудований стан; перевірки
  завантаження відхиляють конфігурацію платформи, яка б їх порушила

## Поточна робота

Кожен пункт нижче змінить щось зі сказаного в цьому README. Стан — у
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
і [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

- **Апаратний шар переходить на Lean** — системні інструкції ядра стають
  вбудованими примітивами C-коду, який генерує Lean
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`; поки що обслуговування
  TLB і номер ядра), а завантаження обчислює свої таблиці трансляції на Lean
  (`BootTranslation.lean`). Мета — образ ядра без Rust, за інтерфейсами
  архітектури, контролера переривань, таймера та плати, щоб ядро можна було
  перенести на інше обладнання; Rust залишається в крейтах-обгортках простору
  користувача. Інтерфейси описано в
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **Кожен об'єкт в untyped-пам'яті** (WS-UC) — решта видів переходить у
  діапазон свого untyped, ідентифікатори об'єктів стають 32-бітними словами, а
  перевірка купи ядра зникає
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **Решта ABI seL4** (WS-SX) — доставка збоїв за тайм-аутом, стани потоків
  seL4, мітка помилки як код seL4, виклики TCB для регістрів і налаштування та
  виклики доменів, потім закриття потоку робіт
- **Віртуалізація для Odo** (WS-VZ) — ядро на EL2 (уже з v0.38.18 на ядрах із розширеннями хоста), гостьові адресні простори з трансляцією другої стадії
  (дескриптор змодельовано в `SeLe4n/Kernel/Architecture/Stage2Descriptor/`),
  віртуальні процесори, виходи гостя, віртуальні переривання та час, а також
  пристрої за Arm SMMUv3, яким володіє ядро
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **Кількість ядер, що читається під час завантаження** — доведення вже
  справджуються для будь-якої кількості; розгортання поки задають чотири
- **Далі, по черзі** — інваріант, що переноситься між входами (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  ієрархічні сервери з постійною смугою (WS-CB), некешована ОЗП для пристроїв,
  що не відстежують кеші (WS-UR), і доведена межа часу для кожного входу в
  ядро (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## Поточний стан

| Атрибут | Значення |
|---------|----------|
| **Тулчейн Lean** | `v4.37.1` |
| **Крейти Rust** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (обгортки простору користувача), `sele4n-hal` (апаратний шар і образ ядра), `sele4n-lean-runtime` (автономне середовище виконання, з яким компонується код, скомпільований Lean) і хостовий тест `sele4n-lean-boundary` |
| **Цільове обладнання** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Лінії завантаження** | Кожна лінія QEMU спершу завантажує образ Raspberry Pi 5 на машині `raspi5b` з [rpi5_machine](https://github.com/swva-technologies/rpi5_machine), потім образ `virt` на машині `virt` QEMU; `scripts/rpi5_bench.sh` завантажує образ із CI на справжній платі |
| **Потоки робіт** | Стан кожного відкритого потоку: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md); індекс і реєстр боргу: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **Аудити** | [`docs/audits/`](../../../docs/audits/README.md) — артефакти активного аудиту; попередні аудити в архіві |
| **Карта кодової бази** | `codebase_map.json`, машинозчитуваний перелік декларацій: ніколи не комітиться; CI публікує її за кожного push у `main` як артефакт `codebase-map` |

Поточна версія та показники коду наведені в [англійському README](../../../README.md#current-state).

## Швидкий старт

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` збирає лише те, що досяжне з `Main.lean` і тестових виконуваних
файлів; перед комітом файлу `.lean` зберіть його модуль за іменем
(`lake build <Module.Path>`). Повний процес описано в
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md), а правила для всіх учасників —
у [`CLAUDE.md`](../../../CLAUDE.md).

## Документація

| Почніть тут | Далі |
|-------------|------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — процес, перевірка, чек-лист PR | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — специфікація та віхи |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — повний посібник | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — еталонна семантика seL4 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — кожне публічне твердження і перевірка, що його тримає | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — кожен відкладений пункт із відповідальним |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — як робити внесок | [`CHANGELOG.md`](../../../CHANGELOG.md) — покажчик записів за версіями в [`docs/changelog/`](../../../docs/changelog/) |

## Команди перевірки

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

Перед будь-яким PR запускайте щонайменше `test_smoke.sh`, а `test_full.sh` —
у разі зміни теорем, інваріантів або якорів Tier 3. Рівень зупиняється на
першій невдалій перевірці; передайте `--continue`, щоб зібрати всі помилки за
один прохід.

Після будь-якої зміни в `rust/` запускайте **обидві** лінії Rust. Вони
покривають неперетинні половини одного крейта: на хості кожен блок
`#[cfg(target_arch = "aarch64")]` видаляється до того, як його побачать rustc
або clippy, тож хостова лінія не бачить умовних блоків, місць `asm!` і
вихідних файлів `.S`, що складають більшу частину HAL. Крос-лінія збирає
`sele4n-hal` для `aarch64-unknown-none-softfloat` в обох профілях, перевіряє,
що асемблерні вихідні файли справді зібрано, проганяє лінтер по крос-цілі й
дизасемблює release-об'єкти, доводячи, що вони не використовують регістрів
FP/SIMD. Лінії QEMU під час першого запуску збирають rpi5_machine на коміті,
закріпленому в `scripts/setup_rpi5_machine.sh`; лінія без потрібної умови
повідомляє NOT RUN, а не успіх. Повний список — у
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

Стенд керує справжньою платою, яка завантажується мережею із сусіднього
комп'ютера, пише у свій налагоджувальний UART і живиться через розумну
розетку, тож запуск не потребує нікого біля плати.
`scripts/rpi5_bench_host_setup.sh` один раз готує цей комп'ютер, а
`scripts/rpi5_bench_eeprom.sh` — завантажувач плати; використання описано на
початку `scripts/rpi5_bench.sh`. Релізна збірка (без можливості HAL
`kernel_console`) нічого не друкує й передає налагоджувальний порт плати
програмі користувача; кожен тестовий образ — налагоджувальна збірка, яка його
зберігає.

## Архітектура

seLe4n організовано як багаторівневі контракти, кожен із виконуваними
переходами та машинно перевіреними доведеннями збереження інваріантів:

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

## Структура вихідного коду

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

Кожна підсистема дотримується **розділення Operations/Invariant**: переходи в
`Operations.lean`, доведення в `Invariant.lean`. Єдиний `apiInvariantBundle`
збирає всі інваріанти підсистем в одне зобов'язання доведення. Карта
підсистем — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5; повний перелік за
файлами — у карті кодової бази.

## Порівняння з seL4

| Характеристика | seL4 | seLe4n |
|----------------|------|--------|
| **ABI системних викликів** | Виклики MCS, мітки викликів, дані помилок і збоїв | Ті самі виклики, нумерація і вибір виклику за міткою, порядково звірені з seL4 17.0.0 таблицею відповідності, і слова даних помилок seL4; мітка помилки як код seL4 і решта викликів — рядки WS-SX |
| **Планування** | Контексти планування MCS з поповненнями спорадичного сервера | Той самий механізм поповнень із доведеними інваріантом збереження та межею в один бюджет на вікно (`refill_window_bound`); заплановано ієрархічний CBS з коренем EDF (WS-CB) |
| **Пасивні сервери** | Передача SchedContext | Перевірена передача з інваріантом `donationChainAcyclic` |
| **IPC** | Одна черга на endpoint, зв'язана через TCB | Та сама форма: одне кільце очікування на endpoint із бітом стану seL4, зв'язане через TCB і впорядковане за пріоритетом, як у seL4-MCS, з видаленням за O(1) з будь-якої позиції та доведеною узгодженістю посилань із примарною чергою |
| **Інформаційні потоки** | Нетранзитивне невтручання між розділами сконфігурованої системи | Налаштовувана політика з N доменами, межа застосування, закріплена `enforcementBoundaryExtended_count`, теорема про невтручання для кожного кроку і керований capability журнал аудиту для кожного дозволеного розсекречування |
| **Обмежена затримка** | Немає формальної межі WCRT | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, доведено над модулями живості |
| **Сховище об'єктів** | Об'єкти за фізичними адресами, у пам'яті свого untyped | Масив, індексований ідентифікатором об'єкта: пошук чи запис — одна комірка; CNode — пласкі масиви слотів, як у seL4; потоки, endpoint, сповіщення, reply, контексти планування та CNode будуються в діапазоні свого untyped, решта видів — далі в WS-UC |
| **Відображення пам'яті** | W^X ядро не забезпечує | W^X для кожного кадру як інваріант; перевірки типу пам'яті відхиляють некешований псевдонім ОЗП |
| **Доведення** | Isabelle/HOL, над кодом на C через уточнення | Lean 4, поряд із виконуваними переходами; нуль sorry/axiom (кількість у таблиці вище) |
| **Платформа** | HAL на рівні C | Клас типів `PlatformBinding` з типізованими контрактами межі; апаратний шар на Rust, інструкції якого переходять на Lean (`AArch64Primitives`) |

## Ліцензія та атрибуції третіх сторін

Сам seLe4n ліцензовано за GNU General Public License v3.0 або пізнішою
версією (GPLv3+); повний текст — у [`LICENSE`](../../../LICENSE).
Сторонні залежності збірки (`cc`, `find-msvc-tools`, `shlex`, усі під
подвійною ліцензією `MIT OR Apache-2.0`) використовуються за умовами MIT;
їхні оригінальні повідомлення про авторські права та дозволи відтворено
дослівно в [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). У
двійковому файлі ядра немає стороннього коду, що компонується під час
виконання, — HAL є `#![no_std]` і використовує лише `core::*`.

Виняток — крейти простору користувача `sele4n-types`, `sele4n-abi` і `sele4n-sys`
в `rust/`: вони та внески до них поширюються за ліцензією MIT.

---

> Цей документ є перекладом [README англійською мовою](../../../README.md).
> У разі розбіжностей пріоритет має англійський оригінал.
