<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Segurança" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="Licença" /></a>
</p>

<p align="center">
  Um microkernel escrito em Lean 4 com provas verificadas por máquina, inspirado na
  arquitetura do <a href="https://sel4.systems">seL4</a>. Primeiro alvo de hardware:
  <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    Criado cuidadosamente com a ajuda de:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>TRATE ESTE KERNEL DE ACORDO</strong>
  </div>
</p>

<p align="center">
  <a href="../zh-CN/README.md">简体中文</a> ·
  <a href="../es/README.md">Español</a> ·
  <a href="../ja/README.md">日本語</a> ·
  <a href="../ko/README.md">한국어</a> ·
  <a href="../ar/README.md">العربية</a> ·
  <a href="../fr/README.md">Français</a> ·
  **Português** ·
  <a href="../ru/README.md">Русский</a> ·
  <a href="../de/README.md">Deutsch</a> ·
  <a href="../hi/README.md">हिन्दी</a> ·
  <a href="../uk/README.md">Українська</a>
</p>

---

## O que é o seLe4n?

O seLe4n é um micronúcleo construído do zero em Lean 4. Cada transição do
núcleo é uma função pura executável, e cada invariante é verificado pelo núcleo
do Lean: a superfície de provas de produção tem zero `sorry` e zero `axiom`. O
mesmo código Lean é compilado para código nativo e ligado, com uma pequena
camada de hardware, à imagem do núcleo que inicializa no alvo. Essa camada é
hoje escrita em Rust e está passando para Lean (veja "Trabalho em andamento",
abaixo).

O projeto mantém o modelo de segurança baseado em capacidades do seL4 e, cada
vez mais, a ABI do seL4 visível ao usuário, usando o Lean para provar mais
sobre ela e endurecê-la onde o seL4 deixa uma lacuna. A especificação completa
é [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md); os itens abaixo
apontam para ela.

### A ABI do seL4

- **As chamadas de sistema do seL4-MCS** — as onze chamadas MCS (`Call` …
  `Yield`), numeradas em `x7` como o seL4 as numera; a operação é escolhida a
  partir da chamada, do tipo da capacidade invocada e do rótulo da mensagem
  (`Syscall.selectOperation`), como no seL4
- **As cargas de erro e de falta do seL4** — `LookupFault`, as palavras de
  carga do quadro de erro na ordem de registradores de mensagem do seL4, as
  faltas de capacidade do lado receptor, o estado `Restart`, os argumentos de
  capacidade passados como capacidades extras, e a guarda mantida na
  capacidade com um único `resolveAddressBits`
- **As invocações do seL4** — CNode, retype e reset de untyped, quadro e
  tabela de páginas, controle e pool de ASID (incluindo a exclusão do pool),
  manutenção de cache e `GetAddress`, IRQ, as invocações de contexto de
  escalonamento e as invocações de TCB de prioridade, espaço de endereçamento,
  buffer de IPC, suspensão, retomada, notificação e endpoint de timeout, nos
  rótulos do seL4, cada uma verificando o direito que o seL4 verifica (ou
  nenhum, onde o seL4 não verifica nenhum). Uma linha por chamada de sistema e
  rótulo de invocação do seL4, com o estado no seLe4n, forma a tabela de
  conformidade
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean),
  verificada contra o núcleo por `sel4LabelRows_agree`
- O restante do trabalho na ABI do seL4 é o fluxo de trabalho ativo WS-SX: os
  estados de thread do seL4, a entrega de faltas de timeout (o slot do
  tratador de timeout e `TCB_SetTimeoutEndpoint` já existem), o rótulo de erro
  como código do seL4, e as invocações de TCB e de domínio que faltam. Suas
  linhas estão em
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### Escalonamento e tempo real

- **Contextos de escalonamento como capacidades** — o tempo de CPU é um objeto
  do núcleo. Um `SchedContext` guarda o orçamento, o período e as recargas do
  seL4-MCS, é configurado pela autoridade `SchedControl` do núcleo de CPU e
  vinculado a threads por capacidades; seus invariantes (`budgetWithinBounds`,
  `refillsConserved`) fazem parte do pacote de nível superior. O isolamento de
  largura de banda é `refill_window_bound`: um contexto não executa mais que
  seu orçamento em nenhuma janela de um período, a garantia de janela
  deslizante do seL4-MCS. Um escalonador hierárquico de largura de banda
  constante com raiz EDF, que acrescenta a recíproca (um servidor admitido
  recebe seu orçamento a cada janela), é o fluxo de trabalho planejado WS-CB
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **Servidores passivos** — um servidor executa no contexto de escalonamento
  que seu cliente doa durante o IPC; `donationChainAcyclic` exclui doações
  circulares
- **Escalonamento em tempo constante** — uma fila de prontos por domínio e
  prioridade com um mapa de bits, como no seL4: escolher, enfileirar e remover uma
  thread levam um número fixo de passos, e está provado que a escolhida é a de
  maior prioridade (`chooseThreadEffectiveOnCore_selects_highest`)
- **Latência limitada** — um limite paramétrico do tempo de resposta no pior
  caso, `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, com uma forma por núcleo), provado
  sobre os módulos de `SeLe4n/Kernel/Scheduler/Liveness/`

### Objetos do núcleo e memória

- **Objetos talhados da memória untyped** — o retype talha um objeto da região
  de uma capacidade untyped, e o reset de um untyped é o do seL4 (ele limpa a
  região de forma preemptível antes do próximo retype de uma capacidade sem
  filhos). Threads, endpoints, notificações, replies, contextos de
  escalonamento e CNodes são construídos dentro da própria faixa do seu
  untyped (`carvesIntoRange`), então seu talho não usa o heap do núcleo;
  levar para lá os demais tipos e aposentar a verificação de heap do núcleo
  (`CarveRequest.heapAdmitted`) é o restante do fluxo de trabalho ativo WS-UC
- **Uma entrada no núcleo não aloca nada** — as entradas compiladas de chamada
  de sistema, falta e interrupção não fazem nenhuma alocação no heap; o talho
  de um retype aloca no máximo as células do novo objeto, e nenhuma para um
  tipo construído na faixa do seu untyped. A barreira de heap do QEMU
  (`scripts/test_qemu_heap_allocations_per_syscall.sh`) mede cada entrada na
  imagem inicializada e falha em qualquer outra contagem
- **Estruturas de dados** — o armazém de objetos é um vetor indexado pelo
  identificador do objeto (`ObjectStore`), de modo que uma leitura ou escrita
  toca uma única célula; os mapeamentos de cada espaço de endereçamento vivem
  em suas tabelas de tradução, que o núcleo percorre e escreve no lugar; um
  CNode é um vetor plano de `2^radix` slots, como no seL4; as filas de
  execução, as filas de endpoint e de notificação e as esperas de resposta são
  anéis encadeados pelos TCBs, cada um com uma fila abstrata fantasma cujo
  acordo com os ligamentos está provado. Um endpoint é um anel de espera com o
  bit de estado do seL4 (esperam remetentes ou receptores), e quem espera fica
  ordenado por prioridade, como no seL4-MCS (`WaitRing.insertByPriority`)
- **Verificar antes de escrever** — uma operação do núcleo decide toda recusa
  antes da sua primeira escrita, então uma chamada recusada não muda nada e o
  núcleo compilado nunca retém o estado antigo através de uma escrita; a
  barreira de retenção de estado (`tests/StateHoldGate.lean`) recusa qualquer
  retenção desse tipo
- **Árvore de derivação de capacidades encadeada pelos slots** — cada slot
  guarda seus elos de pai, primeiro filho e irmão (o banco de mapeamento do
  seL4), com concordância com a árvore provada; remoção, revogação (o laço
  `cteRevoke` do seL4) e transferência de slot percorrem os elos
- **VSpace** — tabelas de páginas ARMv8 com W^X imposto por quadro e
  verificações de tipo de memória que recusam um alias sem cache da RAM

### Segurança e verificação

- **Fluxo de informação de N domínios** — políticas de fluxo parametrizadas
  sobre qualquer número de domínios de segurança; uma fronteira de aplicação
  cujo comprimento é fixado por `enforcementBoundaryExtended_count` (e por
  `enforcementBoundaryPerCore_count` para a fronteira por núcleo); um teorema
  de não interferência para cada construtor de `NonInterferenceStep` (os
  fluxos pelas escritas do núcleo nos buffers de IPC ainda não estão cobertos:
  veja [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4); e
  uma trilha de auditoria de desclassificação limitada e fail-closed, lida por
  meio de uma capacidade `auditTrail`
- **Camada de provas composta** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) une o pacote de invariantes de
  cada subsistema (escalonador, capacidades, IPC e seu acoplamento com o
  escalonador, ciclo de vida, VSpace, entre subsistemas,
  coerência de TLB e de cache de instruções, shootdown de TLB, log de auditoria
  de desclassificação, e a concordância de cada estrutura encadeada com seu
  fantasma) em uma única obrigação mantida desde a inicialização em cada
  operação
- **Multinúcleo** — escalonamento por núcleo, IPC e despertar entre núcleos, e
  shootdown de TLB em trilhas por iniciador; toda entrada no núcleo roda sob um
  único ticket lock, como o núcleo SMP do seL4 roda sob sua grande trava. As
  provas valem para qualquer número de núcleos até `maxCoreCount`
  (`numCores_pos`, `numCores_le_max`), e as duas implantações rodam em quatro
  núcleos; o fluxo de trabalho de conclusão do SMP (WS-SM) está em andamento
- **Boot a partir de um construtor verificado** — o boot constrói o estado
  inicial por operações `Builder` sobre um `IntermediateState`, cada uma
  levando as testemunhas de invariantes do estado, e depois instala o estado
  construído; as verificações de boot recusam uma configuração de plataforma
  que as quebraria

## Trabalho em andamento

Cada item abaixo vai mudar algo que este README diz. O estado está em
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
e [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

- **A camada de hardware passa para Lean** — as instruções de sistema do
  núcleo viram primitivas em linha do C que o Lean gera
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`; até agora a manutenção
  de TLB e o índice do núcleo), e o boot calcula suas tabelas de tradução em
  Lean (`BootTranslation.lean`). O objetivo é uma imagem do núcleo sem Rust,
  atrás de interfaces de arquitetura, controlador de interrupções,
  temporizador e placa, para que o núcleo possa mudar de hardware; o Rust fica
  nas crates de wrappers em espaço de usuário. As interfaces estão descritas em
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **Todo objeto na memória untyped** (WS-UC) — os demais tipos passam para a
  faixa do seu untyped, os identificadores de objeto viram palavras de 32 bits
  e a verificação de heap do núcleo é aposentada
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **O restante da ABI do seL4** (WS-SX) — a entrega de faltas de timeout, os
  estados de thread do seL4, o rótulo de erro como código do seL4, as
  invocações de TCB de registradores e configuração e as de domínio, e depois o
  fechamento do fluxo de trabalho
- **Virtualização para o Odo** (WS-VZ) — o núcleo em EL2 (já desde a v0.38.18 nos núcleos com as extensões de hospedeiro), espaços de endereçamento de convidado sob tradução
  de estágio 2 (o descritor está modelado em
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/`), CPUs virtuais, saídas do
  convidado, interrupções e tempo virtuais, e dispositivos atrás de um SMMUv3
  da Arm que pertence ao núcleo
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **O número de núcleos lido no boot** — as provas já valem para qualquer
  número; as implantações ainda fixam quatro
- **Depois, nesta ordem** — o invariante levado de uma entrada à outra (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  servidores hierárquicos de largura de banda constante (WS-CB), RAM sem cache
  para dispositivos que não observam os caches (WS-UR) e um limite de tempo
  provado para cada entrada no núcleo (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## Estado atual

| Atributo | Valor |
|----------|-------|
| **Toolchain Lean** | `v4.37.1` |
| **Crates Rust** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (wrappers em espaço de usuário), `sele4n-hal` (a camada de hardware e a imagem do núcleo), `sele4n-lean-runtime` (o runtime autônomo ao qual o código compilado pelo Lean se liga) e o teste de host `sele4n-lean-boundary` |
| **Hardware alvo** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **Trilhas de boot** | Cada trilha QEMU inicializa primeiro a imagem do Raspberry Pi 5 na máquina `raspi5b` do [rpi5_machine](https://github.com/swva-technologies/rpi5_machine) e depois a imagem `virt` na máquina `virt` do QEMU; `scripts/rpi5_bench.sh` inicializa a imagem da CI numa placa real |
| **Fluxos de trabalho** | Estado de cada fluxo de trabalho aberto: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md); índice e registro de dívidas: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **Auditorias** | [`docs/audits/`](../../../docs/audits/README.md) — os artefatos da auditoria ativa; as anteriores estão arquivadas |
| **Mapa do código** | `codebase_map.json`, o inventário de declarações legível por máquina: nunca vai para o git; a CI o publica a cada push em `main` como o artefato `codebase-map` |

A versão atual e os números do código estão no [README em inglês](../../../README.md#current-state).

## Início rápido

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` constrói apenas o que `Main.lean` e os executáveis de teste
alcançam; antes de fazer commit de um arquivo `.lean`, construa seu módulo pelo
nome (`lake build <Module.Path>`). O fluxo completo está em
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md), e as regras que todo
colaborador segue estão em [`CLAUDE.md`](../../../CLAUDE.md).

## Documentação

| Comece aqui | Depois |
|-------------|--------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — fluxo de trabalho, validação, checklist de PR | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — especificação e marcos |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — manual completo | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — semântica de referência do seL4 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — cada afirmação pública, com a verificação que a sustenta | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — cada item adiado, com um responsável |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — mecânica de contribuição | [`CHANGELOG.md`](../../../CHANGELOG.md) — índice das entradas por versão em [`docs/changelog/`](../../../docs/changelog/) |

## Comandos de validação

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

Execute pelo menos `test_smoke.sh` antes de qualquer PR, e `test_full.sh` ao
alterar teoremas, invariantes ou âncoras de Tier 3. Um tier para na primeira
verificação que falha; passe `--continue` para coletar todas as falhas de uma
vez.

Depois de qualquer mudança em `rust/`, execute **as duas** trilhas Rust. Elas
cobrem metades disjuntas da mesma crate: no host, cada bloco
`#[cfg(target_arch = "aarch64")]` é removido antes que rustc ou clippy o vejam,
então a trilha de host não vê os blocos condicionais, os sítios `asm!` nem as
fontes `.S` que formam a maior parte do HAL. A trilha cruzada constrói
`sele4n-hal` para `aarch64-unknown-none-softfloat` nos dois perfis, verifica
que as fontes assembly foram montadas, analisa o alvo cruzado e desmonta os
objetos de release para provar que não usam nenhum registrador FP/SIMD. As
trilhas QEMU constroem o rpi5_machine no commit fixado em
`scripts/setup_rpi5_machine.sh` no primeiro uso; uma trilha sem um
pré-requisito é reportada como NOT RUN em vez de aprovada. A lista completa
está em [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

A bancada controla uma placa real que inicializa pela rede a partir do
computador ao lado, imprime na sua UART de depuração e é alimentada por uma
tomada inteligente, de modo que uma execução não precisa de ninguém junto à
placa. `scripts/rpi5_bench_host_setup.sh` prepara esse computador uma vez e
`scripts/rpi5_bench_eeprom.sh` o bootloader da placa; o uso está no início de
`scripts/rpi5_bench.sh`. Uma compilação de release (sem o recurso
`kernel_console` do HAL) não imprime nada e entrega a porta de depuração da
placa a um programa de usuário; toda imagem de teste é a compilação de
depuração, que a mantém.

## Arquitetura

O seLe4n é organizado em contratos em camadas, cada um com transições
executáveis e provas de preservação de invariantes verificadas por máquina:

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

## Estrutura do código-fonte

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

Cada subsistema segue a **separação Operations/Invariant**: transições em
`Operations.lean`, provas em `Invariant.lean`. O `apiInvariantBundle`
unificado agrega todos os invariantes dos subsistemas numa única obrigação de
prova. O mapa de subsistemas é [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
§5; para o inventário completo por arquivo, veja
o mapa do código.

## Comparação com o seL4

| Característica | seL4 | seLe4n |
|----------------|------|--------|
| **ABI de chamadas de sistema** | Chamadas MCS, rótulos de invocação, cargas de erro e de falta | As mesmas chamadas, numeração e invocações escolhidas por rótulo, mantidas linha a linha no seL4 17.0.0 pela tabela de conformidade, e as palavras de carga de erro do seL4; o rótulo de erro como código do seL4 e as invocações que faltam são linhas do WS-SX |
| **Escalonamento** | Contextos de escalonamento MCS com recargas de servidor esporádico | O mesmo motor de recargas, com seu invariante de conservação e o limite de um orçamento por janela (`refill_window_bound`) provados; um CBS hierárquico com raiz EDF está planejado (WS-CB) |
| **Servidores passivos** | Doação de SchedContext | Doação verificada com o invariante `donationChainAcyclic` |
| **IPC** | Uma fila por endpoint, encadeada pelos TCBs | A mesma forma: um anel de espera por endpoint com o bit de estado do seL4, encadeado pelos TCBs e ordenado por prioridade como no seL4-MCS, com remoção em O(1) de qualquer posição e o acordo dos ligamentos com uma fila fantasma provado |
| **Fluxo de informação** | Não interferência intransitiva entre as partições de um sistema configurado | Política configurável de N domínios, fronteira de aplicação fixada por `enforcementBoundaryExtended_count`, um teorema de não interferência por passo e uma trilha de auditoria controlada por capacidade para cada desclassificação autorizada |
| **Latência limitada** | Sem limite WCRT formal | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, provado sobre os módulos de vivacidade |
| **Armazém de objetos** | Objetos em endereços físicos, na memória do seu untyped | Um vetor indexado pelo identificador do objeto: uma busca ou escrita é uma célula; CNodes são vetores planos de slots como no seL4; threads, endpoints, notificações, replies, contextos de escalonamento e CNodes são construídos na faixa do seu untyped, e os demais tipos seguem no WS-UC |
| **Mapeamento de memória** | W^X não imposto pelo núcleo | W^X imposto por quadro como invariante; verificações de tipo de memória recusam um alias sem cache da RAM |
| **Provas** | Isabelle/HOL, sobre o C por refinamento | Lean 4, junto às transições executáveis; zero sorry/axiom (contagem na tabela acima) |
| **Plataforma** | HAL em nível de C | Typeclass `PlatformBinding` com contratos de fronteira tipados; uma camada de hardware em Rust cujas instruções passam para Lean (`AArch64Primitives`) |

## Licença e atribuições de terceiros

O próprio seLe4n é licenciado sob a GNU General Public License v3.0 ou
posterior (GPLv3+); consulte [`LICENSE`](../../../LICENSE) para o texto
completo. As dependências de build de terceiros (`cc`, `find-msvc-tools`,
`shlex`, todas com licença dupla `MIT OR Apache-2.0`) são usadas sob a opção
MIT; seus avisos originais de copyright e de permissão são reproduzidos na
íntegra em [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md).
Nenhum código de terceiros ligado em tempo de execução está presente no
binário do kernel — o HAL é `#![no_std]` e usa apenas `core::*`.

A exceção são os crates de espaço de usuário `sele4n-types`, `sele4n-abi` e `sele4n-sys`,
em `rust/`: eles e as contribuições a eles estão sob a licença MIT.

---

> Este documento é uma tradução do [README em inglês](../../../README.md).
> Em caso de divergência, o original em inglês prevalece.
