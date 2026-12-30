<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n 로고" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Security" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="License" /></a>
</p>

<p align="center">
  Lean 4로 작성된 기계 검증 증명을 갖춘 마이크로커널로,
  <a href="https://sel4.systems">seL4</a> 아키텍처에서 영감을 받았습니다.
  첫 번째 하드웨어 대상: <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    다음의 도움으로 정성껏 만들었습니다:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>이 커널을 그에 맞게 취급하십시오</strong>
  </div>
</p>

<p align="center">
  <a href="../zh-CN/README.md">简体中文</a> ·
  <a href="../es/README.md">Español</a> ·
  <a href="../ja/README.md">日本語</a> ·
  **한국어** ·
  <a href="../ar/README.md">العربية</a> ·
  <a href="../fr/README.md">Français</a> ·
  <a href="../pt-BR/README.md">Português</a> ·
  <a href="../ru/README.md">Русский</a> ·
  <a href="../de/README.md">Deutsch</a> ·
  <a href="../hi/README.md">हिन्दी</a> ·
  <a href="../uk/README.md">Українська</a>
</p>

---

## seLe4n이란?

seLe4n은 Lean 4로 처음부터 만든 마이크로커널입니다. 모든 커널 전이는 실행 가능한
순수 함수이며, 모든 불변식은 Lean 커널이 검사합니다. 프로덕션 증명 영역에는
`sorry`도 `axiom`도 없습니다. 같은 Lean 코드가 네이티브 코드로 컴파일되어, 작은
하드웨어 계층과 함께 대상 기기에서 부팅되는 커널 이미지로 링크됩니다. 이 계층은
지금 Rust로 작성되어 있으며 Lean으로 옮겨 가는 중입니다(아래 "진행 중인 작업" 참조).

이 프로젝트는 seL4의 capability 기반 보안 모델을 유지하고, 점점 더 seL4의 사용자에게
보이는 ABI까지 따르면서, Lean으로 더 많은 것을 증명하고 seL4가 남긴 빈틈을
강화합니다. 전체 명세는 [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)이며,
아래 항목은 그 명세로 들어가는 입구입니다.

### seL4의 ABI

- **seL4-MCS의 시스템 콜** — MCS의 시스템 콜 11개(`Call` … `Yield`)를 seL4와 같은
  번호로 `x7`에 둡니다. 연산은 시스템 콜, 호출된 capability의 타입, 메시지 레이블로
  선택됩니다(`Syscall.selectOperation`). seL4와 같습니다
- **seL4의 오류 및 폴트 페이로드** — `LookupFault`, seL4 메시지 레지스터 순서로
  놓인 오류 프레임의 페이로드 워드, 수신 측 capability 폴트, `Restart` 상태, 추가
  capability로 전달되는 capability 인자, 그리고 capability 안에 담긴 가드와 단일
  `resolveAddressBits`
- **seL4의 호출** — CNode, untyped retype과 리셋, 프레임과 페이지 테이블, ASID
  제어와 ASID 풀(풀 삭제 포함), 캐시 유지 관리와 `GetAddress`, IRQ, 스케줄링
  컨텍스트 호출, 그리고 우선순위, 주소 공간, IPC 버퍼, 일시 중지, 재개, 알림,
  타임아웃 엔드포인트를 위한 TCB 호출을 seL4의 레이블로 제공하며, 각 호출은 seL4가
  검사하는 권한을 검사합니다(seL4가 검사하지 않으면 검사하지 않음). 적합성 표
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean)은
  seL4의 시스템 콜과 호출 레이블마다 한 행씩 seLe4n에서의 상태를 적고,
  `sel4LabelRows_agree`가 이를 커널과 대조합니다
- seL4 ABI의 나머지 작업은 진행 중인 워크스트림 WS-SX입니다. seL4의 스레드 상태,
  타임아웃 폴트 전달(타임아웃 핸들러 슬롯과 `TCB_SetTimeoutEndpoint`는 이미
  있음), seL4 코드로서의 오류 레이블, 나머지 TCB 및 도메인 호출입니다. 그 행들은
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)에
  있습니다

### 스케줄링과 실시간

- **capability로서의 스케줄링 컨텍스트** — CPU 시간은 커널 객체입니다.
  `SchedContext`는 seL4-MCS의 예산, 주기, 리필을 담고, 코어의 `SchedControl` 권한으로
  설정되며, capability를 통해 스레드에 바인딩됩니다. 그 불변식(`budgetWithinBounds`,
  `refillsConserved`)은 최상위 번들에 포함됩니다. 대역폭 격리는
  `refill_window_bound`입니다. 컨텍스트는 한 주기 길이의 어떤 창에서도 예산보다 오래
  실행되지 않으며, 이는 seL4-MCS의 슬라이딩 윈도 보장입니다. 반대 방향(승인된
  서버는 매 창마다 예산을 받는다)을 더하는, EDF 루트를 가진 계층형 고정 대역폭
  스케줄러는 계획된 워크스트림 WS-CB입니다
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **수동 서버** — 서버는 IPC 동안 클라이언트가 기부한 스케줄링 컨텍스트로 실행됩니다.
  `donationChainAcyclic`이 순환 기부를 배제합니다
- **상수 시간 스케줄링** — seL4처럼 도메인과 우선순위마다 준비 큐 하나와 비트맵을
  둡니다. 스레드의 선택, 추가, 제거는 정해진 단계 수로 끝나며, 선택된 스레드가 가장
  높은 우선순위임이 증명됨(`chooseThreadEffectiveOnCore_selects_highest`)
- **유계 지연** — 최악 응답 시간의 매개변수 상한
  `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, 코어별 형태 포함)를
  `SeLe4n/Kernel/Scheduler/Liveness/`의 모듈에서 증명합니다

### 커널 객체와 메모리

- **untyped 메모리에서 잘라 낸 객체** — retype은 untyped capability의 영역에서 객체를
  잘라 내고, untyped 리셋은 seL4와 같습니다(자식이 없는 capability의 다음 retype
  전에 영역을 선점 가능하게 지웁니다). 스레드, 엔드포인트, 알림, 응답, 스케줄링
  컨텍스트, CNode는 그 untyped 자신의 범위 안에 만들어지므로(`carvesIntoRange`)
  잘라 내는 데 커널 힙이 필요 없습니다. 나머지 종류도 그곳으로 옮기고 커널의 힙
  검사(`CarveRequest.heapAdmitted`)를 없애는 일이 진행 중인 워크스트림 WS-UC의
  나머지입니다
- **커널 진입은 아무것도 할당하지 않는다** — 컴파일된 시스템 콜, 폴트, 인터럽트
  진입은 힙 할당을 하지 않습니다. retype의 잘라 내기는 많아야 새 객체 자신의 셀만
  할당하며, untyped의 범위 안에 만들어지는 종류에는 아무것도 할당하지 않습니다. QEMU
  힙 게이트(`scripts/test_qemu_heap_allocations_per_syscall.sh`)가 부팅된 이미지에서
  모든 진입을 측정하고, 다른 값이면 실패합니다
- **자료 구조** — 객체 저장소는 객체 ID로 색인되는 배열(`ObjectStore`)이어서 조회나
  쓰기가 셀 하나만 건드립니다. 각 주소 공간의 매핑은 그 변환 테이블에 있으며, 커널이
  이를 따라가며 제자리에서 씁니다. CNode는 seL4와 같이 `2^radix`개 슬롯의 평면
  배열입니다. 실행 큐, 엔드포인트·알림 큐, 응답 대기자는 TCB를 통해 연결된 링이며,
  각각 링크와의 일치가 증명된 고스트 추상 큐를 가집니다. 엔드포인트는 하나의 대기
  링과 seL4의 상태 비트(송신자와 수신자 중 누가 기다리는지)이며, 대기자는 seL4-MCS와
  같이 우선순위 순으로 놓입니다(`WaitRing.insertByPriority`)
- **쓰기 전에 검사** — 커널 연산은 첫 쓰기 전에 모든 거부를 결정하므로 거부된 호출은
  아무것도 바꾸지 않으며, 컴파일된 커널은 쓰기를 가로질러 옛 상태를 붙들지
  않습니다. 상태 보유 게이트(`tests/StateHoldGate.lean`)가 그런 보유를 모두
  거부합니다
- **슬롯으로 연결된 capability 파생 트리** — 각 슬롯은 부모, 첫 자식, 형제 링크(seL4의
  매핑 데이터베이스)를 가지며 트리와의 일치가 증명되어 있습니다. 삭제, 취소(seL4의
  `cteRevoke` 루프), 슬롯 이전은 링크를 따라갑니다
- **VSpace** — 프레임별 W^X를 강제하는 ARMv8 페이지 테이블과, RAM의 비캐시 별칭을
  거부하는 메모리 타입 검사

### 보안과 검증

- **N 도메인 정보 흐름** — 임의 개수의 보안 도메인에 걸친 매개변수화된 흐름 정책,
  길이를 `enforcementBoundaryExtended_count`가 고정하는 강제 경계(코어별 경계는
  `enforcementBoundaryPerCore_count`), `NonInterferenceStep`의 각 생성자에 대한
  비간섭 정리(커널의 IPC 버퍼 쓰기를 거치는 흐름은 아직 다루지 않음:
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4 참조), 그리고
  `auditTrail` capability로 읽는, 유계이며 실패 시 닫히는 기밀 해제 감사 기록
- **합성된 증명 계층** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`)은 각 서브시스템의 불변식 번들(스케줄러,
  capability, IPC와 그 스케줄러 결합, 생명주기, VSpace, 서브시스템
  간, TLB·명령 캐시 일관성, TLB 슈트다운, 기밀 해제 감사 로그, 그리고 연결 구조 각각과
  그 고스트의 일치)을 하나의 의무로 묶어 부팅부터 모든 연산에 걸쳐 유지합니다
- **멀티코어** — 코어별 스케줄링, 코어 간 IPC와 깨우기, 그리고 시작 코어별 레인으로
  하는 TLB 슈트다운. seL4의 SMP 커널이 큰 락 아래에서 돌듯이 모든 커널 진입은 하나의
  티켓 락 아래에서 돕니다. 증명은 `maxCoreCount`까지의 어떤 코어 수에도
  성립하며(`numCores_pos`, `numCores_le_max`), 두 배포 모두 네 코어에서 돕니다. SMP
  마무리 워크스트림(WS-SM)이 진행 중입니다
- **검사된 빌더로부터의 부팅** — 부팅은 `IntermediateState` 위의 `Builder` 연산으로
  초기 상태를 만들고, 각 연산은 상태의 불변식 증거를 함께 가지고 다니며, 그다음 만든
  상태를 설치합니다. 부팅 검사는 이를 깨뜨릴 플랫폼 구성을 거부합니다

## 진행 중인 작업

아래 각 항목은 이 README가 말하는 내용의 일부를 바꿉니다. 상태는
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)와
[`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)에 있습니다.

- **하드웨어 계층을 Lean으로** — 커널의 시스템 명령은 Lean이 생성하는 C 코드의
  인라인 프리미티브가 됩니다(`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`;
  지금까지 TLB 유지 관리와 코어 번호). 부팅은 변환 테이블을 Lean에서
  계산합니다(`BootTranslation.lean`). 목표는 아키텍처, 인터럽트 컨트롤러, 타이머,
  보드 인터페이스 뒤에 있는, Rust 없는 커널 이미지로, 커널을 다른 하드웨어로 옮길 수
  있게 하는 것입니다. Rust는 사용자 공간 래퍼 크레이트에 남습니다. 인터페이스는
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4에
  있습니다
- **모든 객체를 untyped 메모리에**(WS-UC) — 나머지 종류가 untyped의 범위로 옮겨 가고,
  객체 ID는 32비트 워드가 되며, 커널의 힙 검사는 사라집니다
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **seL4 ABI의 나머지**(WS-SX) — 타임아웃 폴트 전달, seL4의 스레드 상태, seL4
  코드로서의 오류 레이블, 레지스터와 구성의 TCB 호출, 도메인 호출, 그다음
  워크스트림 종료
- **Odo를 위한 가상화**(WS-VZ) — EL2의 커널(호스트 확장을 갖춘 코어에서는 v0.38.18부터 이미 동작), 2단계 변환
  아래의 게스트 주소 공간(기술자는 `SeLe4n/Kernel/Architecture/Stage2Descriptor/`에
  모델링됨), 가상 CPU, 게스트 종료, 가상 인터럽트와 시간, 그리고 커널이 소유한 Arm
  SMMUv3 뒤의 장치
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **코어 수를 부팅 때 읽기** — 증명은 이미 어떤 수에도 성립합니다. 배포는 아직 넷으로
  고정합니다
- **그 뒤, 이 순서로** — 진입을 가로질러 유지되는 불변식(WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  계층형 상수 대역폭 서버(WS-CB), 캐시를 관찰하지 않는 장치를 위한 비캐시
  RAM(WS-UR), 그리고 모든 커널 진입의 증명된 시간 상한(WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## 현재 상태

| 항목 | 값 |
|------|-----|
| **Lean 툴체인** | `v4.37.1` |
| **Rust 크레이트** | `sele4n-types`, `sele4n-abi`, `sele4n-sys`(사용자 공간 래퍼), `sele4n-hal`(커널의 하드웨어 계층과 이미지), `sele4n-lean-runtime`(Lean으로 컴파일한 코드가 링크하는 독립 런타임), 그리고 호스트 테스트 `sele4n-lean-boundary` |
| **대상 하드웨어** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **부팅 레인** | 모든 QEMU 레인은 먼저 [rpi5_machine](https://github.com/swva-technologies/rpi5_machine)의 `raspi5b` 머신에서 Raspberry Pi 5 이미지를 부팅하고, 이어서 QEMU의 `virt`에서 `virt` 이미지를 부팅합니다. `scripts/rpi5_bench.sh`는 CI가 만든 이미지를 실제 보드에서 부팅합니다 |
| **워크스트림** | 열린 각 워크스트림의 상태: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md); 색인과 부채 대장: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **감사** | [`docs/audits/`](../../../docs/audits/README.md) — 현재 감사의 산출물. 이전 감사는 보관됨 |
| **코드베이스 맵** | `codebase_map.json`, 기계가 읽을 수 있는 선언 목록: 커밋되지 않으며, CI가 `main`에 푸시할 때마다 `codebase-map` 아티팩트로 게시합니다 |

현재 버전과 코드 수치는 [영어 README](../../../README.md#current-state)에 있습니다.

## 빠른 시작

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build`는 `Main.lean`과 테스트 실행 파일에서 도달 가능한 것만 빌드합니다.
`.lean` 파일을 커밋하기 전에 해당 모듈을 이름으로 빌드하세요
(`lake build <Module.Path>`). 전체 작업 흐름은
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)에, 모든 기여자가 따르는 규칙은
[`CLAUDE.md`](../../../CLAUDE.md)에 있습니다.

## 문서

| 여기서 시작 | 다음 |
|-------------|------|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — 작업 흐름, 검증, PR 체크리스트 | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — 명세와 마일스톤 |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — 전체 핸드북 | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — seL4 참조 의미론 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — 공개된 각 주장과 이를 뒷받침하는 검사 | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — 미뤄 둔 각 항목과 담당자 |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — 기여 절차 | [`CHANGELOG.md`](../../../CHANGELOG.md) — [`docs/changelog/`](../../../docs/changelog/)에 있는 버전별 항목의 색인 |

## 검증 명령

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

모든 PR 전에 최소 `test_smoke.sh`를 실행하고, 정리·불변식·Tier 3 앵커를 바꿀 때는
`test_full.sh`를 실행하세요. 각 티어는 처음 실패한 검사에서 멈춥니다. `--continue`를
넘기면 모든 실패를 한 번에 모을 수 있습니다.

`rust/` 아래를 바꾼 뒤에는 Rust **두** 레인을 모두 실행하세요. 둘은 같은 크레이트의
서로소인 절반을 다룹니다. 호스트에서는 모든 `#[cfg(target_arch = "aarch64")]` 블록이
rustc나 clippy가 보기 전에 제거되므로, 호스트 레인은 HAL의 대부분을 이루는 조건부
블록, `asm!` 위치, `.S` 소스를 보지 못합니다. 크로스 레인은 `sele4n-hal`을
`aarch64-unknown-none-softfloat`용으로 두 프로필에서 빌드하고, 어셈블리 소스가 실제로
어셈블되었는지 확인하고, 크로스 대상에 lint를 돌리고, release 객체를 역어셈블하여
FP/SIMD 레지스터를 쓰지 않음을 증명합니다. QEMU 레인은 처음 사용할 때
`scripts/setup_rpi5_machine.sh`에 고정된 커밋의 rpi5_machine을 빌드합니다. 전제
조건이 없는 레인은 통과가 아니라 NOT RUN으로 보고됩니다. 전체 목록은
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)에 있습니다.

테스트 벤치는 실제 보드를 다룹니다. 보드는 옆 컴퓨터에서 네트워크로 부팅하고, 디버그
UART로 출력하며, 스마트 플러그로 전원을 받으므로 실행할 때 보드 옆에 사람이 있을
필요가 없습니다. `scripts/rpi5_bench_host_setup.sh`가 그 컴퓨터를 한 번 설정하고
`scripts/rpi5_bench_eeprom.sh`가 보드의 부트로더를 설정합니다. 사용법은
`scripts/rpi5_bench.sh` 첫머리에 있습니다. 릴리스 빌드(HAL 기능 `kernel_console`
없음)는 아무것도 출력하지 않고 보드의 디버그 포트를 사용자 프로그램에 넘깁니다. 모든
테스트 이미지는 그 포트를 유지하는 디버그 빌드입니다.

## 아키텍처

seLe4n은 계층형 계약으로 구성되며, 각 계층은 실행 가능한 전이와 기계 검사된 불변식
보존 증명을 가집니다.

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

## 소스 구조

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

각 서브시스템은 **Operations/Invariant 분리**를 따릅니다. 전이는
`Operations.lean`에, 증명은 `Invariant.lean`에 있습니다. 통합된
`apiInvariantBundle`이 모든 서브시스템 불변식을 하나의 증명 의무로 모읍니다.
서브시스템 지도는 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5, 파일별 전체
목록은 코드베이스 맵을 보세요.

## seL4와의 비교

| 기능 | seL4 | seLe4n |
|------|------|--------|
| **시스템 콜 ABI** | MCS 시스템 콜, 호출 레이블, 오류·폴트 페이로드 | 같은 시스템 콜, 같은 번호, 레이블로 선택하는 호출이며, 적합성 표가 한 행씩 seL4 17.0.0과 대조합니다. seL4 오류의 페이로드 워드도 같습니다. seL4 코드로서의 오류 레이블과 나머지 호출은 WS-SX의 행입니다 |
| **스케줄링** | 산발 서버 리필을 갖춘 MCS 스케줄링 컨텍스트 | 같은 리필 엔진. 보존 불변식과 창당 예산 하나의 상한(`refill_window_bound`)이 증명됨. EDF 루트를 가진 계층형 CBS 계획(WS-CB) |
| **수동 서버** | SchedContext 기부 | `donationChainAcyclic` 불변식을 갖춘 검증된 기부 |
| **IPC** | 엔드포인트마다 하나의 큐, TCB를 통해 연결 | 같은 모양: 엔드포인트마다 seL4의 상태 비트를 가진 대기 링 하나가 TCB를 통해 연결되고, seL4-MCS처럼 우선순위 순이며, 어느 위치에서든 O(1)로 제거되고, 고스트 큐와의 링크 일치가 증명됨 |
| **정보 흐름** | 구성된 시스템의 파티션 사이의 비추이적 비간섭 | 설정 가능한 N 도메인 정책, `enforcementBoundaryExtended_count`로 고정된 강제 경계, 단계별 비간섭 정리, 승인된 모든 기밀 해제에 대한 capability 제어 감사 기록 |
| **유계 지연** | 형식적 WCRT 상한 없음 | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, 활성 모듈에서 증명 |
| **객체 저장소** | 물리 주소에 있는, 그 untyped의 메모리 안의 객체 | 객체 ID로 색인되는 배열: 조회나 쓰기가 셀 하나. CNode는 seL4와 같이 평면 슬롯 배열. 스레드, 엔드포인트, 알림, 응답, 스케줄링 컨텍스트, CNode는 untyped의 범위 안에 만들어지며, 나머지 종류는 WS-UC에서 이어집니다 |
| **메모리 매핑** | 커널이 W^X를 강제하지 않음 | 프레임별 W^X를 불변식으로 강제. 메모리 타입 검사가 RAM의 비캐시 별칭을 거부 |
| **증명** | Isabelle/HOL, 정제를 통해 C 코드 대상 | Lean 4, 실행 가능한 전이와 같은 곳. sorry/axiom 0(개수는 위 표) |
| **플랫폼** | C 수준 HAL | 타입이 있는 경계 계약을 가진 `PlatformBinding` 타입클래스, 그리고 명령이 Lean으로 옮겨 가는 Rust 하드웨어 계층(`AArch64Primitives`) |

## 라이선스 및 서드파티 저작자 표시

seLe4n 자체는 GNU General Public License v3.0 이상(GPLv3+)으로 라이선스됩니다.
전문은 [`LICENSE`](../../../LICENSE)를 참조하십시오. 서드파티 빌드 의존성(`cc`,
`find-msvc-tools`, `shlex`, 모두 `MIT OR Apache-2.0` 이중 라이선스)은 MIT
옵션으로 사용되며, 각 업스트림의 저작권 및 허가 고지는
[`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md)에 원문 그대로
수록되어 있습니다. 커널 바이너리에는 런타임에 링크되는 서드파티 코드가 전혀
없습니다 — HAL은 `#![no_std]`이며 `core::*`만 사용합니다.

예외로 `rust/` 아래의 사용자 공간 크레이트 `sele4n-types`, `sele4n-abi`, `sele4n-sys`와 이에 대한 기여물에는 MIT 라이선스가 적용됩니다.

---

> 이 문서는 [English README](../../../README.md)의 번역입니다.
> 원문과 번역본 사이에 차이가 있는 경우, 영문 원본이 우선합니다.
