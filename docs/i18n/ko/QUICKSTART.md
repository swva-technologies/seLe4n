# 빠른 시작 안내서

이 안내서는 빈 컴퓨터에서 시작해 seLe4n을 빌드하고 실행하고 테스트하기까지를 안내합니다. seLe4n은 Lean 4로 작성되고 기계로 검사된 증명을 갖춘 마이크로커널입니다.

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | [Español](../es/QUICKSTART.md) | [日本語](../ja/QUICKSTART.md) | **한국어** | [العربية](../ar/QUICKSTART.md) | [Français](../fr/QUICKSTART.md) | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## 사전 요구 사항

- **운영 체제:** Linux(권장), macOS 또는 Windows의 WSL2
- **Git**과 **Bash** 호환 셸
- Lean 툴체인을 내려받기 위한 **인터넷 연결**
- 툴체인과 `.lake/` 아래 빌드 출력을 위한 **여유 디스크 공간**
- **선택: rustup**, Rust 크레이트와 커널의 대상(`aarch64-unknown-none-softfloat`)에만 필요

> **참고:** Lean을 미리 설치할 필요는 없습니다. 설정 스크립트가 elan을 설치하고, elan이 `lean-toolchain`에 적힌 Lean 버전을 가져옵니다.

## 1단계: 저장소 복제

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## 2단계: 환경 설정

```bash
./scripts/setup_lean_env.sh
```

이 스크립트는:

- Lean 버전 관리자 elan과 `lean-toolchain`의 Lean 버전(Lake 포함)을 설치합니다
- git의 pre-commit 훅(`scripts/install_git_hooks.sh`)을 설치합니다
- 테스트 도구 shellcheck와 ripgrep을 설치합니다
- `PATH`에 `rustup`이 있으면 `rust/rust-toolchain.toml`이 고정한 Rust 툴체인을 설치합니다

테스트 도구 없이:

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

`lake`를 실행하는 모든 셸에서 먼저 다음이 필요합니다:

```bash
source ~/.elan/env
```

## 3단계: 프로젝트 빌드

```bash
source ~/.elan/env && lake build
```

`lake build`는 기본 대상, 즉 `Main.lean`과 테스트 실행 파일이 닿는 모든 것을 빌드합니다. Lean은 빌드하면서 모든 증명을 검사하며, 증명 영역에는 `sorry`도 `axiom`도 없습니다. 첫 빌드는 이후의 증분 빌드보다 훨씬 오래 걸립니다.

기본 대상이 닿지 않는 모듈은 `lake build`가 빌드하지 않습니다. 그러니 `.lean` 파일을 커밋하기 전에 그 모듈을 이름으로 빌드하세요:

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## 4단계: 트레이스 하니스 실행

```bash
lake exe sele4n
```

하니스는 스케줄링, capability, IPC, 생명 주기, 정보 흐름 시나리오를 커널에 통과시킵니다. 출력은 `tests/fixtures/main_trace_smoke.expected`와 한 줄씩 같아야 하며, Tier 2가 이를 검사합니다.

## 5단계: 테스트 실행

테스트는 단계(Tier)로 나뉩니다. 각 단계는 앞의 단계를 포함하며 첫 실패에서 멈춥니다(`--continue`는 모든 실패를 모읍니다).

### Tier 0–1: 위생 검사와 빌드

```bash
./scripts/test_fast.sh
```

위생 게이트(이름, 버전, 웹사이트 링크, 공리 등)와 모든 라이브러리, 스위트, 게이트의 전체 빌드.

### Tier 0–2: 스모크 테스트(PR 전 최소 요건)

```bash
./scripts/test_smoke.sh
```

트레이스, 결정성, 부정 상태 스위트, 호스트의 Rust 테스트, 티켓 락과 부트 테이블 오라클이 더해집니다.

### Tier 0–3: 전체 테스트

```bash
./scripts/test_full.sh
```

불변식 앵커가 더해집니다. 정리, 불변식, Tier 3 앵커를 바꿀 때 필요합니다.

### Tier 0–4: 야간 테스트

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

QEMU에서의 SMP 수용 검사와 야간 후보가 더해집니다.

### Rust와 커널의 대상

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh`는 호스트에서 크레이트를 빌드하고 테스트하며(fmt와 clippy 포함), `test_aarch64_cross_build.sh`는 커널의 실제 대상용으로 빌드합니다. `rust/` 아래를 바꾼 뒤에는 둘 다 실행하세요. 호스트 빌드는 모든 `#[cfg(target_arch = "aarch64")]` 블록을 빼 버립니다.

## 프로젝트 구조

| 경로 | 내용 |
|---|---|
| `SeLe4n/Prelude.lean` | 타입이 있는 식별자, 커널 모나드 |
| `SeLe4n/Machine.lean` | 기계 상태 프리미티브 |
| `SeLe4n/Model/` | 객체 타입, 시스템 상태, 객체 저장소, 부트 빌더 |
| `SeLe4n/Kernel/Scheduler/` | 스케줄러 전이, 우선순위별 실행 큐, 활성 |
| `SeLe4n/Kernel/SchedContext/` | 스케줄링 컨텍스트: 예산, 리필, 해제 큐 |
| `SeLe4n/Kernel/Capability/` | CSpace: 조회, mint, 복사, 이동, 삭제, 취소 |
| `SeLe4n/Kernel/IPC/` | 엔드포인트와 알림 IPC, 대기 링, capability 전달 |
| `SeLe4n/Kernel/Lifecycle/` | 스레드 일시 중지와 재개, retype, 정리 |
| `SeLe4n/Kernel/Architecture/` | ARM64 페이지 테이블, 예외, 인터럽트, TLB와 캐시, 레지스터와 시스템 콜 해독 |
| `SeLe4n/Kernel/InformationFlow/` | 보안 레이블, 투영, 비간섭 |
| `SeLe4n/Kernel/Concurrency/` | 락, 메모리 모델, SMP 가정 |
| `SeLe4n/Kernel/API.lean` | 커널 공개 인터페이스와 시스템 콜 분배 |
| `SeLe4n/Platform/` | 플랫폼 계약, 부팅, Raspberry Pi 5와 QEMU `virt` 바인딩, Lean↔Rust 브리지 |
| `SeLe4n/Testing/` | 테스트 하니스와 상태 빌더 |
| `tests/` | 실행 가능한 테스트 스위트와 픽스처 |
| `rust/` | 커널의 하드웨어 계층, Lean 런타임, 사용자 공간 크레이트 |

파일 시스템이 공식 목록입니다. 전체 지도는 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5에 있습니다.

### Operations/Invariant 분리

각 커널 서브시스템은 실행 가능한 전이(`Operations.lean`)와 기계로 검사된 보존 증명(`Invariant.lean`)을 나눕니다. 두 파일 모두 같은 이름의 디렉터리에 있는 하위 모듈을 가져오기만 하는 노드일 수 있습니다.

## 편집기 설정

### VS Code

1. [Lean 4 확장](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)을 설치합니다
2. VS Code에서 프로젝트 디렉터리를 엽니다
3. 확장은 `lean-toolchain`에서 툴체인을 읽고 InfoView에 증명 상태를 보여 줍니다

### Neovim

Neovim에는 비슷한 기능을 가진 [lean.nvim](https://github.com/Julian/lean.nvim)이 있습니다.

## pre-commit 훅

설정 스크립트가 훅을 설치합니다. 직접 설치하고 확인하려면:

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

훅은:

1. 스테이징된 모든 `.lean` 모듈을 `lake build <Module.Path>`로 빌드합니다
2. 스테이징된 내용의 `sorry`를 거부합니다
3. **git 인덱스**를 대상으로 이름 게이트를 실행합니다(먼저 스테이징하고 Tier 0을 실행하세요)
4. 버전을 담은 파일이 스테이징되면 버전 일치를 확인합니다

`--no-verify`로 우회하지 마세요.

## 다음 단계

1. **개요** — [README](README.md): 아키텍처, 현재 상태, seL4와의 비교
2. **작업 흐름** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md): 명령, 규칙, PR 점검 목록
3. **핸드북** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md): 아키텍처, 증명, 하드웨어로 가는 길
4. **기여** — [기여 안내](CONTRIBUTING.md)

## 자주 겪는 문제

### `elan`이나 `lake`를 찾을 수 없음

```bash
source ~/.elan/env
```

이 줄을 `~/.bashrc`나 `~/.zshrc`에 추가하면 새 셸마다 적용됩니다.

### Lean 버전이 다름

```bash
elan show
```

활성 툴체인은 `lean-toolchain`이 지정한 것이어야 합니다. 아니라면:

```bash
elan override set "$(cat lean-toolchain)"
```

### 브랜치를 바꾼 뒤 빌드가 실패함

```bash
lake clean
lake build
```

`.lake/build` 아래의 빌드 출력을 버리고 다시 빌드합니다.

### Rust 대상이 없음

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml`은 `rust/` 안에서만 적용됩니다. cargo는 그곳에서 실행하고, 루트에서 `--manifest-path`로 실행하지 마세요.

---

> 이 문서는 [영어 README](../../../README.md#quick-start)의 빠른 시작과 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)의 일부를 번역한 것입니다. 차이가 있으면 영어판이 우선합니다.
