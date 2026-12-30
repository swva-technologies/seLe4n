# seLe4n에 기여하기

seLe4n에 기여해 주셔서 감사합니다. seLe4n은 Lean 4로 작성되고 기계로 검증된 증명을 갖춘, 실제 운용을 목표로 하는 마이크로커널입니다.

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | [Español](../es/CONTRIBUTING.md) | [日本語](../ja/CONTRIBUTING.md) | **한국어** | [العربية](../ar/CONTRIBUTING.md) | [Français](../fr/CONTRIBUTING.md) | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

이 문서는 [CONTRIBUTING.md](../../../CONTRIBUTING.md)의 번역입니다. 내용이 다르면 영어판이 우선합니다.

## 라이선스

seLe4n은 [GNU General Public License v3.0 이상](../../../LICENSE)으로 라이선스됩니다. 이 프로젝트에 풀 리퀘스트나 코드를 제출하면, 기여물이 같은 GPL-3.0-or-later 라이선스로 라이선스되는 데 동의하는 것입니다. 또한 이 라이선스로 기여물을 제출할 권리가 있음을 보증하는 것입니다.

예외는 `rust/` 아래의 사용자 공간 크레이트 `sele4n-types`, `sele4n-abi`, `sele4n-sys`입니다. 이들은 MIT 라이선스이며, 이들에 대한 기여는 각 크레이트의 `LICENSE` 파일에 있는 MIT 라이선스로 라이선스됩니다.

빌드할 때만 쓰는 Rust 의존성은 MIT/Apache-2.0이며, 저작자 표시는 [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md)에 있습니다. 실행 시의 커널 바이너리에는 서드파티 크레이트가 전혀 들어 있지 않습니다.

## 5분 기여자 안내

1. **워크플로와 표준:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **테스트 단계:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **CI 정책:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **프로젝트 범위와 워크스트림:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **최신 감사:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **등록된 부채:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

전체 핸드북: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## 브랜치 정책

- **`main`에 직접 푸시하지 마세요.** 기능 브랜치를 만들어 푸시하고, 메인테이너가 PR로 병합하게 하세요.
- 브랜치 하나에는 일관된 작업 하나만 담습니다. 예상보다 커지면 리뷰를 요청하기 전에 나누세요.
- 워크스트림 ID는 커밋 메시지와 PR 설명에 쓰고, 식별자 이름에는 넣지 않습니다([`CLAUDE.md`](../../../CLAUDE.md)의 "Internal-first naming" 참고).

## pre-commit 훅(필수)

첫 커밋 전에 pre-commit 훅을 설치하세요:

```bash
./scripts/install_git_hooks.sh
```

이 훅은 변경된 각 `.lean` 모듈을 `lake build <Module>`로 빌드하고, `sorry`를 들여오는 커밋을 거부합니다. **`--no-verify`로 우회하지 마세요.** 커밋이 막히면 원인을 고치세요.

`scripts/setup_lean_env.sh`가 설치 프로그램을 자동으로 실행합니다. CI는 자체 체크아웃에서 `./scripts/install_git_hooks.sh --check`를 실행해 설치 프로그램이 끝까지 실행되었는지 확인하므로, 자동 설치 경로가 망가지면 모든 PR이 실패합니다.

## PR을 열기 전에 필요한 검증

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

Rust 쪽 변경이라면 Rust 전체 검증도 실행하세요(CI와 `test_smoke.sh`가 실제로 실행하는 것으로, 단순한 워크스페이스 테스트에 더해 `--features std` 테스트, ABI 적합성 테스트 모음, `cargo fmt --check`, 모든 타깃에 대한 clippy를 실행합니다):

```bash
./scripts/test_rust.sh
```

ABI나 디코드 계층을 바꿨다면 다음도 실행하세요:

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## 파일 크기 규약(2000줄 상한)

프로덕션 `.lean` 모듈은 **2000줄** 미만을 유지해야 합니다. 이는 지침이지 검사가 아닙니다. 증명이 많은 여러 모듈이 이를 넘습니다(관리되는 목록은 `docs/agent_guide/LARGE_FILES.md`의 "Known large files"에 있습니다). 분할이 적절할 때는 재내보내기 허브와 하위 모듈로 나눕니다(예: `SeLe4n/Kernel/IPC/Invariant/Structural.lean`, `SeLe4n/Kernel/Capability/Invariant/Preservation.lean`, `SeLe4n/Kernel/Lifecycle/Operations.lean`). 허브 파일은 가져오기와 재내보내기만 하므로, 분할 뒤에도 기존 `import` 문이 그대로 동작합니다.

변경으로 파일이 상한을 넘으면 같은 PR에서 분할을 계획하세요. [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)의 WS-AN AN3-C / AN4-F / AN4-G 분할이 절차를 보여 줍니다.

`CHANGELOG.md`와 그 밖의 문서·이력 내용은 상한에서 제외됩니다.

## PR 요건

- 진행하는 워크스트림을 밝히고, 계기가 된 감사나 하위 작업은 커밋 본문에 적습니다. 식별자 이름에는 **넣지 않습니다**.
- 범위를 일관된 작업 하나로 제한합니다.
- 상태 전이는 결정적이어야 합니다(성공 또는 실패를 명시).
- 불변식과 정리의 갱신은 구현 변경과 함께 합니다.
- 같은 PR에서 문서를 동기화합니다. README, SPEC, GitBook, 변경 기록 항목 파일, 그리고 Lean 소스가 바뀌었다면 지표(`./scripts/sync_documentation_metrics.sh`)입니다.
- 웹사이트가 링크하는 경로는 `scripts/website_link_manifest.txt`를 갱신하지 않고 이름을 바꾸거나 지우지 마세요(Tier 0이 검사합니다).
- `SeLe4n/`이나 `Main.lean`에 `sorry` / `axiom` / `native_decide`를 들여오지 마세요.
- 전체 체크리스트는 [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)에 있습니다.

## CI 보안 참고(DOC-M08)

`.github/workflows/`의 CI 워크플로는 `pull_request` 트리거만 사용합니다(`pull_request_target`은 쓰지 않습니다). 이는 의도된 것입니다. `pull_request`는 저장소 비밀에 접근하지 못하는 상태로 PR의 HEAD 커밋에서 워크플로를 실행하므로, 악의적인 PR이 토큰을 빼낼 수 없습니다. 쓰기 권한이 필요한 워크플로(예: 릴리스 태그 지정)는 별도의 보호된 파일에 있으며, 보호된 브랜치로의 `push`에서만 실행되고 사람이 검토합니다.

새 워크플로를 추가할 때는 기본으로 `pull_request`를 쓰세요. `pull_request_target`으로 바꾸려면 PR 설명에 기록된 보안 검토가 필요합니다.
