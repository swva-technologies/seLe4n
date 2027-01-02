# Contribuindo com o seLe4n

Obrigado por contribuir com o seLe4n — um micronúcleo voltado para produção, escrito em Lean 4 com provas verificadas por máquina.

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | [Español](../es/CONTRIBUTING.md) | [日本語](../ja/CONTRIBUTING.md) | [한국어](../ko/CONTRIBUTING.md) | [العربية](../ar/CONTRIBUTING.md) | [Français](../fr/CONTRIBUTING.md) | **Português** | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

Este documento é uma tradução de [CONTRIBUTING.md](../../../CONTRIBUTING.md); em caso de divergência, vale a versão em inglês.

## Licença

O seLe4n é licenciado sob a [GNU General Public License v3.0 ou posterior](../../../LICENSE). Ao enviar um pull request ou código para este projeto, você concorda que suas contribuições serão licenciadas sob a mesma licença GPL-3.0-or-later. Você também declara ter o direito de enviar a contribuição sob esta licença.

As crates de espaço de usuário `sele4n-types`, `sele4n-abi` e `sele4n-sys` em `rust/` são a exceção: são licenciadas sob MIT, e suas contribuições a elas serão licenciadas sob a licença MIT do arquivo `LICENSE` de cada crate.

As dependências Rust usadas apenas na compilação são MIT/Apache-2.0; a atribuição delas está em [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). O binário do núcleo em execução não contém nenhuma crate de terceiros.

## Caminho do contribuidor em 5 minutos

1. **Fluxo de trabalho + padrões:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **Níveis de teste:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **Política de CI:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **Escopo do projeto + workstreams:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **Auditoria mais recente:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **Dívida registrada:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

Manual completo: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## Política de branches

- **Nunca faça push direto para `main`.** Abra um branch de funcionalidade, envie-o e deixe o mantenedor fazer o merge por PR.
- Uma fatia coerente por branch. Se uma fatia crescer mais do que o esperado, divida-a antes de pedir revisão.
- Identificadores de workstream vão nas mensagens de commit e na descrição do PR, não em nomes de identificadores (veja "Internal-first naming" em [`CLAUDE.md`](../../../CLAUDE.md)).

## Hook de pre-commit (obrigatório)

Antes do seu primeiro commit, instale o hook de pre-commit:

```bash
./scripts/install_git_hooks.sh
```

O hook compila cada módulo `.lean` modificado com `lake build <Module>` e rejeita qualquer commit que introduza um `sorry`. **Não o contorne com `--no-verify`** — se ele bloquear um commit, corrija a causa.

`scripts/setup_lean_env.sh` executa o instalador automaticamente; a CI roda `./scripts/install_git_hooks.sh --check` na própria cópia para confirmar que o instalador foi até o fim, de modo que uma regressão no caminho de instalação automática faz todo PR falhar.

## Validação exigida antes de abrir um PR

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

Para mudanças no lado Rust, rode também a validação Rust completa (o que a CI e o `test_smoke.sh` de fato rodam — ela soma ao teste simples do workspace os testes com `--features std`, a suíte de conformidade da ABI, `cargo fmt --check` e o clippy em todos os targets):

```bash
./scripts/test_rust.sh
```

Para mudanças na ABI ou na camada de decodificação, rode também:

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## Convenção de tamanho de arquivo (teto de 2000 linhas)

Módulos `.lean` de produção DEVERIAM ficar abaixo de **2000 linhas**. É uma orientação, não uma verificação — vários módulos carregados de provas a ultrapassam (a lista mantida fica em `docs/agent_guide/LARGE_FILES.md`, em "Known large files") — e, quando dividir faz sentido, a solução é um hub de reexportação com módulos filhos (exemplos: `SeLe4n/Kernel/IPC/Invariant/Structural.lean`, `SeLe4n/Kernel/Capability/Invariant/Preservation.lean` e `SeLe4n/Kernel/Lifecycle/Operations.lean`). Arquivos hub só importam e reexportam, de modo que as instruções `import` existentes continuam funcionando sem mudança após a divisão.

Se a sua mudança levar um arquivo acima do teto, planeje a divisão no mesmo PR — as divisões WS-AN AN3-C / AN4-F / AN4-G em [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) mostram o procedimento.

O `CHANGELOG.md` e os demais conteúdos de documentação ou históricos estão isentos do teto.

## Requisitos de um PR

- Identifique os workstreams que avançam; cite a auditoria ou subtarefa de origem no corpo do commit, **não** em nomes de identificadores.
- Mantenha o escopo em uma fatia coerente.
- As transições devem ser determinísticas (sucesso ou falha explícitos).
- Atualizações de invariantes e teoremas acompanham as mudanças de implementação.
- Sincronize a documentação no mesmo PR — README, SPEC, GitBook, o arquivo de entrada do changelog e as métricas (`./scripts/sync_documentation_metrics.sh`) se fontes Lean mudaram.
- Não renomeie nem remova caminhos linkados pelo site sem atualizar `scripts/website_link_manifest.txt` (o nível 0 verifica isso).
- Não introduza nenhum `sorry` / `axiom` / `native_decide` em `SeLe4n/` ou `Main.lean`.
- A lista de verificação completa está em [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

## Nota de segurança da CI (DOC-M08)

Os workflows de CI em `.github/workflows/` usam exclusivamente o gatilho `pull_request` (não `pull_request_target`). Isso é deliberado: `pull_request` roda o workflow sobre o commit HEAD do PR sem acesso aos segredos do repositório, então um PR malicioso não consegue extrair tokens. Workflows que precisam de acesso de escrita (por exemplo, marcar versões) ficam em arquivos próprios e protegidos, que só rodam em `push` para um branch protegido e são revisados manualmente.

Se você adicionar um workflow, use `pull_request` por padrão. Mudar para `pull_request_target` exige uma revisão de segurança documentada na descrição do PR.
