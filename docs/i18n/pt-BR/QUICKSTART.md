# Guia de início rápido

Este guia leva de uma máquina vazia a um seLe4n compilado, executado e testado: um micronúcleo escrito em Lean 4 com provas verificadas por máquina.

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | [Español](../es/QUICKSTART.md) | [日本語](../ja/QUICKSTART.md) | [한국어](../ko/QUICKSTART.md) | [العربية](../ar/QUICKSTART.md) | [Français](../fr/QUICKSTART.md) | **Português** | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## Pré-requisitos

- **Sistema operacional:** Linux (recomendado), macOS ou WSL2 no Windows
- **Git** e um shell compatível com **Bash**
- **Conexão com a Internet** para baixar o conjunto de ferramentas do Lean
- **Espaço livre em disco** para as ferramentas e a saída de compilação em `.lake/`
- **Opcional: rustup**, só para os crates Rust e o alvo do núcleo (`aarch64-unknown-none-softfloat`)

> **Nota:** não é preciso instalar o Lean antes. O script de configuração instala o elan, e o elan baixa a versão do Lean que `lean-toolchain` indica.

## Passo 1: Clonar o repositório

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## Passo 2: Configurar o ambiente

```bash
./scripts/setup_lean_env.sh
```

O script:

- instala o elan, o gerenciador de versões do Lean, e a versão do Lean de `lean-toolchain` (com o Lake)
- instala o hook de pre-commit do git (`scripts/install_git_hooks.sh`)
- instala as ferramentas de teste shellcheck e ripgrep
- instala o conjunto de ferramentas Rust fixado em `rust/rust-toolchain.toml` se `rustup` estiver no `PATH`

Sem as ferramentas de teste:

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

Todo shell que executa `lake` precisa antes de:

```bash
source ~/.elan/env
```

## Passo 3: Compilar o projeto

```bash
source ~/.elan/env && lake build
```

`lake build` compila os alvos padrão: tudo o que `Main.lean` e os executáveis de teste alcançam. O Lean verifica cada prova ao compilar; a superfície de provas não contém nenhum `sorry` nem nenhum `axiom`. A primeira compilação demora bem mais que as seguintes, incrementais.

`lake build` não compila um módulo que os alvos padrão não alcançam. Por isso, antes de fazer commit de um arquivo `.lean`, compile o módulo pelo nome:

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## Passo 4: Executar o harness de traços

```bash
lake exe sele4n
```

O harness passa cenários pelo núcleo: escalonamento, capacidades, IPC, ciclo de vida, fluxo de informação. A saída deve coincidir linha a linha com `tests/fixtures/main_trace_smoke.expected`; o nível 2 verifica isso.

## Passo 5: Executar os testes

Os testes são organizados em níveis (tiers); cada nível inclui os anteriores e para na primeira falha (`--continue` reúne todas as falhas).

### Níveis 0–1: higiene e compilação

```bash
./scripts/test_fast.sh
```

As portas de higiene (nomes, versões, links do site, axiomas e outras) e a compilação completa de todas as bibliotecas, suítes e portas.

### Níveis 0–2: teste de fumaça (mínimo antes de qualquer PR)

```bash
./scripts/test_smoke.sh
```

Acrescenta o traço, o determinismo, a suíte de estados negativos, os testes Rust no host e os oráculos do ticket lock e das tabelas de boot.

### Níveis 0–3: teste completo

```bash
./scripts/test_full.sh
```

Acrescenta as âncoras de invariantes. Necessário ao mudar teoremas, invariantes ou âncoras do nível 3.

### Níveis 0–4: teste noturno

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

Acrescenta a aceitação SMP no QEMU e os candidatos noturnos.

### Rust e o alvo do núcleo

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh` compila e testa os crates no host (com fmt e clippy); `test_aarch64_cross_build.sh` compila para o alvo real do núcleo. Execute ambos após qualquer mudança em `rust/`: uma compilação no host omite todo bloco `#[cfg(target_arch = "aarch64")]`.

## Estrutura do projeto

| Caminho | Conteúdo |
|---|---|
| `SeLe4n/Prelude.lean` | Identificadores tipados, a mônada do núcleo |
| `SeLe4n/Machine.lean` | Primitivas do estado da máquina |
| `SeLe4n/Model/` | Tipos de objeto, estado do sistema, armazém de objetos, construtor de boot |
| `SeLe4n/Kernel/Scheduler/` | Transições do escalonador, filas de execução por prioridade, vivacidade |
| `SeLe4n/Kernel/SchedContext/` | Contextos de escalonamento: orçamentos, recargas, filas de liberação |
| `SeLe4n/Kernel/Capability/` | CSpace: busca, mint, cópia, movimentação, remoção, revogação |
| `SeLe4n/Kernel/IPC/` | IPC de endpoints e notificações, anéis de espera, transferência de capacidades |
| `SeLe4n/Kernel/Lifecycle/` | Suspensão e retomada de threads, retype, limpeza |
| `SeLe4n/Kernel/Architecture/` | Tabelas de páginas ARM64, exceções, interrupções, TLB e cache, decodificação de registradores e chamadas de sistema |
| `SeLe4n/Kernel/InformationFlow/` | Rótulos de segurança, projeção, não interferência |
| `SeLe4n/Kernel/Concurrency/` | Travas, modelo de memória, premissas SMP |
| `SeLe4n/Kernel/API.lean` | Interface pública do núcleo e despacho de chamadas de sistema |
| `SeLe4n/Platform/` | Contrato de plataforma, boot, ligações para Raspberry Pi 5 e QEMU `virt`, ponte Lean↔Rust |
| `SeLe4n/Testing/` | Harness de testes e construtores de estado |
| `tests/` | Suítes de teste executáveis e fixtures |
| `rust/` | Camada de hardware do núcleo, runtime do Lean, crates do espaço de usuário |

O sistema de arquivos é a lista oficial; o mapa completo está em [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5.

### Separação Operations/Invariant

Cada subsistema do núcleo separa as transições executáveis (`Operations.lean`) das provas de preservação verificadas por máquina (`Invariant.lean`). Qualquer dos dois arquivos pode ser só um nó que importa submódulos de um diretório de mesmo nome.

## Configurar o editor

### VS Code

1. Instale a [extensão Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
2. Abra o diretório do projeto no VS Code
3. A extensão lê as ferramentas em `lean-toolchain` e mostra os estados de prova no InfoView

### Neovim

Para Neovim existe o [lean.nvim](https://github.com/Julian/lean.nvim), com funções semelhantes.

## O hook de pre-commit

O script de configuração instala o hook. À mão, e para verificar:

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

O hook:

1. compila cada módulo `.lean` preparado com `lake build <Módulo.Caminho>`
2. rejeita `sorry` no conteúdo preparado
3. executa a porta de nomes sobre o **índice do git** (prepare primeiro, depois execute o nível 0)
4. verifica a sincronia de versões quando um arquivo que leva a versão é preparado

Nunca o contorne com `--no-verify`.

## Próximos passos

1. **Visão geral** — o [README](README.md): arquitetura, estado e comparação com o seL4
2. **Fluxo de trabalho** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md): comandos, regras e a lista de verificação de PR
3. **Manual** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md): arquitetura, provas e o caminho até o hardware
4. **Contribuir** — o [guia de contribuição](CONTRIBUTING.md)

## Problemas comuns

### `elan` ou `lake` não encontrado

```bash
source ~/.elan/env
```

Adicione esta linha a `~/.bashrc` ou `~/.zshrc` para que todo shell novo a tenha.

### Versão errada do Lean

```bash
elan show
```

As ferramentas ativas devem ser as que `lean-toolchain` indica. Se não forem:

```bash
elan override set "$(cat lean-toolchain)"
```

### A compilação falha depois de trocar de branch

```bash
lake clean
lake build
```

Isso descarta a saída de compilação em `.lake/build` e compila de novo.

### Falta o alvo Rust

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml` só vale dentro de `rust/`; execute o cargo de lá, nunca com `--manifest-path` a partir da raiz.

---

> Este documento traduz o início rápido do [README em inglês](../../../README.md#quick-start) e partes de [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md). Em caso de divergência, vale a versão em inglês.
