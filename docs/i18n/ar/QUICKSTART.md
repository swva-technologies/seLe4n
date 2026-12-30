# دليل البداية السريعة لـ seLe4n

<div dir="rtl">

يأخذك هذا الدليل من حاسوب فارغ إلى نسخة من seLe4n مبنية ومشغّلة ومختبرة. seLe4n نواة مصغّرة (microkernel) مكتوبة بلغة Lean 4 ببراهين تتحقق منها الآلة.

</div>

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | [Español](../es/QUICKSTART.md) | [日本語](../ja/QUICKSTART.md) | [한국어](../ko/QUICKSTART.md) | **العربية** | [Français](../fr/QUICKSTART.md) | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | [हिन्दी](../hi/QUICKSTART.md) | [Українська](../uk/QUICKSTART.md)

---

## المتطلبات الأساسية

<div dir="rtl">

- **نظام التشغيل:** Linux (موصى به) أو macOS أو WSL2 على Windows
- **Git** وصدفة متوافقة مع **Bash**
- **اتصال بالإنترنت** لتنزيل سلسلة أدوات Lean
- **مساحة قرص حرة** لسلسلة الأدوات ولمخرجات البناء تحت `.lake/`
- **اختياري: rustup**، فقط لحزم Rust ولهدف النواة (`aarch64-unknown-none-softfloat`)

</div>

<div dir="rtl">

> **ملاحظة:** لا حاجة إلى تثبيت Lean مسبقًا. يثبّت سكربت الإعداد elan، ويجلب elan إصدار Lean الذي يسمّيه `lean-toolchain`.

</div>

## الخطوة 1: استنساخ المستودع

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## الخطوة 2: إعداد البيئة

```bash
./scripts/setup_lean_env.sh
```

<div dir="rtl">

يقوم السكربت بما يلي:

</div>

<div dir="rtl">

- يثبّت elan، مدير إصدارات Lean، وإصدار Lean المذكور في `lean-toolchain` (مع Lake)
- يثبّت خُطاف ما قبل الإيداع في git (`scripts/install_git_hooks.sh`)
- يثبّت أداتي الاختبار shellcheck وripgrep
- يثبّت سلسلة أدوات Rust المثبّتة في `rust/rust-toolchain.toml` إن كان `rustup` في `PATH`

</div>

<div dir="rtl">

من دون أدوات الاختبار:

</div>

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

<div dir="rtl">

كل صدفة تشغّل `lake` تحتاج أولًا إلى:

</div>

```bash
source ~/.elan/env
```

## الخطوة 3: البناء

```bash
source ~/.elan/env && lake build
```

<div dir="rtl">

يبني `lake build` الأهداف الافتراضية، أي كل ما يبلغه `Main.lean` وملفات الاختبار التنفيذية. يتحقق Lean من كل برهان أثناء البناء، ولا يحوي سطح البراهين أي `sorry` ولا أي `axiom`. يستغرق البناء الأول وقتًا أطول بكثير من عمليات البناء التزايدية التالية.

</div>

<div dir="rtl">

لا يبني `lake build` وحدةً لا تبلغها الأهداف الافتراضية؛ لذلك ابنِ وحدة كل ملف `.lean` باسمها قبل إيداعه:

</div>

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## الخطوة 4: تشغيل أداة التتبع (Trace Harness)

```bash
lake exe sele4n
```

<div dir="rtl">

تمرّر الأداة سيناريوهات عبر النواة: الجدولة والقدرات وIPC ودورة الحياة وتدفق المعلومات. يجب أن تطابق مخرجاتها `tests/fixtures/main_trace_smoke.expected` سطرًا بسطر، ويتحقق المستوى 2 من ذلك.

</div>

## الخطوة 5: تشغيل الاختبارات

<div dir="rtl">

الاختبارات مرتبة في مستويات (tiers)؛ يتضمن كل مستوى ما قبله ويتوقف عند أول فشل (يجمع `--continue` كل الإخفاقات).

</div>

### المستويان 0–1: النظافة والبناء

```bash
./scripts/test_fast.sh
```

<div dir="rtl">

بوابات النظافة (التسمية والإصدارات وروابط الموقع والبديهيات وغيرها) والبناء الكامل لكل المكتبات ومجموعات الاختبار والبوابات.

</div>

### المستويات 0–2: اختبار الدخان (الحد الأدنى قبل أي طلب سحب)

```bash
./scripts/test_smoke.sh
```

<div dir="rtl">

يضيف التتبع والحتمية ومجموعة الحالات السلبية واختبارات Rust على المضيف وأوراكل قفل التذاكر وجداول الإقلاع.

</div>

### المستويات 0–3: الاختبار الكامل

```bash
./scripts/test_full.sh
```

<div dir="rtl">

يضيف مراسي اللامتغيّرات. مطلوب عند تغيير المبرهنات أو اللامتغيّرات أو مراسي المستوى 3.

</div>

### المستويات 0–4: الاختبار الليلي

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

<div dir="rtl">

يضيف قبول SMP تحت QEMU والمرشحين الليليين.

</div>

### Rust وهدف النواة

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

<div dir="rtl">

يبني `test_rust.sh` الحزم ويختبرها على المضيف (مع fmt وclippy)، ويبني `test_aarch64_cross_build.sh` للهدف الحقيقي للنواة. شغّل الاثنين بعد أي تغيير تحت `rust/`: فالبناء على المضيف يُسقط كل كتلة `#[cfg(target_arch = "aarch64")]`.

</div>

## بنية المشروع

<div dir="rtl">

| المسار | المحتوى |
|---|---|
| `SeLe4n/Prelude.lean` | معرّفات مُنمَّطة، موناد النواة |
| `SeLe4n/Machine.lean` | أوليات حالة الآلة |
| `SeLe4n/Model/` | أنواع الكائنات، حالة النظام، مخزن الكائنات، باني الإقلاع |
| `SeLe4n/Kernel/Scheduler/` | انتقالات المجدول، طوابير التشغيل لكل أولوية، الحيوية |
| `SeLe4n/Kernel/SchedContext/` | سياقات الجدولة: الميزانيات وإعادة التعبئة وطوابير الإطلاق |
| `SeLe4n/Kernel/Capability/` | CSpace: البحث وmint والنسخ والنقل والحذف والإبطال |
| `SeLe4n/Kernel/IPC/` | IPC نقاط النهاية والإشعارات، حلقات الانتظار، نقل القدرات |
| `SeLe4n/Kernel/Lifecycle/` | إيقاف الخيوط واستئنافها، retype، التنظيف |
| `SeLe4n/Kernel/Architecture/` | جداول صفحات ARM64، الاستثناءات، المقاطعات، TLB والذاكرة المخبئية، فك ترميز السجلات واستدعاءات النظام |
| `SeLe4n/Kernel/InformationFlow/` | وسوم الأمان، الإسقاط، عدم التداخل |
| `SeLe4n/Kernel/Concurrency/` | الأقفال، نموذج الذاكرة، افتراضات SMP |
| `SeLe4n/Kernel/API.lean` | واجهة النواة العامة وتوزيع استدعاءات النظام |
| `SeLe4n/Platform/` | عقد المنصة، الإقلاع، روابط Raspberry Pi 5 و`virt` في QEMU، جسر Lean↔Rust |
| `SeLe4n/Testing/` | أداة الاختبار وبُناة الحالة |
| `tests/` | مجموعات اختبار قابلة للتنفيذ ومثبّتات |
| `rust/` | طبقة عتاد النواة، بيئة تشغيل Lean، حزم فضاء المستخدم |

</div>

<div dir="rtl">

نظام الملفات هو القائمة المرجعية؛ والخريطة الكاملة في [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5.

</div>

### فصل Operations/Invariant

<div dir="rtl">

يفصل كل نظام فرعي في النواة الانتقالات القابلة للتنفيذ (`Operations.lean`) عن براهين حفظها التي تتحقق منها الآلة (`Invariant.lean`). ويجوز أن يكون أي من الملفين عقدةً تستورد فقط وحدات فرعية من مجلد بالاسم نفسه.

</div>

## إعداد المحرر

### VS Code

<div dir="rtl">

1. ثبّت [امتداد Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4)
2. افتح مجلد المشروع في VS Code
3. يقرأ الامتداد سلسلة الأدوات من `lean-toolchain` ويعرض حالات البرهان في InfoView

</div>

### Neovim

<div dir="rtl">

لمستخدمي Neovim يوجد [lean.nvim](https://github.com/Julian/lean.nvim) بميزات مشابهة.

</div>

## خُطاف ما قبل الإيداع (Pre-commit Hook)

<div dir="rtl">

يثبّت سكربت الإعداد الخطاف. يدويًا، وللتحقق:

</div>

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

<div dir="rtl">

الخطاف:

</div>

<div dir="rtl">

1. يبني كل وحدة `.lean` مُدرجة بـ `lake build <Module.Path>`
2. يرفض `sorry` في المحتوى المُدرج
3. يشغّل بوابة التسمية على **فهرس git** (أدرج أولًا ثم شغّل المستوى 0)
4. يتحقق من تطابق الإصدارات حين يُدرج ملف يحمل الإصدار

</div>

<div dir="rtl">

لا تتجاوزه أبدًا بـ `--no-verify`.

</div>

## الخطوات التالية

<div dir="rtl">

1. **نظرة عامة** — [README](README.md): المعمارية والحالة الراهنة والمقارنة مع seL4
2. **سير العمل** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md): الأوامر والقواعد وقائمة تحقق طلبات السحب
3. **الدليل** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md): المعمارية والبراهين والطريق إلى العتاد
4. **المساهمة** — [دليل المساهمة](CONTRIBUTING.md)

</div>

## مشكلات شائعة

### تعذّر العثور على `elan` أو `lake`

```bash
source ~/.elan/env
```

<div dir="rtl">

أضف هذا السطر إلى `~/.bashrc` أو `~/.zshrc` ليتوفر في كل صدفة جديدة.

</div>

### إصدار Lean خاطئ

```bash
elan show
```

<div dir="rtl">

يجب أن تكون سلسلة الأدوات النشطة هي التي يسمّيها `lean-toolchain`. وإن لم تكن:

</div>

```bash
elan override set "$(cat lean-toolchain)"
```

### فشل البناء بعد تبديل الفرع

```bash
lake clean
lake build
```

<div dir="rtl">

يتخلص هذا من مخرجات البناء تحت `.lake/build` ويعيد البناء.

</div>

### هدف Rust مفقود

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

<div dir="rtl">

لا يسري `rust/rust-toolchain.toml` إلا داخل `rust/`؛ شغّل cargo من هناك، ولا تشغّله أبدًا بـ `--manifest-path` من الجذر.

</div>

---

<div dir="rtl">

> هذا المستند ترجمة للبداية السريعة في [README الإنجليزي](../../../README.md#quick-start) ولأجزاء من [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md). عند الاختلاف تُعتمد النسخة الإنجليزية.

</div>
