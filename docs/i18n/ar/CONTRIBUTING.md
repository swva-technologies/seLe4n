# المساهمة في seLe4n

<div dir="rtl">

شكرًا لمساهمتك في seLe4n، وهي نواة مصغّرة موجّهة للإنتاج، مكتوبة بلغة Lean 4 ومزوّدة ببراهين تحقّقت منها الآلة.

</div>

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | [Español](../es/CONTRIBUTING.md) | [日本語](../ja/CONTRIBUTING.md) | [한국어](../ko/CONTRIBUTING.md) | **العربية** | [Français](../fr/CONTRIBUTING.md) | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | [हिन्दी](../hi/CONTRIBUTING.md) | [Українська](../uk/CONTRIBUTING.md)

---

<div dir="rtl">

هذه الوثيقة ترجمة لـ [CONTRIBUTING.md](../../../CONTRIBUTING.md)؛ وعند الاختلاف يُعتمد النص الإنجليزي.

</div>

## الترخيص

<div dir="rtl">

يُرخَّص seLe4n بموجب [رخصة جنو العمومية العامة الإصدار 3.0 أو أحدث](../../../LICENSE). بتقديمك طلب سحب أو شيفرة إلى هذا المشروع، فإنك توافق على أن تُرخَّص مساهماتك بموجب رخصة GPL-3.0-or-later نفسها. كما تقرّ بأن لك الحق في تقديم المساهمة بموجب هذه الرخصة.

</div>

<div dir="rtl">

الاستثناء هو صناديق فضاء المستخدم `sele4n-types` و`sele4n-abi` و`sele4n-sys` تحت `rust/`: فهي مرخّصة بموجب MIT، وتُرخَّص مساهماتك فيها بموجب رخصة MIT الموجودة في ملف `LICENSE` لكل صندوق.

</div>

<div dir="rtl">

تبعيات Rust المستخدمة وقت البناء فقط مرخّصة بموجب MIT/Apache-2.0، وتجد نسبتها في [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). لا يحتوي الملف التنفيذي للنواة وقت التشغيل على أي صندوق من طرف ثالث.

</div>

## مسار المساهم في 5 دقائق

<div dir="rtl">

1. **سير العمل + المعايير:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **مستويات الاختبار:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **سياسة CI:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **نطاق المشروع + مسارات العمل:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **أحدث تدقيق:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **الديون المسجّلة:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

</div>

<div dir="rtl">

الدليل الكامل: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

</div>

## سياسة الفروع

<div dir="rtl">

- **لا تدفع مباشرة إلى `main` أبدًا.** أنشئ فرع ميزة وادفعه، ودع المشرف يدمجه عبر طلب سحب.
- جزء متماسك واحد من العمل لكل فرع. إذا كبر الجزء أكثر من المتوقع فقسّمه قبل طلب المراجعة.
- تُكتب معرّفات مسارات العمل في رسائل الإيداع ووصف طلب السحب، لا في أسماء المعرّفات (انظر «Internal-first naming» في [`CLAUDE.md`](../../../CLAUDE.md)).

</div>

## خطاف ما قبل الإيداع (إلزامي)

<div dir="rtl">

قبل إيداعك الأول، ثبّت خطاف ما قبل الإيداع:

</div>

```bash
./scripts/install_git_hooks.sh
```

<div dir="rtl">

يبني الخطاف كل وحدة `.lean` معدّلة باستخدام `lake build <Module>` ويرفض أي إيداع يُدخل `sorry`. **لا تتجاوزه باستخدام `--no-verify`**؛ فإذا منع إيداعًا فأصلح السبب الجذري.

</div>

<div dir="rtl">

يشغّل `scripts/setup_lean_env.sh` المثبّت تلقائيًا، ويشغّل CI الأمر `./scripts/install_git_hooks.sh --check` على نسخته الخاصة للتأكد من أن المثبّت اكتمل، فيفشل كل طلب سحب إذا تعطّل مسار التثبيت التلقائي.

</div>

## التحقق المطلوب قبل فتح طلب سحب

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

<div dir="rtl">

للتغييرات في جانب Rust، شغّل أيضًا تحقق Rust الكامل (وهو ما يشغّله CI و`test_smoke.sh` فعلًا، إذ يضيف إلى اختبار مساحة العمل البسيط اختبارات `--features std` ومجموعة اختبارات مطابقة ABI و`cargo fmt --check` وclippy على جميع الأهداف):

</div>

```bash
./scripts/test_rust.sh
```

<div dir="rtl">

للتغييرات في ABI أو طبقة فك الترميز، شغّل أيضًا:

</div>

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## اصطلاح حجم الملفات (حدّ 2000 سطر)

<div dir="rtl">

ينبغي أن تبقى وحدات `.lean` الإنتاجية دون **2000 سطر**. هذا توجيه لا فحص؛ فعدد من الوحدات الكثيفة بالبراهين يتجاوزه (القائمة المحدّثة في `docs/agent_guide/LARGE_FILES.md` تحت «Known large files»). وحين يكون التقسيم مناسبًا، فالحل وحدة مركزية لإعادة التصدير ووحدات فرعية (أمثلة: `SeLe4n/Kernel/IPC/Invariant/Structural.lean` و`SeLe4n/Kernel/Capability/Invariant/Preservation.lean` و`SeLe4n/Kernel/Lifecycle/Operations.lean`). الملفات المركزية تستورد وتعيد التصدير فقط، فتبقى عبارات `import` القائمة صالحة دون تغيير بعد التقسيم.

</div>

<div dir="rtl">

إذا جعل تغييرك ملفًا يتجاوز الحد، فخطّط للتقسيم في طلب السحب نفسه؛ وتوضّح تقسيمات WS-AN AN3-C / AN4-F / AN4-G في [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) الطريقة.

</div>

<div dir="rtl">

يُستثنى `CHANGELOG.md` وسائر محتوى التوثيق والمحتوى التاريخي من الحد.

</div>

## متطلبات طلب السحب

<div dir="rtl">

- اذكر مسارات العمل التي يقدّمها؛ واذكر التدقيق أو المهمة الفرعية المسبّبة في متن الإيداع، **لا** في أسماء المعرّفات.
- اجعل النطاق جزءًا متماسكًا واحدًا من العمل.
- يجب أن تكون الانتقالات حتمية (نجاح أو فشل صريح).
- تحديثات الثوابت والمبرهنات ترافق تغييرات التنفيذ.
- زامن التوثيق في طلب السحب نفسه: README وSPEC وGitBook وملف مدخل سجل التغييرات والمقاييس (`./scripts/sync_documentation_metrics.sh`) إذا تغيّرت مصادر Lean.
- لا تُعِد تسمية أي مسار يربط إليه الموقع ولا تحذفه دون تحديث `scripts/website_link_manifest.txt` (يتحقق Tier 0 من ذلك).
- لا تُدخل أي `sorry` / `axiom` / `native_decide` في `SeLe4n/` أو `Main.lean`.
- قائمة التحقق الكاملة في [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

</div>

## ملاحظة أمنية حول CI (DOC-M08)

<div dir="rtl">

تستخدم مسارات CI في `.github/workflows/` المشغّل `pull_request` حصرًا (لا `pull_request_target`). وهذا مقصود: فـ`pull_request` يشغّل المسار على إيداع HEAD لطلب السحب دون الوصول إلى أسرار المستودع، فلا يستطيع طلب سحب خبيث تسريب الرموز. أما المسارات التي تحتاج صلاحية الكتابة (مثل وسم الإصدارات) فهي في ملفات مستقلة محمية، لا تعمل إلا عند `push` إلى فرع محمي، وتُراجع يدويًا.

</div>

<div dir="rtl">

عند إضافة مسار عمل جديد، استخدم `pull_request` افتراضيًا. يتطلب التحويل إلى `pull_request_target` مراجعة أمنية موثّقة في وصف طلب السحب.

</div>
