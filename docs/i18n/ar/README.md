<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n logo" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="Security" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="License" /></a>
</p>

<p align="center">
  نواة مصغرة (microkernel) مكتوبة بلغة Lean 4 مع براهين محققة آليًا (machine-checked proofs)،
  مستوحاة من معمارية <a href="https://sel4.systems">seL4</a>.
  المنصة المستهدفة الأولى: <strong>Raspberry Pi 5</strong>.
</p>
<p align="center">
  <div align="center">
    صُنع بعناية بمساعدة:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>تعامل مع هذه النواة على هذا الأساس</strong>
  </div>
</p>

---

🌐 [English](../../../README.md) | [简体中文](../zh-CN/README.md) | [Español](../es/README.md) | [日本語](../ja/README.md) | [한국어](../ko/README.md) | **العربية** | [Français](../fr/README.md) | [Português](../pt-BR/README.md) | [Русский](../ru/README.md) | [Deutsch](../de/README.md) | [हिन्दी](../hi/README.md) | [Українська](../uk/README.md)

---

## ما هو seLe4n؟

seLe4n نواة مصغّرة (microkernel) مبنية من الصفر بلغة Lean 4. كل انتقال في النواة
دالة نقية قابلة للتنفيذ، وكل لامتغيّر تتحقق منه نواة Lean: سطح البراهين الإنتاجي
لا يحوي أي `sorry` ولا أي `axiom`. تُترجَم شيفرة Lean نفسها إلى شيفرة أصلية وتُربط،
مع طبقة عتاد صغيرة، في صورة النواة التي تُقلع على العتاد المستهدف. هذه الطبقة
مكتوبة اليوم بلغة Rust وهي تنتقل إلى Lean (انظر «العمل الجاري» أدناه).

يحافظ المشروع على نموذج الأمان القائم على القدرات (capabilities) في seL4، وبصورة
متزايدة على واجهة ABI التي يراها المستخدم في seL4، مع استخدام Lean لإثبات المزيد
عنها وتقويتها حيث يترك seL4 ثغرة. المواصفة الكاملة هي
[`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)، والبنود أدناه مداخل إليها.

### واجهة ABI الخاصة بـ seL4

- **استدعاءات نظام seL4-MCS** — استدعاءات MCS الأحد عشر (`Call` … `Yield`) مرقّمة
  في `x7` كما يرقّمها seL4؛ وتُختار العملية من الاستدعاء ونوع القدرة المستدعاة
  ووسم الرسالة (`Syscall.selectOperation`) كما في seL4
- **حمولات الأخطاء والأعطال في seL4** — `LookupFault`، وكلمات حمولة إطار الخطأ
  بترتيب سجلات الرسائل في seL4، وأعطال القدرات في جهة الاستقبال، والحالة
  `Restart`، ووسائط القدرات الممرَّرة قدراتٍ إضافية، والحارس المحفوظ داخل القدرة
  مع `resolveAddressBits` واحد
- **استدعاءات seL4** — CNode، وإعادة تنميط untyped وإعادة ضبطه، والإطار وجدول
  الصفحات، والتحكم في ASID ومجمّع ASID (بما في ذلك حذف المجمّع)، وصيانة الذاكرة
  المخبئية و`GetAddress`، وIRQ، واستدعاءات سياق الجدولة، واستدعاءات TCB للأولوية
  وفضاء العناوين ومخزن IPC والإيقاف والاستئناف والإشعار ونقطة نهاية المهلة، بأوسمة
  seL4، ويفحص كلٌّ منها الحق الذي يفحصه seL4 (أو لا شيء حيث لا يفحص seL4 شيئًا).
  يضم جدول المطابقة
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean)
  صفًا لكل استدعاء نظام ووسم استدعاء في seL4 مع حالته في seLe4n، ويتحقق
  `sel4LabelRows_agree` منه مقابل النواة
- بقية العمل على واجهة seL4 هي مسار العمل النشط WS-SX: حالات الخيوط في seL4،
  وتسليم أعطال المهلة (خانة معالج المهلة و`TCB_SetTimeoutEndpoint` موجودان
  بالفعل)، ووسم الخطأ بوصفه رمز seL4، واستدعاءات TCB والنطاقات المتبقية؛ وصفوفه في
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)

### الجدولة والزمن الحقيقي

- **سياقات الجدولة بوصفها قدرات** — زمن المعالج كائن من كائنات النواة. يحمل
  `SchedContext` ميزانية seL4-MCS ودورتها وعمليات إعادة تعبئتها، ويُضبط عبر سلطة
  `SchedControl` الخاصة بنواة المعالج، ويُربط بالخيوط عبر القدرات؛ ولامتغيّراته
  (`budgetWithinBounds` و`refillsConserved`) جزء من الحزمة العليا. عزل عرض النطاق
  هو `refill_window_bound`: لا يعمل السياق أكثر من ميزانيته في أي نافذة طولها دورة
  واحدة، وهو ضمان النافذة المنزلقة في seL4-MCS. أما المجدول الهرمي ذو عرض النطاق
  الثابت بجذر EDF، الذي يضيف الاتجاه المعاكس (الخادم المقبول ينال ميزانيته في كل
  نافذة)، فهو مسار العمل المخطط WS-CB
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **الخوادم السلبية** — يعمل الخادم على سياق الجدولة الذي يمنحه إياه عميله أثناء
  IPC؛ ويستبعد `donationChainAcyclic` المنح الدائري
- **جدولة بزمن ثابت** — طابور جاهزية واحد لكل نطاق وأولوية مع خريطة بتّات، كما
  في seL4: اختيار خيط وإدراجه وإزالته خطوات بعدد ثابت، والاختيار مُبرهَن أنه
  الأعلى أولوية (`chooseThreadEffectiveOnCore_selects_highest`)
- **زمن استجابة محدود** — حدّ وسيطي لأسوأ زمن استجابة،
  `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`، مع صيغة لكل نواة معالج)، مُبرهَن على وحدات
  `SeLe4n/Kernel/Scheduler/Liveness/`

### كائنات النواة والذاكرة

- **كائنات مقتطعة من ذاكرة untyped** — تقتطع إعادة التنميط (retype) كائنًا من
  منطقة قدرة untyped، وإعادة ضبط untyped هي إعادة ضبط seL4 (تمسح المنطقة بصورة
  قابلة للمقاطعة قبل إعادة التنميط التالية لقدرة بلا أبناء). تُبنى الخيوط ونقاط
  النهاية والإشعارات والردود وسياقات الجدولة وعُقد CNode داخل نطاق untyped الخاص
  بها (`carvesIntoRange`)، فلا يحتاج اقتطاعها إلى كومة النواة؛ ونقل بقية الأنواع
  إلى هناك وإلغاء فحص الكومة في النواة (`CarveRequest.heapAdmitted`) هو ما تبقى
  من مسار العمل النشط WS-UC
- **دخول النواة لا يخصّص شيئًا** — مداخل استدعاءات النظام والأعطال والمقاطعات
  المترجَمة لا تُجري أي تخصيص من الكومة؛ ولا يخصّص اقتطاع إعادة التنميط إلا خلايا
  الكائن الجديد نفسه على الأكثر، ولا شيء لنوع يُبنى داخل نطاق untyped الخاص به.
  تقيس بوابة كومة QEMU (`scripts/test_qemu_heap_allocations_per_syscall.sh`) كل
  مدخل على الصورة المُقلَعة وتفشل عند أي عدد آخر
- **هياكل البيانات** — مخزن الكائنات مصفوفة مفهرسة بمعرّف الكائن (`ObjectStore`)،
  فالبحث أو الكتابة يمسّ خانة واحدة؛ وتعيينات كل فضاء عناوين موجودة في جداول
  ترجمته التي تجتازها النواة وتكتب فيها في مكانها؛ وعقدة CNode مصفوفة مسطّحة من
  `2^radix` خانة كما في seL4؛ وطوابير التشغيل وطوابير نقاط النهاية والإشعارات
  ومنتظرو الردود حلقات مربوطة عبر كتل TCB، لكلٍّ منها طابور مجرّد شبحي ثبت توافق
  الروابط معه. ونقطة النهاية حلقة انتظار واحدة مع بت الحالة في seL4 (من ينتظر:
  المرسلون أم المستقبلون)، ويُرتَّب المنتظرون بالأولوية كما في seL4-MCS
  (`WaitRing.insertByPriority`)
- **الفحص قبل الكتابة** — تقرّر عملية النواة كل رفض قبل أول كتابة لها، فلا يغيّر
  الاستدعاء المرفوض شيئًا، ولا تحتفظ النواة المترجَمة بالحالة القديمة عبر كتابة
  أبدًا؛ وترفض بوابة الاحتفاظ بالحالة (`tests/StateHoldGate.lean`) أي احتفاظ كهذا
- **شجرة اشتقاق القدرات المربوطة عبر الخانات** — تحفظ كل خانة روابط الأب والابن
  الأول والأخ (قاعدة بيانات التعيين في seL4)، مع برهان توافقها مع الشجرة؛ وتسير
  عمليات الحذف والإبطال (حلقة `cteRevoke` في seL4) ونقل الخانات على هذه الروابط
- **VSpace** — جداول صفحات ARMv8 مع فرض W^X لكل إطار، وفحوص لنوع الذاكرة ترفض
  الاسم المستعار غير المخزَّن مؤقتًا لذاكرة RAM

### الأمان والتحقق

- **تدفق معلومات بعدد N من النطاقات** — سياسات تدفق ذات معاملات على أي عدد من
  نطاقات الأمان؛ وحدّ إنفاذ يثبّت طوله `enforcementBoundaryExtended_count` (و
  `enforcementBoundaryPerCore_count` للحدّ لكل نواة معالج)؛ ومبرهنة عدم تداخل لكل
  منشئ من `NonInterferenceStep` (التدفقات عبر كتابات النواة في مخزن IPC غير مغطاة
  بعد: انظر [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4)؛
  وسجل تدقيق محدود ومغلق عند الفشل لعمليات رفع السرية، يُقرأ عبر قدرة `auditTrail`
- **طبقة براهين مركّبة** — يجمع `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) حزمة لامتغيّرات كل نظام فرعي
  (المجدول، القدرات، IPC واقترانه بالمجدول، دورة الحياة، VSpace،
  ما بين الأنظمة الفرعية، اتساق TLB وذاكرة التعليمات المؤقتة، إسقاط TLB، سجل تدقيق
  رفع السرية، وتوافق كل بنية مربوطة مع شبحها) في التزام واحد يُحمل من الإقلاع عبر كل
  عملية
- **تعدد الأنوية** — جدولة لكل نواة معالج، وIPC وإيقاظ عبر الأنوية، وإبطال TLB
  في مسارات لكل نواة مبادِرة؛ ويجري كل دخول إلى النواة تحت قفل تذاكر واحد، كما
  تعمل نواة SMP في seL4 تحت قفلها الكبير. تصحّ البراهين لأي عدد من الأنوية حتى
  `maxCoreCount` (`numCores_pos` و`numCores_le_max`)، ويعمل النشران كلاهما على
  أربع أنوية؛ ومسار عمل إتمام SMP (WS-SM) جارٍ
- **الإقلاع من باني مفحوص** — يبني الإقلاع الحالة الابتدائية بعمليات `Builder` على
  `IntermediateState`، تحمل كلٌّ منها شواهد لامتغيّرات الحالة، ثم يثبّت الحالة
  المبنية؛ وترفض فحوص الإقلاع تهيئة منصة قد تكسرها

## العمل الجاري

كل بند مما يلي سيغيّر شيئًا مما يقوله هذا الملف. الحالة في
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
و[`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md).

- **طبقة العتاد تنتقل إلى Lean** — تصبح تعليمات النظام في النواة أوليات مضمّنة في
  شيفرة C التي يولّدها Lean
  (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`؛ حتى الآن صيانة TLB ورقم
  نواة المعالج)، ويحسب الإقلاع جداول ترجمته في Lean (`BootTranslation.lean`).
  الهدف صورة نواة بلا Rust، خلف واجهات للمعمارية ومتحكم المقاطعات والمؤقت واللوحة،
  حتى تنتقل النواة إلى عتاد آخر؛ ويبقى Rust في حزم أغلفة فضاء المستخدم. الواجهات
  موصوفة في
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
- **كل كائن في ذاكرة untyped** (WS-UC) — تنتقل بقية الأنواع إلى نطاق untyped
  الخاص بها، وتصبح معرّفات الكائنات كلمات من 32 بت، ويزول فحص الكومة في النواة
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **بقية واجهة seL4** (WS-SX) — تسليم أعطال المهلة، وحالات الخيوط في seL4، ووسم
  الخطأ بوصفه رمز seL4، واستدعاءات TCB للسجلات والتهيئة، واستدعاءات النطاقات، ثم
  إغلاق مسار العمل
- **المحاكاة الافتراضية لأجل Odo** (WS-VZ) — النواة في EL2 (قائمة فعلًا منذ v0.38.18 على الأنوية التي تملك امتدادات المضيف)، وفضاءات عناوين الضيوف تحت ترجمة المرحلة الثانية (الواصف منمذج في
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/`)، ومعالجات افتراضية، وخروج
  الضيوف، ومقاطعات وزمن افتراضيان، وأجهزة خلف Arm SMMUv3 تملكه النواة
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **قراءة عدد الأنوية عند الإقلاع** — البراهين تصحّ بالفعل لأي عدد؛ وما زال النشران
  يثبّتان أربعًا
- **بعد ذلك، بهذا الترتيب** — اللامتغيّر المحمول عبر المداخل (WS-PK،
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md))،
  وخوادم النطاق الترددي الثابت الهرمية (WS-CB)، وذاكرة RAM غير مخبّأة للأجهزة التي
  لا ترى الذاكرة المخبئية (WS-UR)، وحدّ زمني مُبرهَن لكل دخول إلى النواة (WS-ET،
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## الحالة الراهنة

| السمة | القيمة |
|-------|--------|
| **سلسلة أدوات Lean** | `v4.37.1` |
| **حزم Rust** | `sele4n-types` و`sele4n-abi` و`sele4n-sys` (أغلفة فضاء المستخدم) و`sele4n-hal` (طبقة عتاد النواة وصورتها) و`sele4n-lean-runtime` (بيئة التشغيل المستقلة التي ترتبط بها الشيفرة المترجَمة من Lean) واختبار المضيف `sele4n-lean-boundary` |
| **العتاد المستهدف** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **مسارات الإقلاع** | كل مسار QEMU يُقلع أولًا صورة Raspberry Pi 5 على الآلة `raspi5b` من [rpi5_machine](https://github.com/swva-technologies/rpi5_machine)، ثم صورة `virt` على `virt` في QEMU؛ ويُقلع `scripts/rpi5_bench.sh` الصورة التي بناها CI على لوحة حقيقية |
| **مسارات العمل** | حالة كل مسار عمل مفتوح: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)؛ الفهرس وسجل الديون: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **التدقيقات** | [`docs/audits/`](../../../docs/audits/README.md) — مخرجات التدقيق النشط؛ التدقيقات السابقة مؤرشفة |
| **خريطة الشيفرة** | `codebase_map.json`، جرد للتصريحات قابل للقراءة آليًا: لا يُودَع أبدًا؛ وينشره CI مع كل دفع إلى `main` بوصفه الأثر `codebase-map` |

الإصدار الحالي وأرقام الشيفرة في [README الإنجليزي](../../../README.md#current-state).

## البدء السريع

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

لا يبني `lake build` إلا ما يصل إليه `Main.lean` وملفات الاختبار التنفيذية؛ وقبل
إيداع ملف `.lean` ابنِ وحدته باسمها (`lake build <Module.Path>`). سير العمل الكامل
في [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)، والقواعد التي يتبعها كل مساهم في
[`CLAUDE.md`](../../../CLAUDE.md).

## التوثيق

| ابدأ هنا | ثم |
|----------|-----|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — سير العمل والتحقق وقائمة PR | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — المواصفة والمعالم |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — الدليل الكامل | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — الدلالات المرجعية لـ seL4 |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — كل ادعاء علني مع الفحص الذي يسنده | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — كل بند مؤجَّل مع مسؤوله |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — سير عمل المساهمة | [`CHANGELOG.md`](../../../CHANGELOG.md) — فهرس المداخل لكل إصدار في [`docs/changelog/`](../../../docs/changelog/) |

## أوامر التحقق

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

شغّل على الأقل `test_smoke.sh` قبل أي PR، و`test_full.sh` عند تغيير المبرهنات أو
اللامتغيّرات أو مراسي Tier 3. يتوقف كل مستوى عند أول فحص يفشل؛ مرّر `--continue`
لجمع كل الإخفاقات في تمريرة واحدة.

بعد أي تغيير تحت `rust/` شغّل مساري Rust **كليهما**. فهما يغطيان نصفين منفصلين من
الحزمة نفسها: على المضيف تُزال كل كتلة `#[cfg(target_arch = "aarch64")]` قبل أن
يراها rustc أو clippy، فلا يرى مسار المضيف الكتل الشرطية ومواضع `asm!` ومصادر `.S`
التي تشكّل معظم HAL. ويبني المسار المتقاطع `sele4n-hal` للهدف
`aarch64-unknown-none-softfloat` في الملفين التعريفيين، ويتحقق من أن مصادر التجميع
قد جُمّعت فعلًا، ويفحص الهدف المتقاطع، ويفكّك كائنات الإصدار ليثبت أنها لا تستخدم أي
سجل FP/SIMD. تبني مسارات QEMU عند أول استخدام rpi5_machine عند الإيداع المثبّت في
`scripts/setup_rpi5_machine.sh`؛ والمسار الذي ينقصه شرط مسبق يُبلَّغ عنه NOT RUN لا
نجاحًا. القائمة الكاملة في [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md).

يقود منصّة الاختبار لوحةً حقيقية تُقلع عبر الشبكة من الحاسوب المجاور، وتكتب على
منفذ UART للتنقيح، وتُغذّى بالطاقة من مقبس ذكي، فلا يحتاج التشغيل إلى أحد بجوار
اللوحة. يهيّئ `scripts/rpi5_bench_host_setup.sh` ذلك الحاسوب مرة واحدة، ويهيّئ
`scripts/rpi5_bench_eeprom.sh` محمّل إقلاع اللوحة؛ وطريقة الاستخدام في أول
`scripts/rpi5_bench.sh`. بناء الإصدار (من دون ميزة HAL المسماة `kernel_console`)
لا يطبع شيئًا ويسلّم منفذ التنقيح في اللوحة إلى برنامج مستخدم؛ وكل صورة اختبار هي
بناء التنقيح الذي يحتفظ به.

## البنية

يُنظَّم seLe4n في عقود متراصّة الطبقات، لكلٍّ منها انتقالات قابلة للتنفيذ وبراهين
حفظ لامتغيّرات مُتحقَّق منها آليًا:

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

## بنية الشيفرة المصدرية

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

يتبع كل نظام فرعي **فصل Operations/Invariant**: الانتقالات في `Operations.lean`،
والبراهين في `Invariant.lean`. ويجمع `apiInvariantBundle` الموحّد لامتغيّرات الأنظمة
الفرعية كلها في التزام برهاني واحد. خريطة الأنظمة الفرعية في
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5، والجرد الكامل لكل ملف في
خريطة الشيفرة.

## المقارنة مع seL4

| الميزة | seL4 | seLe4n |
|--------|------|--------|
| **واجهة استدعاءات النظام** | استدعاءات MCS، أوسمة الاستدعاء، حمولات الأخطاء والأعطال | الاستدعاءات نفسها والترقيم نفسه والاستدعاءات المختارة بالوسم، يطابقها جدول المطابقة صفًا صفًا مع seL4 17.0.0، وكلمات حمولة أخطاء seL4؛ ووسم الخطأ بوصفه رمز seL4 والاستدعاءات المتبقية صفوف في WS-SX |
| **الجدولة** | سياقات جدولة MCS مع إعادة تعبئة الخادم المتقطع | محرّك إعادة التعبئة نفسه، مع برهان لامتغيّر الحفظ وحدّ ميزانية واحدة لكل نافذة (`refill_window_bound`)؛ ومخطط لـ CBS هرمي بجذر EDF (WS-CB) |
| **الخوادم السلبية** | منح SchedContext | منح مُتحقَّق منه مع اللامتغيّر `donationChainAcyclic` |
| **IPC** | طابور واحد لكل نقطة نهاية، مربوط عبر كتل TCB | الشكل نفسه: حلقة انتظار واحدة لكل نقطة نهاية مع بت الحالة في seL4، مربوطة عبر كتل TCB ومرتّبة بالأولوية كما في seL4-MCS، مع إزالة بزمن O(1) من أي موضع، وتوافق الروابط مع طابور شبحي مُبرهَن |
| **تدفق المعلومات** | عدم تداخل لا متعدٍّ بين أقسام نظام مُهيّأ | سياسة قابلة للضبط بعدد N من النطاقات، وحدّ إنفاذ يثبّته `enforcementBoundaryExtended_count`، ومبرهنة عدم تداخل لكل خطوة، وسجل تدقيق محكوم بالقدرات لكل رفع سرية مأذون |
| **زمن استجابة محدود** | لا حدّ WCRT رسمي | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`، مُبرهَن على وحدات الحيوية |
| **مخزن الكائنات** | كائنات في عناوين فيزيائية، داخل ذاكرة untyped الخاصة بها | مصفوفة مفهرسة بمعرّف الكائن: البحث أو الكتابة خانة واحدة؛ وعُقد CNode مصفوفات خانات مسطّحة كما في seL4؛ وتُبنى الخيوط ونقاط النهاية والإشعارات والردود وسياقات الجدولة وعُقد CNode داخل نطاق untyped الخاص بها، وتلحق بها بقية الأنواع في WS-UC |
| **تعيين الذاكرة** | لا تفرض النواة W^X | فرض W^X لكل إطار لامتغيّرًا؛ وفحوص نوع الذاكرة ترفض الاسم المستعار غير المخزَّن مؤقتًا لذاكرة RAM |
| **البراهين** | Isabelle/HOL، على شيفرة C عبر التنقيح | Lean 4، بجوار الانتقالات القابلة للتنفيذ؛ صفر sorry/axiom (العدد في الجدول أعلاه) |
| **المنصة** | HAL على مستوى C | صنف الأنواع `PlatformBinding` بعقود حدود مُنمَّطة؛ وطبقة عتاد بلغة Rust تنتقل تعليماتها إلى Lean (`AArch64Primitives`) |

## الترخيص وإسناد الأطراف الثالثة

seLe4n نفسه مرخَّص بموجب GNU General Public License v3.0 أو أي إصدار لاحق
(GPLv3+)؛ راجع [`LICENSE`](../../../LICENSE) للاطلاع على النص الكامل.
تُستخدم تبعيات البناء الخارجية (`cc`، `find-msvc-tools`، `shlex`، وجميعها
مرخَّصة ترخيصًا مزدوجًا `MIT OR Apache-2.0`) بموجب خيار MIT؛ وتُستنسخ إشعارات
حقوق النشر والأذونات الأصلية الخاصة بها حرفيًا في
[`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md). لا توجد في
الملف الثنائي للنواة أي شفرة خارجية مربوطة وقت التشغيل — فطبقة HAL هي
`#![no_std]` ولا تستخدم إلا `core::*`.

والاستثناء هو حزم فضاء المستخدم `sele4n-types`, `sele4n-abi` و`sele4n-sys` ضمن `rust/`، فهي مرخَّصة بموجب رخصة MIT، وكذلك المساهمات فيها.

---

> هذا المستند مترجم من [English README](../../../README.md).
