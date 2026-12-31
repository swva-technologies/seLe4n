<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="../../../assets/logo_dark.png" />
    <img src="../../../assets/logo.png" alt="seLe4n लोगो" width="200" />
  </picture>
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/lean_action_ci.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=CI" alt="CI" /></a>
  <a href="https://github.com/swva-technologies/seLe4n/actions/workflows/platform_security_baseline.yml"><img src="https://img.shields.io/github/check-runs/swva-technologies/seLe4n/main?label=Security&amp;nameFilter=Security%20Signal%20%2F%20Secret%20%2B%20Dependency%20%2B%20CodeQL" alt="सुरक्षा" /></a>
  <img src="https://img.shields.io/badge/Lean-v4.37.1-blueviolet" alt="Lean 4" />
  <a href="../../../LICENSE"><img src="https://img.shields.io/badge/license-GPLv3-blue" alt="लाइसेंस" /></a>
</p>

<p align="center">
  Lean 4 में मशीन-जाँचित प्रमाणों (machine-checked proofs) के साथ लिखा गया एक
  सूक्ष्म नाभिक (microkernel), जो <a href="https://sel4.systems">seL4</a>
  वास्तुकला से प्रेरित है। प्रथम हार्डवेयर लक्ष्य:
  <strong>Raspberry Pi 5</strong>।
</p>
<p align="center">
  <div align="center">
    सोच-समझकर इनकी सहायता से बनाया गया:
  </div>
  <div align="center">
    claude :robot: :heart: :robot: codex
  </div>
  <div align="center">
    <strong>इस कर्नेल के साथ उसी के अनुरूप व्यवहार करें</strong>
  </div>
</p>

---

🌐 [English](../../../README.md) | [简体中文](../zh-CN/README.md) | [Español](../es/README.md) | [日本語](../ja/README.md) | [한국어](../ko/README.md) | [العربية](../ar/README.md) | [Français](../fr/README.md) | [Português](../pt-BR/README.md) | [Русский](../ru/README.md) | [Deutsch](../de/README.md) | **हिन्दी** | [Українська](../uk/README.md)

---

## seLe4n क्या है?

seLe4n Lean 4 में शुरू से बनाया गया एक माइक्रोकर्नेल है। कर्नेल का हर संक्रमण एक
निष्पादन योग्य शुद्ध फ़ंक्शन है, और हर अपरिवर्तनीय (invariant) की जाँच Lean का कर्नेल
करता है: उत्पादन प्रमाण-सतह में शून्य `sorry` और शून्य `axiom` हैं। वही Lean कोड नेटिव
कोड में संकलित होता है और एक छोटी हार्डवेयर परत के साथ उस कर्नेल इमेज में लिंक होता है
जो लक्ष्य हार्डवेयर पर बूट होती है। यह परत आज Rust में लिखी है और Lean में जा रही है
(नीचे "चल रहा कार्य" देखें)।

यह परियोजना seL4 के capability-आधारित सुरक्षा मॉडल को और, बढ़ते हुए, seL4 के
उपयोगकर्ता को दिखने वाले ABI को बनाए रखती है, जबकि Lean से उसके बारे में और अधिक
सिद्ध करती है और जहाँ seL4 कोई कमी छोड़ता है वहाँ उसे सुदृढ़ करती है। पूर्ण विनिर्देश
[`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) है; नीचे के बिंदु उसी के
प्रवेश-द्वार हैं।

### seL4 का ABI

- **seL4-MCS के सिस्टम कॉल** — MCS के ग्यारह सिस्टम कॉल (`Call` … `Yield`), `x7` में
  उसी क्रमांकन से जैसे seL4 करता है; संक्रिया सिस्टम कॉल, आह्वानित capability के
  प्रकार और संदेश लेबल से चुनी जाती है (`Syscall.selectOperation`), seL4 की तरह
- **seL4 के त्रुटि और फ़ॉल्ट पेलोड** — `LookupFault`, seL4 के संदेश-रजिस्टर क्रम में
  त्रुटि फ़्रेम के पेलोड शब्द, प्राप्ति-पक्ष के capability फ़ॉल्ट, `Restart` अवस्था,
  अतिरिक्त capability के रूप में दिए गए capability तर्क, और capability में रखा गार्ड
  तथा एक ही `resolveAddressBits`
- **seL4 के आह्वान** — CNode, untyped का retype और रीसेट, फ़्रेम और पेज टेबल, ASID
  नियंत्रण और ASID पूल (पूल हटाना सहित), कैश रखरखाव और `GetAddress`, IRQ, शेड्यूलिंग
  संदर्भ आह्वान, और प्राथमिकता, पता-स्थान, IPC बफ़र, निलंबन, पुनरारंभ, सूचना तथा
  टाइमआउट एंडपॉइंट के TCB आह्वान, seL4 के लेबलों के अंतर्गत; हर एक वही अधिकार जाँचता है
  जो seL4 जाँचता है (या कोई नहीं, जहाँ seL4 कोई नहीं जाँचता)। अनुरूपता तालिका
  [`SeLe4n/Testing/Sel4ConformanceTable.lean`](../../../SeLe4n/Testing/Sel4ConformanceTable.lean)
  में seL4 के हर सिस्टम कॉल और आह्वान लेबल की एक पंक्ति seLe4n में उसकी स्थिति के साथ
  है, और `sel4LabelRows_agree` उसे कर्नेल से मिलाकर जाँचता है
- seL4 ABI का शेष कार्य सक्रिय वर्कस्ट्रीम WS-SX है: seL4 की थ्रेड अवस्थाएँ, टाइमआउट
  फ़ॉल्ट की डिलीवरी (टाइमआउट हैंडलर स्लॉट और `TCB_SetTimeoutEndpoint` पहले से हैं),
  seL4 कोड के रूप में त्रुटि लेबल, और बाकी TCB तथा डोमेन आह्वान; इसकी पंक्तियाँ
  [`docs/planning/SEL4_ABI_FIDELITY_PLAN.md`](../../../docs/planning/SEL4_ABI_FIDELITY_PLAN.md)
  में हैं

### शेड्यूलिंग और रियल-टाइम

- **capability के रूप में शेड्यूलिंग संदर्भ** — CPU समय एक कर्नेल ऑब्जेक्ट है।
  `SchedContext` seL4-MCS का बजट, अवधि और रीफ़िल रखता है, कोर के `SchedControl`
  प्राधिकार से कॉन्फ़िगर होता है और capability के ज़रिए थ्रेड से बँधता है; इसके
  अपरिवर्तनीय (`budgetWithinBounds`, `refillsConserved`) शीर्ष-स्तरीय बंडल का हिस्सा हैं।
  बैंडविड्थ पृथक्करण `refill_window_bound` है: कोई संदर्भ एक अवधि की किसी भी खिड़की में
  अपने बजट से अधिक नहीं चलता, यह seL4-MCS की स्लाइडिंग-विंडो गारंटी है। EDF मूल वाला
  पदानुक्रमित स्थिर-बैंडविड्थ शेड्यूलर, जो विपरीत गारंटी जोड़ता है (स्वीकृत सर्वर को हर
  खिड़की में अपना बजट मिलता है), नियोजित वर्कस्ट्रीम WS-CB है
  ([`docs/planning/HIERARCHICAL_CBS_PLAN.md`](../../../docs/planning/HIERARCHICAL_CBS_PLAN.md))
- **निष्क्रिय सर्वर** — सर्वर उस शेड्यूलिंग संदर्भ पर चलता है जो IPC के दौरान उसका
  क्लाइंट दान करता है; `donationChainAcyclic` चक्रीय दान को बाहर रखता है
- **स्थिर-समय शेड्यूलिंग** — seL4 की तरह हर डोमेन और प्राथमिकता के लिए एक तैयार कतार
  और एक बिटमैप: थ्रेड को चुनना, कतार में लगाना और हटाना निश्चित चरणों में होता है, और
  चुना गया थ्रेड सर्वोच्च प्राथमिकता वाला सिद्ध है
  (`chooseThreadEffectiveOnCore_selects_highest`)
- **सीमित विलंब** — सबसे खराब प्रतिक्रिया-समय की प्राचलिक सीमा,
  `wcrtBound D L_max N B P = D × L_max + N × (B + P)`
  (`bounded_scheduling_latency_exists`, प्रति-कोर रूप सहित),
  `SeLe4n/Kernel/Scheduler/Liveness/` के मॉड्यूलों पर सिद्ध

### कर्नेल ऑब्जेक्ट और मेमोरी

- **untyped मेमोरी से काटे गए ऑब्जेक्ट** — retype एक untyped capability के क्षेत्र से
  ऑब्जेक्ट काटता है, और untyped का रीसेट seL4 वाला है (बिना संतान वाली capability के
  अगले retype से पहले वह क्षेत्र को व्यवधान-योग्य ढंग से साफ़ करता है)। थ्रेड, एंडपॉइंट,
  सूचनाएँ, उत्तर, शेड्यूलिंग संदर्भ और CNode अपने untyped की अपनी सीमा में बनते हैं
  (`carvesIntoRange`), इसलिए उन्हें काटने में कर्नेल हीप नहीं लगता; बाकी प्रकारों को वहाँ
  ले जाना और कर्नेल की हीप जाँच (`CarveRequest.heapAdmitted`) हटाना सक्रिय वर्कस्ट्रीम
  WS-UC का शेष भाग है
- **कर्नेल प्रवेश कुछ आवंटित नहीं करता** — संकलित सिस्टम कॉल, फ़ॉल्ट और इंटरप्ट प्रवेश
  कोई हीप आवंटन नहीं करते; retype की कटाई अधिक से अधिक नए ऑब्जेक्ट की अपनी कोशिकाएँ
  आवंटित करती है, और अपने untyped की सीमा में बनने वाले प्रकार के लिए कुछ नहीं। QEMU
  हीप गेट (`scripts/test_qemu_heap_allocations_per_syscall.sh`) बूट हुई इमेज पर हर
  प्रवेश को मापता है और किसी अन्य गिनती पर विफल होता है
- **डेटा संरचनाएँ** — ऑब्जेक्ट स्टोर ऑब्जेक्ट आईडी से अनुक्रमित एक सरणी (`ObjectStore`)
  है, इसलिए पढ़ना या लिखना एक कोशिका को छूता है; हर पता-स्थान की मैपिंग उसकी अनुवाद
  तालिकाओं में रहती है, जिन्हें कर्नेल चलकर देखता और वहीं लिखता है; CNode seL4 की तरह
  `2^radix` स्लॉट की एक सपाट सरणी है; रन कतारें, एंडपॉइंट और सूचना कतारें तथा उत्तर
  प्रतीक्षक TCB से जुड़े वलय हैं, हर एक के साथ एक घोस्ट अमूर्त कतार जिससे लिंकों का मेल
  सिद्ध है। एंडपॉइंट एक प्रतीक्षा वलय और seL4 का अवस्था-बिट है (भेजने वाले प्रतीक्षा में
  हैं या प्राप्त करने वाले), और प्रतीक्षक seL4-MCS की तरह प्राथमिकता से क्रमित हैं
  (`WaitRing.insertByPriority`)
- **लिखने से पहले जाँच** — कर्नेल संक्रिया अपने पहले लेखन से पहले हर अस्वीकृति तय करती
  है, इसलिए अस्वीकृत कॉल कुछ नहीं बदलता, और संकलित कर्नेल किसी लेखन के आर-पार पुरानी
  अवस्था कभी नहीं थामे रखता; अवस्था-धारण गेट (`tests/StateHoldGate.lean`) ऐसे किसी भी
  धारण को अस्वीकार करता है
- **स्लॉटों से जुड़ा capability व्युत्पत्ति वृक्ष** — हर स्लॉट अपने जनक, पहले शिशु और
  सहोदर के लिंक (seL4 का मैपिंग डेटाबेस) रखता है, जिनकी वृक्ष से सहमति सिद्ध है; हटाना,
  निरस्तीकरण (seL4 का `cteRevoke` लूप) और स्लॉट स्थानांतरण इन लिंकों पर चलते हैं
- **VSpace** — प्रति फ़्रेम W^X लागू करने वाली ARMv8 पेज तालिकाएँ, और मेमोरी-प्रकार
  जाँचें जो RAM के बिना-कैश उपनाम को अस्वीकार करती हैं

### सुरक्षा और सत्यापन

- **N-डोमेन सूचना प्रवाह** — किसी भी संख्या के सुरक्षा डोमेनों पर पैरामीटरीकृत प्रवाह
  नीतियाँ; एक प्रवर्तन सीमा जिसकी लंबाई `enforcementBoundaryExtended_count` तय करता है
  (और प्रति-कोर सीमा के लिए `enforcementBoundaryPerCore_count`); `NonInterferenceStep`
  के हर कंस्ट्रक्टर के लिए एक अहस्तक्षेप प्रमेय (कर्नेल के IPC बफ़र लेखन से होकर जाने
  वाले प्रवाह अभी शामिल नहीं:
  [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) §4 देखें); और
  अवर्गीकरणों का एक सीमित, विफलता पर बंद ऑडिट रिकॉर्ड, जो `auditTrail` capability से
  पढ़ा जाता है
- **संयोजित प्रमाण परत** — `proofLayerInvariantBundle`
  (`SeLe4n/Kernel/Architecture/Invariant.lean`) हर उपप्रणाली के अपरिवर्तनीय बंडल
  (शेड्यूलर, capability, IPC और शेड्यूलर से उसका युग्मन, जीवनचक्र,
  VSpace, अंतर-उपप्रणाली, TLB और निर्देश-कैश सुसंगति, TLB शूटडाउन, डीक्लासिफ़िकेशन ऑडिट
  लॉग, और हर जुड़ी संरचना की अपने भूत से सहमति) को एक दायित्व में जोड़ती है, जो बूट से
  हर संक्रिया तक बना रहता है
- **मल्टीकोर** — प्रति-कोर शेड्यूलिंग, कोर-पार IPC और जगाना, और आरंभ करने वाले कोर के
  अनुसार लेनों में TLB शूटडाउन; हर कर्नेल प्रवेश एक टिकट लॉक के अधीन चलता है, जैसे seL4
  का SMP कर्नेल अपने बड़े लॉक के अधीन। प्रमाण `maxCoreCount` तक किसी भी कोर संख्या के
  लिए सही हैं (`numCores_pos`, `numCores_le_max`), और दोनों परिनियोजन चार कोर पर चलते
  हैं; SMP समापन वर्कस्ट्रीम (WS-SM) जारी है
- **जाँचे गए बिल्डर से बूट** — बूट `IntermediateState` पर `Builder` संक्रियाओं से
  प्रारंभिक अवस्था बनाता है, जिनमें से हर एक अवस्था के अपरिवर्तनीयों के साक्ष्य साथ रखती
  है, फिर बनी हुई अवस्था स्थापित करता है; बूट जाँचें उन्हें तोड़ने वाले प्लेटफ़ॉर्म
  विन्यास को अस्वीकार करती हैं

## चल रहा कार्य

नीचे का हर बिंदु इस README में कही गई किसी बात को बदलेगा। स्थिति
[`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md)
और [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) में है।

- **हार्डवेयर परत Lean में** — कर्नेल के सिस्टम निर्देश Lean द्वारा बनाए गए C कोड में
  इनलाइन प्रिमिटिव बनते हैं (`SeLe4n/Kernel/Architecture/AArch64Primitives.lean`; अब तक
  TLB रखरखाव और कोर सूचकांक), और बूट अपनी अनुवाद तालिकाएँ Lean में गणना करता है
  (`BootTranslation.lean`)। लक्ष्य Rust-रहित कर्नेल इमेज है, आर्किटेक्चर, इंटरप्ट
  नियंत्रक, टाइमर और बोर्ड के इंटरफ़ेस के पीछे, ताकि कर्नेल दूसरे हार्डवेयर पर जा सके;
  Rust उपयोगकर्ता-स्थान रैपर क्रेटों में रहता है। इंटरफ़ेस
  [`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md) §4
  में वर्णित हैं
- **हर ऑब्जेक्ट untyped मेमोरी में** (WS-UC) — बाकी प्रकार अपने untyped की सीमा में
  जाते हैं, ऑब्जेक्ट आईडी 32-बिट शब्द बनते हैं, और कर्नेल की हीप जाँच हट जाती है
  ([`docs/planning/UNTYPED_BACKED_CELLS_PLAN.md`](../../../docs/planning/UNTYPED_BACKED_CELLS_PLAN.md))
- **seL4 ABI का शेष** (WS-SX) — टाइमआउट फ़ॉल्ट की डिलीवरी, seL4 की थ्रेड अवस्थाएँ, seL4
  कोड के रूप में त्रुटि लेबल, रजिस्टर और विन्यास के TCB आह्वान, और डोमेन आह्वान, फिर
  वर्कस्ट्रीम का समापन
- **Odo के लिए वर्चुअलाइज़ेशन** (WS-VZ) — EL2 पर कर्नेल (होस्ट एक्सटेंशन वाले कोर पर v0.38.18 से पहले से ही),
  स्टेज-2 अनुवाद के अधीन अतिथि पता-स्थान (डिस्क्रिप्टर
  `SeLe4n/Kernel/Architecture/Stage2Descriptor/` में मॉडल किया गया है), वर्चुअल CPU,
  अतिथि निकास, वर्चुअल इंटरप्ट और समय, और कर्नेल के स्वामित्व वाले Arm SMMUv3 के पीछे
  उपकरण
  ([`docs/planning/HYPERVISOR_SUPPORT_PLAN.md`](../../../docs/planning/HYPERVISOR_SUPPORT_PLAN.md))
- **कोर संख्या बूट पर पढ़ी जाए** — प्रमाण पहले से किसी भी संख्या के लिए सही हैं;
  परिनियोजन अभी चार तय करते हैं
- **उसके बाद, इस क्रम में** — प्रवेशों के आर-पार बना रहने वाला अपरिवर्तनीय (WS-PK,
  [`INVARIANT_ACROSS_ENTRIES_PLAN.md`](../../../docs/planning/INVARIANT_ACROSS_ENTRIES_PLAN.md)),
  पदानुक्रमित स्थिर-बैंडविड्थ सर्वर (WS-CB), कैश न देखने वाले उपकरणों के लिए अनकैश्ड RAM
  (WS-UR), और हर कर्नेल प्रवेश की सिद्ध समय-सीमा (WS-ET,
  [`ENTRY_TIME_BOUND_PLAN.md`](../../../docs/planning/ENTRY_TIME_BOUND_PLAN.md))

## वर्तमान स्थिति

| विशेषता | मान |
|---------|-----|
| **Lean टूलचेन** | `v4.37.1` |
| **Rust क्रेट** | `sele4n-types`, `sele4n-abi`, `sele4n-sys` (उपयोगकर्ता-स्थान रैपर), `sele4n-hal` (कर्नेल की हार्डवेयर परत और इमेज), `sele4n-lean-runtime` (स्वतंत्र रनटाइम, जिससे Lean से संकलित कोड लिंक होता है) और होस्ट परीक्षण `sele4n-lean-boundary` |
| **लक्ष्य हार्डवेयर** | Raspberry Pi 5 (BCM2712 / ARM Cortex-A76 / ARMv8-A) |
| **बूट लेन** | हर QEMU लेन पहले [rpi5_machine](https://github.com/swva-technologies/rpi5_machine) की `raspi5b` मशीन पर Raspberry Pi 5 इमेज बूट करती है, फिर QEMU के `virt` पर `virt` इमेज; `scripts/rpi5_bench.sh` CI की बनाई इमेज को असली बोर्ड पर बूट करता है |
| **वर्कस्ट्रीम** | हर खुले वर्कस्ट्रीम की स्थिति: [`docs/agent_guide/WORKSTREAM_CONTEXT.md`](../../../docs/agent_guide/WORKSTREAM_CONTEXT.md); सूचकांक और ऋण रजिस्टर: [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) |
| **ऑडिट** | [`docs/audits/`](../../../docs/audits/README.md) — सक्रिय ऑडिट की सामग्री; पिछले ऑडिट संग्रहीत हैं |
| **कोडबेस मानचित्र** | `codebase_map.json`, मशीन-पठनीय घोषणा सूची: कभी कमिट नहीं होती; CI `main` पर हर पुश के लिए इसे `codebase-map` आर्टिफ़ैक्ट के रूप में प्रकाशित करता है |

वर्तमान संस्करण और कोड के आँकड़े [अंग्रेज़ी README](../../../README.md#current-state) में हैं।

## त्वरित आरंभ

```bash
./scripts/setup_lean_env.sh    # install the Lean toolchain and test dependencies
source ~/.elan/env
lake build                     # build the default targets
lake exe sele4n                # run the trace harness
./scripts/test_smoke.sh        # hygiene + build + trace + negative-state
```

`lake build` केवल वही बनाता है जो `Main.lean` और परीक्षण निष्पादनयोग्यों से पहुँच में
है; किसी `.lean` फ़ाइल को कमिट करने से पहले उसका मॉड्यूल नाम से बनाएँ
(`lake build <Module.Path>`)। पूरा कार्यप्रवाह
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) में है, और हर योगदानकर्ता के नियम
[`CLAUDE.md`](../../../CLAUDE.md) में।

## दस्तावेज़ीकरण

| यहाँ से शुरू करें | फिर |
|-------------------|-----|
| [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) — कार्यप्रवाह, सत्यापन, PR चेकलिस्ट | [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md) — विनिर्देश और पड़ाव |
| [`docs/gitbook/README.md`](../../../docs/gitbook/README.md) — पूरी पुस्तिका | [`docs/spec/SEL4_SPEC.md`](../../../docs/spec/SEL4_SPEC.md) — seL4 का संदर्भ शब्दार्थ |
| [`docs/CLAIM_EVIDENCE_INDEX.md`](../../../docs/CLAIM_EVIDENCE_INDEX.md) — हर सार्वजनिक दावा, उसे थामने वाली जाँच के साथ | [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) — हर स्थगित मद, उसके स्वामी के साथ |
| [`CONTRIBUTING.md`](../../../CONTRIBUTING.md) — योगदान कार्यप्रवाह | [`CHANGELOG.md`](../../../CHANGELOG.md) — [`docs/changelog/`](../../../docs/changelog/) में प्रति-संस्करण प्रविष्टियों की अनुक्रमणिका |

## सत्यापन कमांड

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

किसी भी PR से पहले कम से कम `test_smoke.sh` चलाएँ, और प्रमेय, अपरिवर्तनीय या Tier 3
एंकर बदलते समय `test_full.sh`। हर टियर अपनी पहली विफल जाँच पर रुकता है; सभी विफलताएँ
एक बार में इकट्ठी करने के लिए `--continue` दें।

`rust/` के अंतर्गत किसी भी बदलाव के बाद Rust की **दोनों** लेन चलाएँ। वे एक ही क्रेट के
असंयुक्त आधे भागों को कवर करती हैं: होस्ट पर हर `#[cfg(target_arch = "aarch64")]`
ब्लॉक rustc या clippy के देखने से पहले हटा दिया जाता है, इसलिए होस्ट लेन HAL का
अधिकांश भाग बनाने वाले सशर्त ब्लॉक, `asm!` स्थल और `.S` स्रोत नहीं देख पाती। क्रॉस लेन
`sele4n-hal` को `aarch64-unknown-none-softfloat` के लिए दोनों प्रोफ़ाइलों में बनाती है,
जाँचती है कि असेंबली स्रोत सचमुच असेंबल हुए, क्रॉस लक्ष्य पर lint चलाती है, और release
ऑब्जेक्टों को डिसअसेंबल करके सिद्ध करती है कि वे कोई FP/SIMD रजिस्टर उपयोग नहीं करते।
QEMU लेनें पहली बार `scripts/setup_rpi5_machine.sh` में पिन किए कमिट पर rpi5_machine
बनाती हैं; जिस लेन की कोई पूर्व-शर्त अनुपस्थित हो, वह सफल नहीं बल्कि NOT RUN बताती है।
पूरी सूची [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) में है।

टेस्ट बेंच एक असली बोर्ड चलाती है जो बगल के कंप्यूटर से नेटवर्क पर बूट होता है, अपने
डीबग UART पर लिखता है और एक स्मार्ट प्लग से बिजली पाता है, इसलिए किसी रन के लिए बोर्ड के
पास किसी की ज़रूरत नहीं। `scripts/rpi5_bench_host_setup.sh` उस कंप्यूटर को एक बार सेट
करता है और `scripts/rpi5_bench_eeprom.sh` बोर्ड का बूटलोडर; उपयोग-विधि
`scripts/rpi5_bench.sh` के आरंभ में है। रिलीज़ बिल्ड (HAL सुविधा `kernel_console` के
बिना) कुछ नहीं छापता और बोर्ड का डीबग पोर्ट एक उपयोगकर्ता प्रोग्राम को सौंप देता है; हर
परीक्षण इमेज डीबग बिल्ड है जो उसे रखता है।

## वास्तुकला

seLe4n स्तरित अनुबंधों के रूप में संगठित है, हर एक में निष्पादन योग्य संक्रमण और
मशीन-जाँचित अपरिवर्तनीय-संरक्षण प्रमाण हैं:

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

## स्रोत संरचना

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

हर उपप्रणाली **Operations/Invariant विभाजन** का पालन करती है: संक्रमण
`Operations.lean` में, प्रमाण `Invariant.lean` में। एकीकृत `apiInvariantBundle` सभी
उपप्रणाली अपरिवर्तनीयों को एक प्रमाण-दायित्व में एकत्र करता है। उपप्रणाली मानचित्र
[`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5 है; प्रति-फ़ाइल पूरी सूची के लिए
कोडबेस मानचित्र देखें।

## seL4 से तुलना

| विशेषता | seL4 | seLe4n |
|---------|------|--------|
| **सिस्टम कॉल ABI** | MCS सिस्टम कॉल, आह्वान लेबल, त्रुटि और फ़ॉल्ट पेलोड | वही कॉल, वही क्रमांकन और लेबल से चुने गए आह्वान, अनुरूपता तालिका द्वारा पंक्ति-दर-पंक्ति seL4 17.0.0 से मिलाए गए, और seL4 की त्रुटियों के पेलोड शब्द; seL4 कोड के रूप में त्रुटि लेबल और बाकी आह्वान WS-SX की पंक्तियाँ हैं |
| **शेड्यूलिंग** | छिटपुट-सर्वर रीफ़िल वाले MCS शेड्यूलिंग संदर्भ | वही रीफ़िल इंजन, संरक्षण अपरिवर्तनीय और प्रति खिड़की एक बजट की सीमा (`refill_window_bound`) सिद्ध; EDF मूल वाला पदानुक्रमित CBS नियोजित (WS-CB) |
| **निष्क्रिय सर्वर** | SchedContext दान | `donationChainAcyclic` अपरिवर्तनीय के साथ सत्यापित दान |
| **IPC** | प्रति एंडपॉइंट एक कतार, TCB से जुड़ी | वही आकार: प्रति एंडपॉइंट seL4 के अवस्था-बिट के साथ एक प्रतीक्षा वलय, TCB से जुड़ा और seL4-MCS की तरह प्राथमिकता से क्रमित, किसी भी स्थान से O(1) निष्कासन, और एक घोस्ट कतार से लिंकों का मेल सिद्ध |
| **सूचना प्रवाह** | विन्यस्त प्रणाली के विभाजनों के बीच असंक्रामी अहस्तक्षेप | विन्यास-योग्य N-डोमेन नीति, `enforcementBoundaryExtended_count` से तय प्रवर्तन सीमा, प्रति-चरण अहस्तक्षेप प्रमेय, और हर अधिकृत अवर्गीकरण का capability-नियंत्रित ऑडिट रिकॉर्ड |
| **सीमित विलंब** | कोई औपचारिक WCRT सीमा नहीं | `wcrtBound D L_max N B P = D × L_max + N × (B + P)`, लाइवनेस मॉड्यूलों पर सिद्ध |
| **ऑब्जेक्ट स्टोर** | भौतिक पतों पर, अपने untyped की मेमोरी में ऑब्जेक्ट | ऑब्जेक्ट आईडी से अनुक्रमित सरणी: पढ़ना या लिखना एक कोशिका; CNode seL4 की तरह सपाट स्लॉट सरणियाँ; थ्रेड, एंडपॉइंट, सूचनाएँ, उत्तर, शेड्यूलिंग संदर्भ और CNode अपने untyped की सीमा में बनते हैं, बाकी प्रकार WS-UC में आते हैं |
| **मेमोरी मैपिंग** | कर्नेल W^X लागू नहीं करता | प्रति फ़्रेम W^X अपरिवर्तनीय के रूप में लागू; मेमोरी-प्रकार जाँचें RAM के बिना-कैश उपनाम को अस्वीकार करती हैं |
| **प्रमाण** | Isabelle/HOL, परिशोधन द्वारा C कोड पर | Lean 4, निष्पादन योग्य संक्रमणों के साथ; शून्य sorry/axiom (गिनती ऊपर की तालिका में) |
| **प्लेटफ़ॉर्म** | C-स्तरीय HAL | टाइप किए सीमा अनुबंधों वाला `PlatformBinding` टाइपक्लास; एक Rust हार्डवेयर परत, जिसके निर्देश Lean में जा रहे हैं (`AArch64Primitives`) |

## लाइसेंस और तृतीय-पक्ष श्रेय

seLe4n स्वयं GNU General Public License v3.0 या उसके बाद के संस्करण (GPLv3+)
के अंतर्गत लाइसेंस प्राप्त है; पूर्ण पाठ के लिए [`LICENSE`](../../../LICENSE) देखें।
तृतीय-पक्ष बिल्ड निर्भरताएँ (`cc`, `find-msvc-tools`, `shlex`, सभी
`MIT OR Apache-2.0` के अंतर्गत द्वि-लाइसेंस प्राप्त) MIT विकल्प के अंतर्गत उपयोग
की जाती हैं; उनके मूल कॉपीराइट और अनुमति नोटिस
[`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md) में शब्दशः
पुनः प्रस्तुत किए गए हैं। कर्नेल बाइनरी में रनटाइम पर लिंक किया गया कोई
तृतीय-पक्ष कोड मौजूद नहीं है — HAL `#![no_std]` है और केवल `core::*` का उपयोग

अपवाद `rust/` के यूज़र-स्पेस क्रेट `sele4n-types`, `sele4n-abi` और `sele4n-sys` हैं: ये और इनमें किए गए योगदान MIT लाइसेंस के अंतर्गत हैं।
करता है।

---

> यह दस्तावेज़ [English README](../../../README.md) का अनुवाद है।
