# seLe4n में योगदान

seLe4n में योगदान देने के लिए धन्यवाद — यह उत्पादन-उन्मुख माइक्रोकर्नेल है, जो Lean 4 में लिखा गया है और जिसके प्रमाण मशीन से जाँचे गए हैं।

---

🌐 [English](../../../CONTRIBUTING.md) | [简体中文](../zh-CN/CONTRIBUTING.md) | [Español](../es/CONTRIBUTING.md) | [日本語](../ja/CONTRIBUTING.md) | [한국어](../ko/CONTRIBUTING.md) | [العربية](../ar/CONTRIBUTING.md) | [Français](../fr/CONTRIBUTING.md) | [Português](../pt-BR/CONTRIBUTING.md) | [Русский](../ru/CONTRIBUTING.md) | [Deutsch](../de/CONTRIBUTING.md) | **हिन्दी** | [Українська](../uk/CONTRIBUTING.md)

---

यह दस्तावेज़ [CONTRIBUTING.md](../../../CONTRIBUTING.md) का अनुवाद है; दोनों में अंतर होने पर अंग्रेज़ी संस्करण मान्य है।

## लाइसेंस

seLe4n [GNU General Public License v3.0 या बाद के संस्करण](../../../LICENSE) के अंतर्गत लाइसेंस प्राप्त है। इस परियोजना में पुल रिक्वेस्ट या कोड जमा करके आप सहमत होते हैं कि आपका योगदान इसी GPL-3.0-or-later लाइसेंस के अंतर्गत होगा। आप यह भी प्रमाणित करते हैं कि आपको इस लाइसेंस के अंतर्गत योगदान जमा करने का अधिकार है।

अपवाद `rust/` के अंतर्गत उपयोगकर्ता-स्थान क्रेट `sele4n-types`, `sele4n-abi` और `sele4n-sys` हैं: ये MIT लाइसेंस के अंतर्गत हैं, और इनमें आपका योगदान प्रत्येक क्रेट की `LICENSE` फ़ाइल के MIT लाइसेंस के अंतर्गत होगा।

केवल बिल्ड के समय उपयोग होने वाली Rust निर्भरताएँ MIT/Apache-2.0 के अंतर्गत हैं; उनका श्रेय [`THIRD_PARTY_LICENSES.md`](../../../THIRD_PARTY_LICENSES.md) में है। चलते समय की कर्नेल बाइनरी में कोई तृतीय-पक्ष क्रेट नहीं है।

## 5 मिनट में योगदानकर्ता मार्ग

1. **कार्यप्रवाह + मानक:** [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md)
2. **परीक्षण स्तर:** [`docs/TESTING_FRAMEWORK_PLAN.md`](../../../docs/TESTING_FRAMEWORK_PLAN.md)
3. **CI नीति:** [`docs/CI_POLICY.md`](../../../docs/CI_POLICY.md)
4. **परियोजना का दायरा + वर्कस्ट्रीम:** [`docs/spec/SELE4N_SPEC.md`](../../../docs/spec/SELE4N_SPEC.md)
5. **नवीनतम ऑडिट:** [`docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md`](../../../docs/audits/AUDIT_v0.30.11_COMPREHENSIVE.md)
6. **दर्ज ऋण:** [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md)

पूर्ण पुस्तिका: [`docs/gitbook/README.md`](../../../docs/gitbook/README.md)

## ब्रांच नीति

- **कभी सीधे `main` पर पुश न करें।** एक फ़ीचर ब्रांच बनाएँ, उसे पुश करें और मेंटेनर को PR के ज़रिए मर्ज करने दें।
- हर ब्रांच में काम का एक सुसंगत हिस्सा। अगर कोई हिस्सा अपेक्षा से बड़ा हो जाए, तो समीक्षा माँगने से पहले उसे बाँट दें।
- वर्कस्ट्रीम पहचानकर्ता कमिट संदेशों और PR विवरण में लिखे जाते हैं, पहचानकर्ता नामों में नहीं ([`CLAUDE.md`](../../../CLAUDE.md) में "Internal-first naming" देखें)।

## प्री-कमिट हुक (अनिवार्य)

अपने पहले कमिट से पहले प्री-कमिट हुक इंस्टॉल करें:

```bash
./scripts/install_git_hooks.sh
```

हुक हर बदले गए `.lean` मॉड्यूल को `lake build <Module>` से बनाता है और `sorry` लाने वाले किसी भी कमिट को अस्वीकार करता है। **इसे `--no-verify` से बायपास न करें** — अगर यह कमिट रोकता है, तो मूल कारण ठीक करें।

`scripts/setup_lean_env.sh` इंस्टॉलर को अपने-आप चलाता है; CI अपनी चेकआउट प्रति पर `./scripts/install_git_hooks.sh --check` चलाकर पुष्टि करता है कि इंस्टॉलर पूरा चला, इसलिए स्वचालित इंस्टॉल पथ में गड़बड़ी हर PR को विफल कर देती है।

## PR खोलने से पहले आवश्यक जाँच

```bash
./scripts/test_smoke.sh     # minimum gate (Tier 0-2)
./scripts/test_full.sh      # required for theorem/invariant changes (Tier 0-3)
```

Rust-पक्ष के बदलावों के लिए, पूरी Rust जाँच भी चलाएँ (जो CI और `test_smoke.sh` वास्तव में चलाते हैं — यह साधारण वर्कस्पेस परीक्षण के साथ `--features std` परीक्षण, ABI अनुरूपता परीक्षण-समूह, `cargo fmt --check` और सभी टार्गेट पर clippy जोड़ती है):

```bash
./scripts/test_rust.sh
```

ABI या डिकोड परत के बदलावों के लिए यह भी चलाएँ:

```bash
./scripts/test_abi_roundtrip.sh
./scripts/test_rust_conformance.sh
```

## फ़ाइल आकार परिपाटी (2000 पंक्तियों की सीमा)

उत्पादन `.lean` मॉड्यूल **2000 पंक्तियों** से छोटे रहने चाहिए। यह एक दिशानिर्देश है, जाँच नहीं — कई प्रमाण-भारी मॉड्यूल इसे पार करते हैं (रखी गई सूची `docs/agent_guide/LARGE_FILES.md` में "Known large files" के अंतर्गत है) — और जहाँ विभाजन उचित हो, वहाँ उपाय एक पुनः-निर्यात हब और उप-मॉड्यूल है (उदाहरण: `SeLe4n/Kernel/IPC/Invariant/Structural.lean`, `SeLe4n/Kernel/Capability/Invariant/Preservation.lean` और `SeLe4n/Kernel/Lifecycle/Operations.lean`)। हब फ़ाइलें केवल आयात और पुनः-निर्यात करती हैं, इसलिए विभाजन के बाद मौजूदा `import` कथन बिना बदलाव काम करते रहते हैं।

अगर आपका बदलाव किसी फ़ाइल को सीमा से ऊपर ले जाता है, तो उसी PR में विभाजन की योजना बनाएँ — [`docs/REGISTERED_DEBT.md`](../../../docs/REGISTERED_DEBT.md) में WS-AN AN3-C / AN4-F / AN4-G विभाजन तरीका दिखाते हैं।

`CHANGELOG.md` और अन्य दस्तावेज़ तथा ऐतिहासिक सामग्री इस सीमा से मुक्त हैं।

## PR की आवश्यकताएँ

- आगे बढ़ाए गए वर्कस्ट्रीम बताएँ; प्रेरक ऑडिट या उप-कार्य का उल्लेख कमिट विवरण में करें, पहचानकर्ता नामों में **नहीं**।
- दायरा काम के एक सुसंगत हिस्से तक सीमित रखें।
- संक्रमण नियतात्मक होने चाहिए (स्पष्ट सफलता या विफलता)।
- इनवेरिएंट और प्रमेयों के अद्यतन कार्यान्वयन के बदलावों के साथ हों।
- उसी PR में दस्तावेज़ सिंक करें — README, SPEC, GitBook, चेंजलॉग प्रविष्टि फ़ाइल, और Lean स्रोत बदलने पर मेट्रिक्स (`./scripts/sync_documentation_metrics.sh`)।
- `scripts/website_link_manifest.txt` अद्यतन किए बिना वेबसाइट से जुड़े किसी पथ का नाम न बदलें और न हटाएँ (Tier 0 इसे जाँचता है)।
- `SeLe4n/` या `Main.lean` में कोई `sorry` / `axiom` / `native_decide` न लाएँ।
- पूरी जाँच-सूची [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) में है।

## CI सुरक्षा टिप्पणी (DOC-M08)

`.github/workflows/` के CI वर्कफ़्लो केवल `pull_request` ट्रिगर का उपयोग करते हैं (`pull_request_target` का नहीं)। यह जानबूझकर है: `pull_request` रिपॉज़िटरी के रहस्यों तक पहुँच के बिना PR के HEAD कमिट पर वर्कफ़्लो चलाता है, इसलिए कोई दुर्भावनापूर्ण PR टोकन नहीं निकाल सकता। जिन वर्कफ़्लो को लिखने की अनुमति चाहिए (जैसे रिलीज़ टैग करना), वे अपनी अलग सुरक्षित वर्कफ़्लो फ़ाइलों में हैं, जो केवल संरक्षित ब्रांच पर `push` होने पर चलती हैं और हाथ से समीक्षा की जाती हैं।

नया वर्कफ़्लो जोड़ते समय डिफ़ॉल्ट रूप से `pull_request` का उपयोग करें। `pull_request_target` पर जाने के लिए PR विवरण में दर्ज सुरक्षा समीक्षा आवश्यक है।
