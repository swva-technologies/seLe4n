# त्वरित आरंभ मार्गदर्शिका

यह मार्गदर्शिका एक खाली कंप्यूटर से seLe4n को बनाने, चलाने और परखने तक ले जाती है। seLe4n Lean 4 में लिखा, मशीन-जाँचे प्रमाणों वाला एक माइक्रोकर्नेल है।

---

🌐 [English](../../../README.md#quick-start) | [简体中文](../zh-CN/QUICKSTART.md) | [Español](../es/QUICKSTART.md) | [日本語](../ja/QUICKSTART.md) | [한국어](../ko/QUICKSTART.md) | [العربية](../ar/QUICKSTART.md) | [Français](../fr/QUICKSTART.md) | [Português](../pt-BR/QUICKSTART.md) | [Русский](../ru/QUICKSTART.md) | [Deutsch](../de/QUICKSTART.md) | **हिन्दी** | [Українська](../uk/QUICKSTART.md)

---

## पूर्वापेक्षाएँ

- **ऑपरेटिंग सिस्टम:** Linux (अनुशंसित), macOS या Windows पर WSL2
- **Git** और **Bash**-संगत शेल
- Lean टूलचेन डाउनलोड करने के लिए **इंटरनेट कनेक्शन**
- टूलचेन और `.lake/` के अंतर्गत बिल्ड आउटपुट के लिए **खाली डिस्क स्थान**
- **वैकल्पिक: rustup**, केवल Rust क्रेटों और कर्नेल के लक्ष्य (`aarch64-unknown-none-softfloat`) के लिए

> **नोट:** Lean पहले से स्थापित करने की ज़रूरत नहीं। सेटअप स्क्रिप्ट elan स्थापित करती है, और elan वह Lean संस्करण लाता है जो `lean-toolchain` बताता है।

## चरण 1: रिपॉज़िटरी क्लोन करें

```bash
git clone https://github.com/swva-technologies/seLe4n.git
cd seLe4n
```

## चरण 2: परिवेश सेट करें

```bash
./scripts/setup_lean_env.sh
```

यह स्क्रिप्ट:

- Lean का संस्करण प्रबंधक elan और `lean-toolchain` वाला Lean संस्करण (Lake सहित) स्थापित करती है
- git का pre-commit हुक (`scripts/install_git_hooks.sh`) स्थापित करती है
- परीक्षण उपकरण shellcheck और ripgrep स्थापित करती है
- यदि `PATH` में `rustup` है, तो `rust/rust-toolchain.toml` में तय Rust टूलचेन स्थापित करती है

परीक्षण उपकरणों के बिना:

```bash
./scripts/setup_lean_env.sh --skip-test-deps
```

`lake` चलाने वाले हर शेल को पहले यह चाहिए:

```bash
source ~/.elan/env
```

## चरण 3: प्रोजेक्ट बनाएँ

```bash
source ~/.elan/env && lake build
```

`lake build` डिफ़ॉल्ट लक्ष्य बनाता है, यानी वह सब जहाँ तक `Main.lean` और परीक्षण निष्पादन-योग्य पहुँचते हैं। Lean बनाते समय हर प्रमाण जाँचता है; प्रमाण-सतह में कोई `sorry` और कोई `axiom` नहीं है। पहला बिल्ड बाद के वृद्धिशील बिल्डों से काफ़ी अधिक समय लेता है।

जिस मॉड्यूल तक डिफ़ॉल्ट लक्ष्य नहीं पहुँचते, उसे `lake build` नहीं बनाता। इसलिए किसी `.lean` फ़ाइल को कमिट करने से पहले उसका मॉड्यूल नाम से बनाएँ:

```bash
lake build SeLe4n.Kernel.Scheduler.Operations
```

## चरण 4: ट्रेस हार्नेस चलाएँ

```bash
lake exe sele4n
```

हार्नेस शेड्यूलिंग, capability, IPC, जीवनचक्र और सूचना प्रवाह के परिदृश्य कर्नेल से होकर चलाता है। उसका आउटपुट `tests/fixtures/main_trace_smoke.expected` से पंक्ति-दर-पंक्ति मेल खाना चाहिए; टियर 2 यह जाँचता है।

## चरण 5: परीक्षण चलाएँ

परीक्षण टियरों में बँटे हैं; हर टियर पिछले टियरों को शामिल करता है और पहली विफलता पर रुकता है (`--continue` सभी विफलताएँ इकट्ठी करता है)।

### टियर 0–1: स्वच्छता और बिल्ड

```bash
./scripts/test_fast.sh
```

स्वच्छता गेट (नामकरण, संस्करण, वेबसाइट लिंक, स्वयंसिद्ध आदि) और सभी लाइब्रेरियों, सुइटों और गेटों का पूरा बिल्ड।

### टियर 0–2: स्मोक परीक्षण (किसी भी PR से पहले न्यूनतम)

```bash
./scripts/test_smoke.sh
```

इसमें ट्रेस, नियतत्व, नकारात्मक-अवस्था सुइट, होस्ट पर Rust परीक्षण और टिकट लॉक व बूट तालिकाओं के ओरेकल जुड़ते हैं।

### टियर 0–3: पूर्ण परीक्षण

```bash
./scripts/test_full.sh
```

इसमें अपरिवर्तनीय एंकर जुड़ते हैं। प्रमेय, अपरिवर्तनीय या टियर 3 एंकर बदलने पर ज़रूरी।

### टियर 0–4: रात्रिकालीन परीक्षण

```bash
NIGHTLY_ENABLE_EXPERIMENTAL=1 ./scripts/test_nightly.sh
```

इसमें QEMU के अंतर्गत SMP स्वीकृति और रात्रिकालीन उम्मीदवार जुड़ते हैं।

### Rust और कर्नेल का लक्ष्य

```bash
./scripts/test_rust.sh
./scripts/test_aarch64_cross_build.sh
```

`test_rust.sh` होस्ट पर क्रेट बनाता और परखता है (fmt और clippy सहित); `test_aarch64_cross_build.sh` कर्नेल के असली लक्ष्य के लिए बनाता है। `rust/` के अंतर्गत किसी भी बदलाव के बाद दोनों चलाएँ: होस्ट बिल्ड हर `#[cfg(target_arch = "aarch64")]` ब्लॉक को छोड़ देता है।

## प्रोजेक्ट संरचना

| पथ | सामग्री |
|---|---|
| `SeLe4n/Prelude.lean` | टाइप किए पहचानकर्ता, कर्नेल मोनाड |
| `SeLe4n/Machine.lean` | मशीन-अवस्था के मूल तत्व |
| `SeLe4n/Model/` | ऑब्जेक्ट प्रकार, सिस्टम अवस्था, ऑब्जेक्ट स्टोर, बूट बिल्डर |
| `SeLe4n/Kernel/Scheduler/` | शेड्यूलर संक्रमण, प्रति-प्राथमिकता रन कतारें, जीवंतता |
| `SeLe4n/Kernel/SchedContext/` | शेड्यूलिंग संदर्भ: बजट, रीफ़िल, रिलीज़ कतारें |
| `SeLe4n/Kernel/Capability/` | CSpace: खोज, mint, प्रतिलिपि, स्थानांतरण, विलोपन, निरसन |
| `SeLe4n/Kernel/IPC/` | एंडपॉइंट और सूचना IPC, प्रतीक्षा वलय, capability स्थानांतरण |
| `SeLe4n/Kernel/Lifecycle/` | थ्रेड निलंबन और पुनरारंभ, retype, सफ़ाई |
| `SeLe4n/Kernel/Architecture/` | ARM64 पेज टेबल, अपवाद, इंटरप्ट, TLB और कैश, रजिस्टर व सिस्टम कॉल डिकोड |
| `SeLe4n/Kernel/InformationFlow/` | सुरक्षा लेबल, प्रक्षेपण, अहस्तक्षेप |
| `SeLe4n/Kernel/Concurrency/` | लॉक, मेमोरी मॉडल, SMP मान्यताएँ |
| `SeLe4n/Kernel/API.lean` | कर्नेल का सार्वजनिक इंटरफ़ेस और सिस्टम कॉल प्रेषण |
| `SeLe4n/Platform/` | प्लेटफ़ॉर्म अनुबंध, बूट, Raspberry Pi 5 और QEMU `virt` बाइंडिंग, Lean↔Rust सेतु |
| `SeLe4n/Testing/` | परीक्षण हार्नेस और अवस्था बिल्डर |
| `tests/` | निष्पादन-योग्य परीक्षण सुइट और फ़िक्स्चर |
| `rust/` | कर्नेल की हार्डवेयर परत, Lean रनटाइम, उपयोगकर्ता-स्थान क्रेट |

फ़ाइल सिस्टम ही प्रामाणिक सूची है; पूरा मानचित्र [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) §5 में है।

### Operations/Invariant विभाजन

हर कर्नेल उपप्रणाली निष्पादन-योग्य संक्रमणों (`Operations.lean`) को उनके मशीन-जाँचे संरक्षण प्रमाणों (`Invariant.lean`) से अलग रखती है। दोनों में से कोई भी फ़ाइल ऐसा नोड हो सकती है जो केवल उसी नाम की निर्देशिका के उप-मॉड्यूल आयात करे।

## संपादक सेटअप

### VS Code

1. [Lean 4 एक्सटेंशन](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) स्थापित करें
2. VS Code में प्रोजेक्ट निर्देशिका खोलें
3. एक्सटेंशन `lean-toolchain` से टूलचेन पढ़ता है और InfoView में प्रमाण-अवस्थाएँ दिखाता है

### Neovim

Neovim के लिए मिलती-जुलती सुविधाओं वाला [lean.nvim](https://github.com/Julian/lean.nvim) है।

## pre-commit हुक

सेटअप स्क्रिप्ट हुक स्थापित करती है। हाथ से, और जाँचने के लिए:

```bash
./scripts/install_git_hooks.sh
./scripts/install_git_hooks.sh --check
```

हुक:

1. हर स्टेज की गई `.lean` मॉड्यूल को `lake build <Module.Path>` से बनाता है
2. स्टेज की गई सामग्री में `sorry` अस्वीकार करता है
3. **git इंडेक्स** पर नामकरण गेट चलाता है (पहले स्टेज करें, फिर टियर 0 चलाएँ)
4. संस्करण वाली फ़ाइल स्टेज होने पर संस्करण-मेल जाँचता है

इसे कभी `--no-verify` से न टालें।

## अगले कदम

1. **अवलोकन** — [README](README.md): आर्किटेक्चर, वर्तमान स्थिति और seL4 से तुलना
2. **कार्यप्रवाह** — [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md): आदेश, नियम और PR जाँच-सूची
3. **पुस्तिका** — [`docs/gitbook/README.md`](../../../docs/gitbook/README.md): आर्किटेक्चर, प्रमाण और हार्डवेयर तक का रास्ता
4. **योगदान** — [योगदान मार्गदर्शिका](CONTRIBUTING.md)

## सामान्य समस्याएँ

### `elan` या `lake` नहीं मिलता

```bash
source ~/.elan/env
```

यह पंक्ति `~/.bashrc` या `~/.zshrc` में जोड़ें, ताकि हर नए शेल में रहे।

### गलत Lean संस्करण

```bash
elan show
```

सक्रिय टूलचेन वही होनी चाहिए जो `lean-toolchain` बताता है। यदि नहीं:

```bash
elan override set "$(cat lean-toolchain)"
```

### ब्रांच बदलने के बाद बिल्ड विफल होता है

```bash
lake clean
lake build
```

यह `.lake/build` के अंतर्गत बिल्ड आउटपुट हटाकर फिर से बनाता है।

### Rust लक्ष्य नहीं है

```bash
cd rust
rustup target add aarch64-unknown-none-softfloat
```

`rust/rust-toolchain.toml` केवल `rust/` के भीतर लागू होता है; cargo वहीं से चलाएँ, कभी मूल निर्देशिका से `--manifest-path` के साथ नहीं।

---

> यह दस्तावेज़ [अंग्रेज़ी README](../../../README.md#quick-start) के त्वरित आरंभ और [`docs/DEVELOPMENT.md`](../../../docs/DEVELOPMENT.md) के अंशों का अनुवाद है। अंतर होने पर अंग्रेज़ी संस्करण मान्य है।
