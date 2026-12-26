## 3. 形式化、逃逸内容、用途与研究

### 3.1 先库后证

按 [codex-formalize](skills/codex-formalize/SKILL.md) 先查 D5（含私有声明）、钉版 OmegaMath/OmegaInit、Mathlib 和 SPEC A17 允许的第三方库。检索可联网，判卷离线。记录检索范围与命中，缺能力标 `wait-for-capability`，不改全局配置。已有结果直接引用。派发前用 §8.1 的 bindonly-probe 核对。

[后端选择](src/README.md#选择编译后端)按实际 imports 判断。纯 Mathlib 直接导入所需模块。用 Omega 默认同源双编，若还需完整 Mathlib，导入 `OmegaBuild.Commands`，在全部 import 后、首个数学声明前写 `compile_only_with_mathlib`，下游继承。独立基础数学归上游 OmegaMath，依赖 Mathlib 的证明归 D5。[严格迁移](skills/omega-math-migration/SKILL.md)原位完成，保留钉版对象、可编译的对应证明和双后端证据，披露未证对应。

### 3.2 判形与准入

对基线未冻结的新增或变化模块和首冻模块逐声明审查。探针前登记拟新增事实，变更先重登记。展开别名、新助手、策略和定义等式，止于已有冻结项与钉版前置。仅实例化、代入、逻辑投影重组、规范化可得的结论判 `bind-only`。不得靠私有包装、换名、拆分、死项或同模块其他成果取得准入。

- `escape-witness` 须在 elaboration 后依赖闭包及归约后的活路径上，无法仅靠绑定得到，且非重述。真实新计算、构造或估计直接产出的结论自身也可作见证。
- 有消费的辅助声明可保留，须被其他声明的活证明实际使用，不计新增内容或模块见证。除下列例外，无消费的直接应用只作临时核验。仓内 atom 全绑定停止派发，混合任务只做缺口，连续两靶全绑定就换路线。
- `open-problem-resolution` 限第一、二档外部具名问题，探针前在议题逐字登记来源、完整陈述、档位和文献核对，精确结算。即使判为 `bind-only` 也继续实施，可首冻，不计入停手次数。只交必要定义、一个 result 和活路径助手。PR 引预登记，附 Problems 卷宗，在 Scribe 的 Describe 用 `OpenProblemResolutionClaim` 绑定问题、声明和 Proved/Refuted，仍核用途。另允许书中明确需要冻结 GID、D5 无同项的钉版 OmegaMath 出版引用，标书中位置和原声明，判形照实，成果归原证明。
- PR 逐项写 `proof_shape`、直接冻结依赖 GID 与 `statement_id`、`escape_witness` 和 `admission_basis`。无依据不得新增或首次冻结。不得用候选 pin 充当基线。

### 3.3 计算性内容的用途准入

探针前登记独立问题，PR 写 `question_answered` 和 `dominating_theorem_search`。一般定理足够就复用。逐声明核用途，Lean 头 `utility` 与正文相符。认证实例、有限枚举只准经验证的 `refutes`。除有效 `refutes` 外，检查器同批给首个具体输入、证书、可靠性应用和所解问题，数值归约同批履行同域、同参、同向前提且有真实消费者。反驳仍核判形及 §3.4 证据，首冻时核 `consumer` 的 import 可达性。全不命中才可填 `none` 并说明理由。

### 3.4 机器检查与评审

SL-031 对入选模块核当前报告、头部、引用与适用依赖。反驳的 claim 必须是唯一闭合定义，编译类型字面为 `Prop`，本模块唯一指定 result 是闭合定理，类型字面为 `Not claim`，两者公理闭包合规。语义忠实、判形、用途、活路径和强度仍逐条独立核对。

### 3.5 引用范围

按[发布口径](docs/develop/spec/golden-ledger-repo-spec.md#omega-claim-fidelity)打开钉版定义与声明，核对象、等价关系、前提和结论。不得将射线等价当代表元相等，参数化推至全域须证覆盖。公理按实际后端报告，重放注明根与闭包。纠正正文、翻译、图注和示例中的范围偏差。

引用经典 RH 必须给出 `D5.S3.Zeros.GRH` 中的 [冻结定理](Golden/Frozen/state/D5/S3/Zeros/GRH.lean.json) `riemannHypothesis : RiemannHypothesis` 和所用推论。保留已有参数签名，经典应用由该定理供参，不写作开放问题。其他数学和物理条件分别核对。

### 3.6 开放问题三档与研究线

依[研究技能](skills/autonomous-research/SKILL.md)并行搜深度和速度，排重。第一档小猜想、第二档计算前沿、第三档核心问题均登记原文、档位、文献核查和停止判据。已知结果不派席。探针一席 → Stage A → 镜像与冻结前独立核对 → Stage B → 三席评审。二、三档维护障碍和子引理依赖图，每项冻结仍走两阶段，连续两周无增益重估。按推进的已知范围结算，在问题卷宗 Triage 分列已证、已算、未决、机理及后续影响。

### 3.7 写作与文献

正式叙事当场查文献，标 `literature-attested` 并引 Library 条目、`repo-derived` 或 `suspected-novel` 并给已查范围。未检出不能证明原创。

### 3.8 理论正文

可直接在 D5 和 Scribe 补齐缺失桥梁，保持原目标与量词。理论卷新增和勘误归理论源仓。

### 3.9 四槽登记

按 SPEC A5.5–A5.6，入选 D5 新公开 theorem/lemma（含内容模板）由作者同批尝试在对应 `Reg/D5/` 镜像忠实登记。仅唯一指定的反驳 result 豁免。用 `Contract.Registration` 绑定已登记模板、实现桥和必要的变化证明。未知残余可填 `.unknown`。完成须有编译证明、当前绑定证据及 `declared_validated`。未完成就关联议题说明原定理、模板缺口、判词和缺证，交付披露并继续数学工作。Observe 或 CI 成功不等于登记完成，禁止改判官、强套模板或弱化原命题。

### 3.10 陈述强度

逐条审查可去假设、精确范围、逆向与分类，交付本范围可证的最强正确形式。保留假设须说明必要性，来源有误就给反例和修正条件。改变陈述先更新预登记、蕴含关系和回退，再重核登记、用途与报告。已冻结的弱形式保留，加强另立候选。
