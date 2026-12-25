<!-- chrono-instructions:begin -->
# trureturing 工作指南

manifest: `.chrono-harness/instructions/manifest.json`
catalog: `.chrono-harness/instructions/catalog.json`
host_context: `.chrono-harness/USAGE.md`

先读并使用 [formal-thinking-and-answer](skills/formal-thinking-and-answer/SKILL.md)。按任务核对证据，用普通语言回答，说明影响结论的前提和缺口。只读查询不启动构建。改仓先看 [§5.3 立项](#53-issue-留痕的判决节点)和 [§6.1 工作树](#61-reusable-collaborative-worktrees-and-merged-delivery)。

- 文件发现限本仓和明确授权的有界目录。按实际路径、链接目标和工作目录判断，禁止递归扫描文件系统根、用户主目录或其 Library，HOME 只许列第一层。用 `git worktree list` 定位树，工具先 `command -v`，技能用给定路径。目标缺失不得扩大搜索。空间用 `df -h .` 和有界 `du -sh`。
- [SPEC](docs/develop/spec/golden-ledger-repo-spec.md) 管规范，[项目地图](agents/CONTEXT.md) 管导航，[贡献指南](docs/CONTRIBUTING.md) 管操作。判定以实际生效的程序和当前输入为据。规则源由根 Chrono 统一管理，编辑方式见[宿主说明](.chrono-harness/USAGE.md)。


## 1. 权威与冻结

### 1.1 路径与职责

`AGENTS.md` 只作指向根 `CLAUDE.md` 的相对链接。所有别名在 `Meta/FILEMAP.toml` 按字面路径登记相对目标和类型，符合两套路径政策。目标限同仓同快照常规文件或完整非空的可发现文件目录。保存链接原始字节，禁止越界、绝对路径、链接链、环及涉及 `.git`、`.lake` 的链接。

### 1.2 形式化优先，形式化不改判官

数学真值限于 Lean 内核验证的声明、证明项及其公理闭包。拒绝 sorry、私设公理和未获准依赖。优先复用证明、补真实缺口。形式化交付限 D5、Blueprint、Reg 源码和内容模板及相应生成物。不得为通过检查或登记改工具、判官接口与实现、`.github/` 或其他准入面。判官阻塞另立或复用议题，给判词和读数，由负责方修复，继续其余数学工作。

理论正文、摄入、拆分、覆盖、结算和归档归[理论源仓 dev](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev)。消化只辅助追踪，能随手结算就结算，其他偏差简注，禁止用账目代替证明或为对齐账目阻塞形式化。纯消化由该仓 writer 和必需检查结案，仅公开既有私有声明由本仓检查消费者，两者免独立评审。新增或首冻 D5 仍须完整准入。

### 1.3 冻结成员

Closed 可未冻结。成员由 `Golden/Frozen/state/<module>.lean.json` 是否存在决定。SL-008 核当前状态、报告、pin 和声明，历史看 Git。依赖按 import 现算，重钉限目标模块。成员变化不推翻已证陈述。勘误按 SPEC A14 处理，核对受影响后继。依赖图深度按最长前置路径计，与变更治理的信任层级分开。


## 2. 证据与研究纪律

### 2.7 预登记与局部结算

预先固定预测、反例、成功标准、预算、截止与停止判据。无边际增益就换表述或方法。按[研究状态](D5/S3/ConceptDynamics/EscapeSpectrum/SpectrumCommitmentSettlement.lean)区分 `open`、`proved`、`refuted`、`statementRevised`、`invalid`。到期缺证的尝试按无效结算，原问题可仍未决，不能冒称已证或已驳。

### 2.9 读数与未知

按当前定义、量词、单位、运算顺序复算，查边界与独立反例。假设改变时列出仍成立和失效的结论。异常给实际读数、出处、排除项和未排除项。未验证说明对象和原因，前提未验标 `ASSUMED-UNVERIFIED`，推迟标 `deferred` 并关联议题，不可判或未决标 `open`。不得用语气、旧面板或模型共识代替测量。

### 2.10 只留成果

保留正式成果、必要数据、来源、许可和程序维护的裁决状态。实验程序、数据和报告只进[私有实验仓](https://github.com/the-omega-institute/trureturing-experiments)，主仓只留入口、必要许可和裁决状态。仓库、议题和 PR 不保存思考转录、操作日记、评审对话、命令流水、回执副本或其归档链接。文件只写现行结论和边界，修改日期和缘由放提交与 PR。来源版本和测量时间按需保留。

### 2.11 研究与应用

从目标倒推缺失的关系，找观测相同而答案不同的实例。区分存在、可辨识、可取得和可认证。检索支持和反驳路线的原始文献，核对版本、范围、量词、误差与成本。类比只启发路线，跨表示须证对应，共同最优须核联合实现。已有成果的实质应用写入相应 Scribe，列定义、参数对应、推导和适用范围。

### 2.12 模型与经验

可从显式假设建立模型。数学结论凭证明，物理主张给可观测后果、验证方法和证伪条件。区分定理、预测和实测，竞争理论用相同条件评价。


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


## 4. 依赖和生成物

### 4.3 依赖与唯一真源

按职责分开实现与数据。工具和测试归组件仓，宿主按 `Meta/` 与 `.config/mise/conf.d/` 的固定发行消费。D5 依赖钉版 Mathlib 与 OmegaMath，禁止新增到判官或 Reg 的反向边。Reg 依赖主包和判官接口。真实复用受 private 阻挡就原位公开，必要时提至共同依赖，保持语义、无环和冻结身份并验证消费者。不得复制或只包转发。叙事以类型化 Scribe 为源，引用 GID，`make emit` 生成投影，禁止手改生成件。

### 4.5 投影

仅当生产者及完整保留的输入受治理、可逐字节重建且输出无独立政策、历史或裁决权时才按投影处理。按真源独立变更单元分片，避免共享聚合写冲突。运行期投影不进 Git。规则、格式和使用方同批迁移，不留双读。

### 4.7 生产链、冻结与消化状态

`make deposit GID=… BASE=…` 按不可变基线和目标报告核模块及 Blueprint 镜像并写状态片。核实写入范围，PR 说明目标、变更、来源或无 atom、状态路径。覆盖由理论仓按已发布主仓版本办理。不得手改状态或以部分覆盖报全项。

### 4.8–4.9 容量与抽象

按 SL-003 和现役词表归址，压力确立才分桶或抽象，不建空壳。新增或修改的 Library Markdown 全文最多 3,000 行，含空行。


## 5. 协作与交付计划

### 5.2 工件产地与独立性披露

在议题和 PR 顶部列实际技能、生产者、实施和评审分工、模型族、串并行方式、通过/反对/弃权票数及分歧处置。区分亲验与转述，披露缺席和回退。写创建会话 ID 及恢复命令（`codex resume <id>` 或 `claude --resume <id>`），接手追加，不覆盖。协调结论归议题或 PR。

### 5.3 issue 留痕的判决节点

所有最终合入 dev 的变更，实施前先认领并补齐 GitHub 议题。写问题、范围、使用方、方案、可核验的验收框和前后 ASCII 关系图，最终 PR 引用。纠正错读、确定根因和处置、触及不可逆面及结案时更新实际结论。

复杂研发按以下顺序执行。

1. 复现实例，对齐目标、预期、实测、约束和非目标。从最终采用与验收倒推交付、测试、实现和设计的前提。
2. 父议题给完整路线图，为可独立验收的工作建原生子议题，另标真实阻塞关系。分析现有架构，比较方案，画职责、接口、数据流和失败去向，明确兼容、安全、性能、迁移与回退。
3. 每个子议题和每个 `- [ ]` 写负责的外部专业技能、执行者、输入、预期和证据位置，逐项实际使用。缺失则标未验证。可由同工作区 Heca 专家或 sshx runner 并行处理独立任务。
4. 按影响在本地覆盖完整功能、故障和恢复，按可比输入、机器、缓存测性能。若固定上游违反既有契约，带最小复现直接到负责仓修复，经验证和发布回宿主复验。缺权限则两仓关联跟踪。形式化遵守 §1.2。
5. 核实每项证据才勾选。验收齐全的子议题自动按已完成关闭并回读。交付项按 §6.1 核合并及首次推送，全部范围完成后自动关闭父议题。未验项保持开放，写缺口及下一步。

### 5.9 自主实施与独立复核

按机器判词推进，不可判就标未决。已授权且可逆的工作主动完成。基础设施阻塞先做最小修复，保留检测，根因另处理。只在真实负责方已接手推进或归属唯一时交接。无能力或权限只暂停相关工作。查既有失败，带耗尽状态的终局工单关闭后另开。

实施者不得自任独立评审。架构、质量和测试三席独立核对同一候选，提交结论前不读同轮其他席。可用时引入异模型，同族如实披露。修完阻断项再复核。独立完成审计按适用流程执行，§1.2 例外优先。

### 5.11 sshx 与研究服务

研究启动、缺口或停滞时，按需用 GPT Pro 查文献、反例和替代路线。Nyx 只作推理，统一走 `trureturing-nyx-broker ask` 或 sshx broker runner，禁直接或间接调用 `nyxid oracle`。brief 含 `https://github.com/the-omega-institute/trureturing` 和「深入思考与推理, 如数学推理按照正式定义定理证明推理」，先核公开可达性，不披露受限材料。验证、实施、探针须由能在目标树执行的载体承担。sshx 默认不用 isolated-token-subagent，不用子代理冒充缺席。失败换可用路径继续目标。Codex 提示用文件 stdin。在飞期间只用固定快照或交还后重新核摘要。


## 6. 工作树与合并

### 6.1 Reusable collaborative worktrees and MERGED delivery

- 只读与议题操作复用主检出或合适的已有树，固定修订用 `git show`。改仓、暂存、写入式验证只用主克隆登记的 linked worktree。先核归属、分支、基线、并发和改动，再复用兼容树。不得另克隆本仓或切换共享树来读文件。
- 需隔离才从干净主检出按[贡献指南](docs/CONTRIBUTING.md#your-first-change)用 `make worktree`，路径在主检出同级，禁临时目录。启用自动清理须用远端当前 dev、未用路径，核创建回执。集成用[受管入口](.chrono-harness/USAGE.md)。未启用时按 SPEC A20 处理。可跨任务复用的干净树须 HEAD 年龄严格超过 4 小时或 stale 标记匹配当前 OID。超过 6 小时转维护评估，年龄只取 HEAD 提交者时间，年龄本身不授权删除。空间不足停止新建，通知维护、安全回收后复测，不得自行绕过低磁盘门。
- 每个可恢复单元、长检查及交接前用 `make worktree-checkpoint MESSAGE=FILE`，未完成标 WIP，禁空提交。源码和生成物齐备后用 `make worktree-publish HEAD=… COMMIT=…`，核远端 SHA。按[分支和正文约定](docs/CONTRIBUTING.md#branch-pr-and-issue-format)向 dev 提 PR。核必需检查、MERGED、合入 SHA 与树、首次 dev push 及适用检查。main 仅用于发布。
- 已确定连续任务时，前项交付验收后从最新 dev 在同树切新分支。否则及时 `make worktree-stale` 并回读标记。按 A20 保护身份、租约、锁、未完成操作、脏树、独有提交和须保全的忽略文件。用 `make worktree-pending` 查本会话提醒，不动他人树。

### 6.1.1 本机 Git 性能

按机器、克隆和工作树核对 Git 客户端、索引、fsmonitor 能力和服务状态，不跨机复制。预热后实测耗时并对照完整扫描核对增删改名。

### 6.2–6.4 分层交付

一层一 PR，独立可验。按近期合入规模说明超出 p75 时不可拆原因。合前核 `git merge-tree` 和已退役路径交集，避免复活删除项。先约束新增，再迁移存量。基线债务只缩不换，触及须严格减少，清零同门自动覆盖全树，删除收缩机制也须失败。


## 7. 工程规则的执行边界

### 7.1–7.4 可信范围

同一套准入适用于所有提交者。先定义处理规则再引实例。默认用本仓 Verus 验证工程判断，用登记的程序核对实际输入、行为和结果。语义忠实、方案取舍、独立性及未接入条件由评审核实。新公理、X_Assumptions、Hearts.lean、论文签发、元层自改和不可逆操作须有对应授权。

### 7.5 base 判官永久禁令与 SL-030 边界

只运行受审候选。禁止为判候选检出、恢复、编译或执行基线及其他修订的判官、脚本和回退路径。仅可读取固定基线数据。SL-030 只覆盖选定判官面及可识别操作，不能证明所有间接路径安全。SL-029 对合法混面变更只告警，继续所有适用验证。登记错误、缺证和其他阻断照常失败。

### 7.6–7.13 准入与恢复

按 SPEC A22 解读原始检查。0 成功，1 违规，2 输入或基础设施失败，3 仅为 SL-022 标注，其余义务全部通过才能归为成功。禁止启用 strict 或要求仅因 dev 前移追平。不得绕过真红或降级检测。两轮同症状先重查根因、成本和目标，第三次非数学缺陷重做即停。按信任层、受影响后继去重评估验证成本，保守扩展。自审、告警和事后检测均不能证明准入独立。

### 7.14 因果撤回

dev 必需检查由绿转红，先核最后绿与首红的运行、第一父、实际输入和判词。固定其他输入，证明移除该合并增量能消除同一失败。仅在已有权限内对该合并做精确逆向撤回，可按以下四条件例外处理自身 CI 等待及管理合并。

1. 只恢复可逆面，不触冻结、atom 或内容。
2. PR 引失败原文和已归因合并 SHA。
3. 合后首次 dev push 全部必需检查实际运行并核结论。
4. 仍红就继续定位，禁止二次绕过。

证据不足不得猜撤。修复另提正常 PR，例外不授权任何前向改动或权限扩张。


## 8. 工具与 CI

### 8.1 命令和组件

在根目录用 `make help` 查现役入口，有目标就用目标。仓内 Python 脚本、构建和检查要求 3.12+。先用 `python3 -c 'import sys,tomllib; assert sys.version_info >= (3,12); print(sys.executable,sys.version)'` 核实，必要时将合规解释器目录前置于本次 PATH，子进程继承。

用对应 `Meta/<组件>/mise.toml` 解析固定发行，校验失败即停。编译判官运行时传 `--host-root` 和工作树绝对路径。

| 组件 | 用途与边界 |
| --- | --- |
| [bindonly-probe](Meta/bindonly-probe/mise.toml) | 准备接口后对无证明的 theorem 文件运行 `bindonly-probe`。3 已闭合，0 未闭合或超时，2 查 reason。 |
| [lean-oom-guard](Meta/lean-oom-guard/mise.toml) | 用 `oom-guard` 顺序构建高内存模块，遇错停止。 |
| [agent-scripts](Meta/agent-scripts/mise.toml) | 设 `TRURETURING_AGENT_HOST_ROOT` 与 `TRURETURING_AGENT_SCRIPTS_ROOT`，先跑 `standing-check.py --selftest`。 |
| [operator-transfer](Meta/operator-transfer/mise.toml) | 仅在授权机器间 push/pull 单文件，目标会覆盖，重传前核 SHA-256。 |
| [research-seat-attempt](Meta/research-seat-attempt/mise.toml) | 唯一 flight 前缀，独占树。用 `dispatch-lane-seat` 派发，按 attempt 和完成哨兵取证。 |

### 8.2 范围与早反馈

先看 `make gate-plan BASE=…`，按影响用 `make check-fast`、定向测试、`make gate BASE=…`。本地验证和远端 CI 可并行。Chrono 安装用 `mise run harness-setup`，验证用 `mise run harness-rust` 和受管集成树的 `mise run harness-check`。

### 8.3 worktree 与 Lean 缓存入口

文档、指令、技能无需 Lean 构建或预热。需要时用 `make formalization-setup` 和 `make lean LEAN_TARGETS=…`，目标为非空点分模块列表，按需冷构建。报告先 `make lean-report-prepare LEAN_TARGETS=…` 再同目标 `make lean-report-scoped LEAN_TARGETS=…`。只有明确整库要求或定向无法覆盖的集成义务才可全量，先说明理由，每条入口显式传 `FULL_BUILD=1`，含主树 warm-donor 和关联树 lean-cache-ensure。不得因缓存失效自动扩大。

### 8.4–8.6 宿主作业

异常核原始日志和首个诊断，长任务用宿主后台作业，保存句柄。禁无等待的后台进程、按命令模式批量终止或处理归属不明的作业。每次反思运行 `mise --quiet exec http:trureturing-transcript-selfaudit -- trureturing-transcript-selfaudit`，核长任务、裸后台和重复等待。仅在授权转录上自审，不保存副本，不作为 CI 证明。

### 8.7 等待与交接

交接缺记录用 `Meta/operator-completion`。push 用 `gh run list --event push --branch dev --commit <SHA>` 定位，单次 `gh run watch <id> --interval 300 --exit-status` 收取对应运行。

### 8.11 PR

`make pr HEAD=… MESSAGE=…` 默认自动合并，未完成评审时显式 `AUTO_MERGE=0` 或 `DRAFT=1`。非草稿已等待必需检查。有同头作业就续接，否则仅用一个 `make pr-watch PR=… HEAD_SHA=…`。禁止并发查询或另启 watcher 等这组检查。核实 PR_WATCH_RESULT、事件、head、检查 ID、run 和 attempt。Make 失败可折叠为 2，缺终态不得报绿。

### 8.12 CI 分类与实证

已验证的外部交互契约未经明确授权不得直接或间接改变。CI 最小修复仅恢复既有行为，可直提 dev，仍验必需检查、回归与真实触发。功能新增和重构须在同等保护的 integration 分支分别连续稳定至少 4 和 8 个真实 PR，每项正常合入且首次 push 通过。实际覆盖过滤、路由、成功、失败、权限、工件、缓存和可比性能。无等待时长或追平要求。

保留源分支与集成跟踪 Draft。从固定 dev 基线逐层安装，再逐个镜像原 PR 净改动，首项合入分析 push 后再并行。记录候选、实际入口与复用工作流修订、运行及覆盖。行为变化或证据失效仅补受影响部分，整组失效才重计。达标后只把已验证净变更经单一交付 PR 合入 dev，核首推后收尾。

### 8.13–8.14 工作流与判官

禁止新增直接或间接断言 workflow 文本的测试。判官逻辑按层集成，每层用同基线专用触发 PR 实证应拦和应放，探针验后关闭不合。

### 8.15–8.16 内容交付与选工

核实 dev 因判官、工作流或准入面失败且本线自身未红，PR 引具名判词。Lean、SL-008 和覆盖失败自行修复。仅新增 D5、Blueprint 及冻结状态的纯内容线才可改投 `integration-theory-<date>`，不减检查，恢复即整体回流。

`Meta/ci-units.json` 管单元选工，detect 初选，source 核 Omega 影响后更新命中与绑定。required 核作业、收据和独立 Rust 验证。FILEMAP 管路径归属。缺登记就修登记。


## 9. 验证

先确认验收对象。类型、解析、状态和判定逻辑先写边界、失败和成功用例，观察预期失败。纯转发只核输入、退出和安全重跑。引用由消费者验证存在及一致性，不能只验格式。变更路径选择覆盖命中和未命中。变异记录位置、具名失败、编译错误、退出码、还原结果及事先预测的失败数量和名称，解释差异。

判词只依确定输入，时间用注入时钟。超时只防卡死，性能实验单列。适用时核真实成功 TRX，[完整解决方案测试](docs/CONTRIBUTING.md#test-the-full-managed-solution)按组件说明。可全量读索引，禁止以全量重算掩盖增量依赖漏项。


## 10. 容量和缓存

并发按各维静态上限扣保留量后除以单任务需求，向下取整再取最小值。区分容量派生、无环关系推导及显式政策例外，例外列负责人、案号、范围、读数和退出条件。禁止按瞬时负载、可用内存或排队时长调默认容量。

缓存键覆盖影响复用值及接受条件的输入。数据产物不得以程序字节或哈希作为复用条件。分别量缓存命中和下游实际重编。编译与报告独立发布，按 [SPEC A22](docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow) 核工具链、Lake trace、用途输入与报告格式。命中不证明检查通过。


## 基础指令

以下是按上游 ID 编写的本仓摘要。完整原文见 `mise exec -- chrono-instructions publish-rules --locale zh-CN`。[来源说明](docs/licenses/methodology-attribution.zh-CN.md)和 [Apache-2.0 许可](docs/licenses/trureturing-Apache-2.0.txt)随仓分发。

运行 `mise exec -- chrono-instructions generate --host-root .` 生成根指南，不要手改。

<!-- 默认指令含修改、泛化和翻译的派生文本。原作 Copyright 2026 The Omega Institute；Apache-2.0。随分发提供的许可与来源说明是可选阅读资料，不是执行政策。 -->

- `goal.deliverable` 确认需求、使用方、交付终点和证据链。新增须有实际缺口，退役须证需求消失或已完成替代迁移。

- `action.autonomy` 在授权与预算内自主修复、验证和交付。不扩权，不因局部受阻停掉独立工作。新增上游功能须有明确授权。

- `communication.plain-language` 先说结论，用具体例子说明条件、取舍和未知。复杂关系配 ASCII 图。

- `candidate.isolation` 主检出留在登记远端默认分支。开工收尾核远端 HEAD，干净、空闲、分支可用才切回并快进，回读分支与提交。遇分叉、改动或独有工作保留现场，禁强切、重置、自动暂存或重写任务树。

- `candidate.cross-repository` 确认仓库与物理路径。缺克隆只在发起仓同级取得，走目标仓受管入口，一任务一新树。核归属、回执、占用与回收状态。

- `reuse.search` 先查本仓、固定依赖和允许的外部来源，含私有实现与失败结论。精确命中直接用。

- `dependency.upgrade` 核来源、版本、摘要、锁文件、兼容与单组件回退。优先安全修复，自动合并限明确准许且整组兼容、检查成功的候选。

- `registry.explicit` 显式登记所有者、输入、依赖、消费者、成本及操作。禁止按路径习惯或扫描结果猜选工，漏项须报错。

- `evidence.failure` 先核预期、实收输入、原始失败、退出状态和日志，沿调用追因。静默、低负载或超时不能证明卡死。

- `recovery.bounded` 重试写操作前核原请求、服务端结果和幂等保证。状态未知保留句柄，禁重复写入。复发查根因，修复后复验。

- `cost.measure` 变更范围与预算须附采集方法、窗口、单位及可比读数。不得为省成本降低验收标准。

- `owner.canonical` 定义、状态和操作各有唯一负责方，产品共性与宿主政策分开。

- `core.small-projects` 独立构建的项目独立测试，不建空工程或递归测试项目。

- `method.development-languages` Chrono 工程默认 Rust 与 sh。Rust 生产判断写明确后置条件，严格 Verus 验实际实现。外部操作界定信任边界，绑定摘要并作行为验证。项目数学及现有工具遵循各自语言。

- `method.host-tools` 只补已证实缺口，不为假想需求加框架、依赖或全局配置。

- `method.entry` 每项操作保留一个登记入口，明确前提、参数、输出和退出语义。

- `judge.register` 事前登记可判条件、输入和执行方法，使用指定判官，偏离须失败。

- `policy.evolution` 变更或绕过防回退约束、测试反例、选工汇总和分支保护须用户明确授权。先修实现，禁止借修复削弱保证。

- `policy.mixed-warning` 政策与产品同改须显式警告，分别说明影响和验证成本，完成全部适用检查。

- `delta.selection` 按前后两端登记计算受影响闭包，含删除、改名和依赖边变化。

- `delta.candidate-judge` 固定输入身份，按 §7.5 执行，禁读漂移的 latest 作判据。

- `delta.local-ci` 本地和 CI 走相同登记命令。仅在输入、范围、工具链、政策、环境一致且确定时才可等同。

- `test.behavior` 测行为和边界，先确定独立预期，按需用变异证实检测有效。

- `test.external-commands` 单元测试在命令边界模拟外部程序，核参数、输入输出、失败和超时。真实生成、构建、交付走生产入口。

- `test.same-language` 测试、断言和驱动与各自实现同语言，外部接口夹具单独登记。

- `evidence.program-state` 状态由实际运行的程序产生。禁止手填通过或以包装层成功冒领结果。

- `job.wait` 每项作业只用一个原生通知或阻塞等待。核原始输出、身份及退出码，收齐子孙任务再结束。禁短轮询或重复查询。

- `collaboration.github-agent-identity` 会话首次回复显示离线取得的公开机器名一次。GitHub 正文末尾由 chrono-instructions event-format 生成唯一 v6 事件，沿用原生 session 和任务 UUID，每次动作新 event。自报不授权，受保护身份按[签名流程](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/README.md#github-工作事件)验证 v5。

- `collaboration.github-contribution` 接手立即留言分工，按 §5.2–5.3 更新、验收和结案。只链接必要证据，不贴整段日志。

- `candidate.landing` PR 核固定合并提交的双父，首父作基线、次父为事件 head。push 核 before 到 after。实树变化补验影响面。

- `artifact.results` 按 §2.10 留有用成果和保留条件，编译二进制不得入 Git。

- `artifact.cleanup` 核归属、占用、保存和使用期限后及时收回可重建产物，保留未验失败原件。
<!-- chrono-instructions:end -->
