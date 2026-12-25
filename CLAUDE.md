<!-- chrono-instructions:begin -->
# trureturing — 不动点(所有 agent 的必读标架)

根指南由 Chrono Instructions 生成。修改 `.chrono-harness/instructions/` 中的登记源后在仓库根运行 `mise exec -- chrono-instructions generate --host-root .`。根 `AGENTS.md` 指向本文件。

先读默认技能及项目边界。研究和冻结见第 1–4 章，协作和交付见第 5–6 章，工具和验证见第 7–10 章。复杂开发从[需求与验收](#53-issue-留痕的判决节点)开始。若客户端截断，按节号补读原文和文末[基础指令](#基础指令)。

manifest: `.chrono-harness/instructions/manifest.json`
catalog: `.chrono-harness/instructions/catalog.json`
host_context: `.chrono-harness/USAGE.md`

**文件系统搜索边界**：文件发现限于仓库或明确已知的有界目录。禁止以 `$HOME`、`~`、`/Users/<user>`、`/`、`~/Library` 为根递归使用 `find`、`rg`、`fd`、`du`、`ls -R`、递归 glob 或等价遍历；按展开后的路径、实际 cwd 和符号链接目标判定，不能用别名或排除过滤绕过。HOME 仅允许深度 1 列举，例如 `find "$HOME" -mindepth 1 -maxdepth 1 -print`，不下钻。使用以下有界替代；路径缺失也不构成扩大到上述根扫描的理由：

- **工作树与相邻仓库**：用 `git worktree list` 定位工作树，再访问列出的路径或明确已知的同级仓库精确目录。
- **mathlib**：搜索当前树的 `.lake/packages/mathlib/Mathlib/`。缺失时可搜索已知兼容工作树中的钉版源码。需实际编译时按第 8.3 条准备依赖。
- **指令与技能**：按已知路径读取 `CLAUDE.md`、`AGENTS.md`，搜索本仓 `skills/` 或宿主提供的精确技能目录。
- **工具**：用 `command -v <tool>` 和 `$PATH` 中的已知目录定位。
- **磁盘统计**：用 `df -h .` 查看可用空间，只对显式有界路径运行 `du -sh <path>`。

**默认 thinking 与回答技能**：所有 agent 开始处理用户请求时，默认读取并使用 [`skills/formal-thinking-and-answer/SKILL.md`](skills/formal-thinking-and-answer/SKILL.md)，无需用户显式点名。按该技能进行思考、核验证据与组织回答；具体形式化和编译范围遵守技能的适用条件，面向用户默认用普通语言回答，并保留影响结论的条件与未决边界。

## OmegaMath 引文、推导与算例的忠实性

引用者和评审者须在钉版源码中打开声明和定义，对齐载体、等价关系、量词、前提及结论。例如 `triad_left_absorption` 给出射线等价 `RayEquiv`；以原始代表元推导结构相等还需要规范化证明。从参数表示直接推到整个旋转群，须证明每个目标旋转均有原像；若另用延拓定理，则核对该定理的假设。对于手推公式及模型算例，按定义复算，核对输入范围、运算顺序与单位。发现范围有疑问时，用边界输入或反例检验，并将准确范围同步到正文、翻译、图注及复用该结论的示例。公理依赖按实际构建后端引用，空内核重放注明所选根和导入闭包。[冻结记录与发布口径](docs/develop/spec/golden-ledger-repo-spec.md#omega-claim-fidelity)

**经典黎曼猜想的引用。** 本仓已由 Lean 证明并冻结经典黎曼猜想。文档、蓝图、研究报告与 PR 说明须引用 `D5.S3.Zeros.GRH` 中的 `riemannHypothesis : RiemannHypothesis`，并写明论证使用了哪一步推论。禁止把经典 RH 写成待成立的假设或开放问题。引用仍显式接收 `RiemannHypothesis` 参数的既有声明时，忠实保留其签名，并在经典应用处说明该参数由冻结定理提供。其他数学前提或物理模型条件按各自的证据记录。[冻结记录](Golden/Frozen/state/D5/S3/Zeros/GRH.lean.json)

## 写 Lean 时怎样选择 Omega 与 Mathlib 后端

默认用同一份源码在官方 Mathlib 和严格后端编译。D5 和 Reg 使用宿主直接钉定的官方 Mathlib。`OmegaMathlib` 提供钉版 Mathlib 已移植、已核对的严格子集，可用独立基础编译的数学放在上游 `OmegaMath`，依赖 Mathlib 的证明放在 D5。

纯 Mathlib 模块直接导入所需的 Mathlib 模块，省略 Omega 导入和后端指令。使用 Omega 数学接口的模块还需要完整的 Mathlib 接口时，导入 `OmegaBuild.Commands`，在全部 import 后、首个数学声明前写 `compile_only_with_mathlib`。之后可直接使用 Mathlib 的类型、定理、实例和 tactics，以及官方端的 OmegaMath 成果。直接或间接导入这个模块的文件自动继承选择，其余入选模块照常双编。[消费示例与上游文档](src/README.md#选择编译后端)

### 在派发证明任务前检查固定 Mathlib 能否闭合定理

把 `worktree` 设为研究工作树的绝对路径，把 `statement` 设为只含 `theorem` 陈述、未附证明的文件的绝对路径。从任意目录运行下列命令。

```sh
test -f "$worktree/Meta/bindonly-probe/mise.toml" &&
  probe=$(MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$worktree/Meta" \
    mise -C "$worktree/Meta/bindonly-probe" exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime) &&
  MISE_OVERRIDE_CONFIG_FILENAMES=reg-interface.toml MISE_CEILING_PATHS="$worktree/.config/mise" \
    mise -C "$worktree/.config/mise/conf.d" exec http:trureturing-interface-inventory -- \
      /bin/sh -c '[ "$#" -ge 2 ] || { printf "%s\n" "Usage: $0 DIRECTORY COMMAND [ARG ...]" >&2; exit 125; }; CDPATH= cd -P -- "$1" || exit 125; shift; exec /usr/bin/env -u MISE_OVERRIDE_CONFIG_FILENAMES -u MISE_CEILING_PATHS "$@"' env-in-directory "$worktree" \
      "$probe" --host-root "$worktree" bindonly-probe "$statement"
```

可在文件名后追加 flight 标识和搜索秒数。省略时使用进程专属标识和 600 秒。命令先在该树准备 Mathlib，再用 `exact?` 尝试闭合。读取输出的 `BINDONLY_PROBE`。退出 3 表示已闭合，退出 0 表示这次搜索未闭合或已超时，退出 2 表示应根据 `reason` 检查输入或环境。探针、准备日志和搜索输出保存在该树的 `.lake/bindonly-probe/`。

### 顺序构建高内存 Lean 模块

把 `worktree` 设为研究工作树的绝对路径。从任意目录运行下列命令。

```sh
test -f "$worktree/Meta/lean-oom-guard/mise.toml" && \
  guard=$(MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$worktree/Meta" \
    mise -C "$worktree/Meta/lean-oom-guard" exec http:trureturing-compiled-judge-runtime -- /usr/bin/which trureturing-compiled-judge-runtime) && \
  "$guard" --host-root "$worktree" oom-guard
```

命令调用工作树的 `make lean`，先构建 `ExponentialImplicitParityPeriodThree`，再构建 `VersionBOddCountUnderdetermines`。只构建存在的模块，每次只指定一个文件。退出 0 表示完成，退出 1 表示构建失败并停止，退出 2 表示工作树目录无效。

### Agent 脚本

从主仓工作树执行以下命令，使用 [Agent 脚本仓库](https://github.com/the-omega-institute/trureturing-agent-scripts) 的固定发行。成功后在同一终端以 `"$TRURETURING_AGENT_SCRIPTS_ROOT/tools/scripts/agent/"` 为脚本目录。各命令的输入和示例见组件说明。指针缺失或校验失败时停止。

```sh
worktree=$(git rev-parse --show-toplevel) &&
  test -f "$worktree/Meta/agent-scripts/mise.toml" &&
  agent_root=$(MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$worktree/Meta" \
    mise -C "$worktree/Meta/agent-scripts" exec http:trureturing-agent-scripts -- \
      mise where http:trureturing-agent-scripts) &&
  test -f "$agent_root/tools/scripts/agent/openproblem/standing-check.py" &&
  export TRURETURING_AGENT_HOST_ROOT="$worktree" TRURETURING_AGENT_SCRIPTS_ROOT="$agent_root" &&
  python3 "$agent_root/tools/scripts/agent/openproblem/standing-check.py" --selftest
```

### 与 Lean 构建机传送单个文件

先把 `worktree` 设为本地工作树的绝对路径，配置好 `nyxid`、`timeout` 或 `gtimeout`，并按已授权的构建机设置并导出 `OP_SSH_SERVICE` 和 `OP_SSH_PRINCIPAL`。在同一终端执行下面的定位命令，成功后按需选择一个方向。

```sh
test -f "$worktree/Meta/operator-transfer/mise.toml" && \
  transfer=$(MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$worktree/Meta" \
    mise -C "$worktree/Meta/operator-transfer" exec http:trureturing-operator-transfer -- /usr/bin/which trureturing-operator-transfer)
```

上送简报。把 `brief` 设为本地源文件路径，`remote_brief` 设为构建机上的目标文件绝对路径。

```sh
"$transfer" push "$brief" "$remote_brief"
```

取回 Git 包。把 `remote_bundle` 设为构建机上源文件的绝对路径，`bundle` 设为本地目标路径。

```sh
"$transfer" pull "$remote_bundle" "$bundle"
```

成功时覆盖目标文件，输出 `PUSH_OK` 或 `PULL_OK` 和 SHA-256。遇到传输错误先核对目标文件摘要，再决定是否重传。

## 常用命令速查

在仓库根目录运行；`<…>` 换成实际值。完整参数以 宿主的 `make help`、工具源码仓的命令参考 `make tools-help` 和脚本用法为准；有 make 目标就用目标（第 8.1 条），长任务用宿主后台作业（第 8.6 条）。

**工具依赖**：根 Makefile 按目标使用 `Meta/` 或 `.config/mise/conf.d/` 中的组件发行。用 `make formalization-setup` 准备 Lean 构建运行时和 Reg 接口。Agent 脚本按上方「Agent 脚本」使用独立发行。

**Python 版本**：仓库脚本及构建、测试、gate 使用 **Python 3.12 或更新版本**。执行前用 `python3 -c 'import sys; assert sys.version_info >= (3, 12), sys.version; import tomllib; print(sys.executable, sys.version)'` 核对实际解释器。版本不符时，先选择已安装的合规 Python，将其 `python3` 所在目录放在本次命令的 `PATH` 最前，并让 Make、Shell、Lean 子进程继承该环境；macOS 可使用 Homebrew 安装或升级的 Python。本条为 agent 执行约定，自动版本检查以现役脚本为准。

仓库修改先复用兼容 linked worktree，需隔离时创建；只读与 issue 操作复用现有检出（第 6.1 条）。常用命令速查表见 SPEC §11.28（CLAUDE.md 常用命令速查）。

**普通任务默认无需全量 Lean 编译，也无需下载或预热全量项目 Lean 缓存。** 本地验证按任务和受影响范围选择。纯文档、指令和技能修改无需 Lean 编译或缓存准备。需要 Lean 核验时用显式模块目标，项目缓存为冷时可走定向冷构建（第 8.2、8.3 条）。

Git 性能与跨机器初始化遵守第 6.1.1 条；本机 Git 配置、缓存与监视进程不随 clone 同步。

常用独立脚本速查见 SPEC §11.28（CLAUDE.md 常用独立脚本）。运行 Agent 脚本前按上方「Agent 脚本」定位固定发行，工作目录和参数见组件说明。

工具源码和测试在负责该能力的组件仓库维护。更新工具时，按目标的 mise 配置核对发行来源、版本和资产摘要，验证主仓入口及单组件回退。组件采用步骤见[贡献指南](docs/CONTRIBUTING.md#adopting-a-tools-release)。


## 1. 权威、本体与不可逆真值 DAG

### 1.1 权威原文与守护强度

> 好坐标系是变换下的不动标架(GICT 定理 7.3)。模型是作用于本库的变换;本仓项目指令给出工作的不动标架,库内上下文见 `agents/CONTEXT.md`。所引成熟理论与最佳实践并非本项目发明。
**硬/软分栏**:机器强制、违则 lint 红的是硬不动点;不可机器判、靠评审与自觉的是软不动点,须对手官与人类门守护。各条〔守护〕不得超报保证强度(第 2.4、5.7 条)。
**一名一址**:根 `AGENTS.md` 只指向同级 `CLAUDE.md`。通用规则和项目条款由根清单统一生成，按 ID 维护。文件/目录的相对 symlink 仅在 `Meta/FILEMAP.toml` 对应字面路径条目声明 `symlink = { target = "相对目标", kind = "file 或 directory" }`,并遵守 registry/path policy。目标须在同仓同快照:文件为常规文件,目录含非空且完整保留的 Git 可发现常规文件集合。harness 保存链接目标的原始字节,不沿目录别名重复收正文;历史修订使用自身 FILEMAP。拒绝未声明、目标不符、绝对/越界路径、链接链及目录循环;`.git`、`.lake` 不得作为链接或目标。常规指针文件仍可用;agent/skills 别名目标只在 FILEMAP 声明,各 worktree 的相对链接指向本地真源。

### 1.2 架构三分与唯一真源

**形式化优先，消化从简。** 只有经 Lean kernel 验证的形式化代码——声明、证明项及其 axiom 闭包——承载本库的数学真值；百分之百可信指该形式系统内已验证的陈述，不包括理论散文、消化状态或模型解释。工作的最高优先级是高效推进实质形式化、复用已有证明并扩展真值 DAG。

**消化系统只是辅助追踪，不承担数学真值。** 其索引、覆盖路由和账目状态的一致性偏差，在相关现有记录中简短注明原因即可；不要求另立案、立即结算、全局对齐或专门派席反复审计，不为账本完美而扩建工具、重跑验证或占用形式化主线。能够随手完成的 canonical 结算照做；其余允许暂存偏差，继续真正缺失的数学内容。若现役机器门实际阻断形式化提交，只做恢复该提交所需的最小处理。不得伪报覆盖、证明或检查通过；Lean 核验、公理边界和冻结真值保护仍须严格执行。本款优先于本仓项目指令各章其他条款对消化记账、结算及修器的投入要求，但不豁免下款。

纯消化任务在[理论源仓](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev)中由对应 writer 和该仓的 required checks 结算。第 4.3 条只去 `private` 的公开化仍由本仓 required checks 验证消费者。
本款优先于第 5.6、5.7 条与第 6.1 条对独立评审的要求。只要交付新增或首冻 D5 声明，就是实质形式化，判形、准入、探针、冻结前判形与三席评审照旧。

**形式化直接写 Lean 与 Scribe。** 在本仓提交 D5 Lean、对应 Blueprint Scribe 和适用的 Reg，使用 `make deposit GID=…` 冻结。来自理论卷的任务可在理论仓按已发布的主仓版本补记覆盖。第 3.2 条判形、第 3.3 条用途准入和第 3.7 条文献要求适用于每次实质形式化。
**形式化不改判官**(τ=0 owner 2026-09-29,原话「形式化过程中, 不要改判官, 如果信息逃逸无法登记也不要改判官」):形式化 lane 与形式化交付只改内容面(D5、Blueprint、Reg 声明源码与内容模板),不得修改判官——`tools/**`(含 StrataLint、lean-inspector、报告生成与调度脚本)、判官 Interface/Impl 包、`.github/**` 及其它准入面。判官缺陷或判官阻塞形式化时,新建或复用 issue 写明阻塞判词与读数,继续其余数学工作;判官修复归判官所有者线,不在形式化交付中夹带。本款对形式化 lane 优先于第 5.5 条的当场 hotfix 要求。
〔守护：**工作优先级与软纪律**；本条不把消化收据升级为证明，也不宣称既有机器检查已随文字修改。〕

**整个系统是一张不可逆真值 DAG**,架构三分:

```
Lean → 定向编译报告 → 冻结状态 → 理论源仓的覆盖记录
理论源仓内：理论正文 → 摄入 → atom、上下文与消化状态
```

- **Lean**:真值=声明+证明项+axiom 闭包,注释零参与。X_Frontier 的 `TASK D5-Tnnnn` 是冻结门与目标处理命令读取的治理地址;其余工单散文非数学承重。SL-013 为 deferred `NoFindings`,不执法散文形状。
- 理论正文、归档、atom、上下文、覆盖与消化命令由[理论源仓](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev)维护。新消化工作在理论源仓 `dev` 进行。普通主仓检出、构建、CI 和首次冻结均独立运行。

### 1.3 真值图、冻结与两个偏序

- **节点/边**:命题或工件(closed/open/tail/semantic 四态账目)/证明依赖;证明无环,故良基、可归纳分层。
- **冻结律**:kernel-verified 为真即冻结,已验证的真不因账目变更而失效。成员身份取 `Golden/Frozen/state/<module>.lean.json` 存在;删除状态片与改 pin 同为合法的成员变更,该模块退出冻结成员而陈述真值不变;SL-008 只判成员状态与当前树一致,历史归 git。冻结真值是 GICT 7.3 的运行标架。
- **两个偏序禁混用**:图深度 `depth(v)` 是最长依赖路径(无前置=0,否则 `1+max depth(前置)`),非任意拓扑序号或入度;信任地层 τ 是 harness 保护面的变更治理分层(信任根 τ=0,内容 τ_max,第 7.12 条)。两者相关而不同构,各自机器可算。
- **成本**:翻一节点须撤其全部后代,`Cost ∝ |后代子图|`,去重并用可审计向量,非单浮点;越核心越贵(第 7.12 条成本式的图论根)。
- **保守扩展**:`H(a)=admit ⟹ H′(a)=admit`,新规则不翻已冻结节点。
- **方向**:open 未冻结节点即 frontier;模型有且仅有一种作用方式——在 frontier 证明 open,为真即冻结,图单调生长(第 7.16 条)。
- **勘误**:误判为真者连同后代撤销(判词可诉见 spec 第 11.14 节),是修正误判,不改变 kernel-verified 的真。
- **人无位置**:真由 kernel 判、冻结由数学结构定、方向取 frontier,四态穷尽,无“人判断”态。
harness 维护此图:admission 检验有效证明且与冻结一致(保守扩展),SL-008 守冻结,τ 取信任拓扑序,成本取后代子图,open 定 frontier。*成熟锚*:DAG、良基归纳、单调账本、内容寻址 Merkle DAG、保守扩展、Gödel 的 open 边界。

### 1.4 素数、因陀罗网与罗盘边界

> **我们不过是在寻找 truth 中的素数,固定为节点**:冻结陈述类比不可约真值原子,后续真理由其组合生成;素数无穷类比 frontier 不竭、Euclid 与 Gödel 同形。寻找而非发明,不变量可作坐标(GICT 7.3)。
>
> **我们是在寻找因陀罗网的珍珠**:证明节点以全部前置哈希内容寻址,Merkle DAG 使每颗珠映照全网;变一颗则后继映像皆变。“一即一切”对应冻结/保守扩展的可判结构,C0 机器为 inactive;内化塔层层判前层,顶上 Gödel 标 open。
素数是筛的方法论,因陀罗网是网的本体论。〔守护:**软**·本体注是罗盘非证明(第 2.3 条);结构同构各按既有边界承担:冻结当前态有硬门,保守扩展数学义务不冒充已退役重放/C0/证书机器〕


## 2. 认识论与科学方法

### 2.1 账必须平

**账,必须平(诚实 > 速度)**:异常(意外数值、张力、失败尝试)须由读数检出并入账,或显式标永久案号/`ASSUMED-UNVERIFIED`/`deferred`,不得静默遗漏;“账平”即浮账集为空。产物形式服从第 2.10 条。
*成熟锚*:复式记账(Pacioli,1494)、no-silent-failure/fail-closed。〔守护:**硬+软边界**·SL-019 检查非消化结构化输入；消化账目由目标命令按需读取与处理，辅助一致性偏差遵守第 1.2 条；散文异常靠对手官。〕

### 2.2 机器判对错与不可判 open

**对错,机器判;真 ⊋ 证,诚实标 open。** 正确性由形式验证(`lake build`、Lean kernel 无 sorry 无私 axiom)与多模型对抗(sshx 三席+异模型)检验忠实性、空洞性、矛盾;自信也须交独立机器,不得自证。给定形式系统内不可证亦不可反证者,对人和机器都不可判,应标 `open`,不是等人裁决。人类门只授权不可逆动作、选择价值/方向,不替机器判对错(第 5.9 条)。
*成熟锚*:Gödel 不完备(1931)、形式核验、多模型对抗。〔守护:**硬**·SL-002/SL-008/axiom 白名单、Lean kernel、sshx;不可判者诚实标 open〕

### 2.3 美与逻辑

**美是罗盘,逻辑是棘轮。** 美选题、命名、猜想,逻辑判卷守账;审美与可压缩性可启发而非证明。直觉必交第二只手(证明/亲跑/异模型);禁美冒充证明或证明冒充美。
*成熟锚*:Popper 猜想与反驳、审美先验及其边界。〔守护:**软**·对手官打靶/反例与自觉;不可 lint〕

### 2.4 状态语法与不冒领

**状态即语法,不冒领。** 可验证者验到底(`lake build`/`StrataLint` 绿);不能验证者显式标 `open`/`ASSUMED-UNVERIFIED`/`deferred`+案号。现役状态按 `evidence.program-state` 核对，未执法的规则注明延后。
*成熟锚*:可证伪性、可复现性(种子/环境钉版)、policy-as-code。〔守护:**硬**·SL-006 禁手写状态、Lean 语义状态、coverage active/deferred 分列〕

### 2.5 门槛与最小权威

**门槛只设在会说谎的地方,不过度门控。** 伪造状态、绕检查、藏浮账、幻引幻数、命题空洞由形式验证、溯源与多模型对抗判。人类门设在不可逆授权和价值选择:`X_Assumptions` 变更、新 axiom、论文签发、`Hearts.lean`、元层自改;机器仍判对错(如 SL-022 判 raw path 元层、lint 判合规),人只授权动作,其余全自动。
*成熟锚*:least authority、机制设计。〔守护:**元准则**·harness 设计律,非单条 lint〕

### 2.6 预测检验与适应

**预测检验想法,适应检验方法。** 想法须对未来作可证伪预测并留底;golden corpus 冻结预测由 CI 检验,保守扩展约束未来,审计 `break_eta` 到期对账,先验登记、`suspected-novel` 等待文献检验,成败皆产 truth。
方法须容纳未来变更:优先内容指纹而非位置锚、注册表而非硬编码清单,避免只适配当前形态。适应仍受真值单调约束:expand–migrate–contract、门收缩义务会计、方言演化版本 bump。真值内核不动,机制才可演化;好坐标系让变化可表达(GICT 7.3)。
*成熟锚*:Popper、演化架构/YAGNI、稳定内核与可变外壳。〔守护:**软+硬投影**·golden/保守扩展/break_eta 检验预测,epoch 判例与义务会计检验适应;选何预测与保留何门靠对手官和自觉〕

### 2.7 科学方法的自反回灌

**以本库证出的科学方法思考。** 裁决层/逃逸谱中已 kernel 冻结的定理作为所有 agent 的默认推理罗盘;定理在形式域内为真,外推纪律属类比,须受第 2.6 条预测检验。下列名为可机械查的 GID 尾段:

- **前视承诺**:判断前登记成功/推翻判据与预测,只按预登记结算,禁事后拟合;硬投影为第 9.3 条六元组的跑前预期红和预测留底。
- **查表复制器**(`lookup_copy_zero_loss_and_nonanticipating_failure`):回顾全对不等于预测力;只复述已见数据、能解释一切的解释按零信息处理。
- **盲核/电荷分解**(`blind_residual_charge_decomposition`):区分可由定义/切法消去的混淆与当前词汇表的结构盲核;后者须换语言/框架,禁用预算买盲核。
- **预算包络**(`budget_envelope_infimum_and_limit`):边际改进递减、下确界为盲核质量;连续投入无边际改进即换 Γ(表述/工具/层级),不继续 grind,同于盲修两轮重估 worth。
- **追加目标不改旧结算**(`append_only_old_settlement_unchanged`):修假设/目标/规则须明列旧结论哪些仍立、哪些作废,禁静默重算历史。
- **Pareto 弱支配与增益 cocycle**(`pareto_weak_reflexive_transitive`/`gain_difference_self_zero_and_cocycle`):方案逐坐标弱支配比较,不拍单标量;收益沿不同叙事路径须一致,否则先查账。
- **准入反单调**(`dependency_closure_admission_antitone`):依赖闭包污染越重(陈旧读数、利益相关来源、单一先验),自我裁决资格越紧;降自信、引独立席或标 `ASSUMED-UNVERIFIED`,不得因急放宽。
- **局部结算**(`spectrum_commitment_local_settlement`):开工即定截止与判据,到期五态端化(proved/refuted/invalid/…),open 不得以“进行中”拖延;卡死单按第 5.10 条重开。
若类比持续产坏判断,修外推面,不改冻结定理。*成熟锚*:预登记、泛化、不可约误差、边际收益、法不溯及既往、Pareto、利益回避。〔守护:**软(罗盘)+硬锚**·SL-008 守定理,通用思考纪律靠对手官与第 5.10 条反思;承诺/结算已有六元组、预测留底、GoalArtifact 判据硬投影〕

### 2.8 成本感与数据核验

按 `cost.measure` 先核对仓内计数、diff、日志和原判词。实测成本高仍须保证质量与验证范围，先排除非必要工作，再决定是否拆分、重试或调整顺序。保留原结算，新读数按第 2.7 条另行结算。
*成熟锚*:实事求是、measure before optimize、Amdahl、前提核对、根因分析、现地现物。〔守护:**软+硬投影**·量没量靠对手官/反思;凡因成本改变计划(拆层/改序/缩规模/补偿机制),PR/issue 说明须附实测读数与采集命令,计数带索引/窗口/口径(第 8.4 条),只称“大/慢/多”无效〕

### 2.9 测量、未知与排除项

**【硬门】禁模糊措辞代替测量。** 关于本系统,禁用“也许/很可能/大概/应该是/估计/看起来像/我认为”把未测之事包装为结论。可测者只能给读数与出处,或明说“我没测 X”及原因,不存在语气替代项。
不确定必须类型化为 `open`(形式不可判)、`ASSUMED-UNVERIFIED`(前提未验)或“未验证 X,因为 Y”,并可追索谁测、测什么、何时完成;须列已排除与仍存的替代解释。写下模糊词先问能否测:能则测,不能则显式标记并给理由。报告他人亦然,不得转嫁核验成本。完成之“绿”只认 required check 的退出码,不认已用时间。
*成熟锚*:可证伪性、有对照/排除项的假设检验、证据链与 known/unknown 分栏。〔守护:**硬门(行为)+软(机器)**·自然语言不可 lint,靠对手官且无豁免;硬投影为 required checks、第 8.5 条日志引用、第 2.4 条禁手写状态〕

### 2.10 记录律：整个系统只留结果，不留过程

按 `artifact.results` 判断成果与实验的保留价值。冻结状态片、账本和检查结论由验证程序维护，叙事不作第二真源。

- **实验材料归属**　实验程序、数据和配套报告统一放入私有仓库 [`the-omega-institute/trureturing-experiments`](https://github.com/the-omega-institute/trureturing-experiments)，默认本地路径为主仓库同级的 `../trureturing-experiments`；禁止向主仓库新增实验材料或挪到其他主仓库目录规避。主仓库只保留实验入口说明、正式源码引用的许可证及承担裁决的机器状态；路径准入边界见 spec §11.13。
- **不保存过程材料，也不以链接或搬家保留**：思考转录、实施日记、评审对话、命令流水、回执副本和重复快照不进入仓库、规范、拉取请求或议题正文；已有过程引用随清理删除，不另建历史索引或归档目录。第 5.2 条要求的会话 ID 只是恢复指针，不在此列。
- **正文只写当前结果与边界**：保留结论、必要读数、验证状态及未解决的问题。不复述机器状态，不为记录本身派席。
- **文件正文不写日期与变更缘由**：代码、注释、技能、模板、规范和文档只陈述现行规则、定义与结论，不写修改日期、变更原因、事故经过、判例清单或「某次评审因此被拒」一类说明；何时改、为何改、由哪次失败引起，只写在提交信息与拉取请求正文，历史由 git 查证。承担结论的日期（文献版本日期、数据采集时点等读数）属于结果，不在此列。修改含此类叙述的段落时一并删去。
- 本条优先于本仓项目指令各章其他条款对留痕数量、形式和历史保存的要求；检索、验证、评审和异常处理仍须完成，产物只保留有用的结果。
〔守护：**软**·靠评审与本条；过程叙述及其归档链接不予接纳。机器状态和实验文件登记仍由各自检查执行。〕

### 2.11 关系优先的研究与类比迁移

**以目标所需的关系组织研究：消化项目积累，定位实际缺口，连接跨模块结果，主动搜索与类比，验证迁移条件，再检验所得结论。** 搜索也用于打开更大的问题地图、发现新表述和新路线；类比提供候选路线，能否借用结论由下面的对应与证据决定。

- **数学成果复用**　按 `reuse.search` 核对文献、第三方库、协作者和仓内成果的来源、版本、假设与证据。改写、包装或重复核验不计作新成果。新增工作只处理真实未覆盖的缺口、必要的接口验证或明确要求的复现，写清参数对应与未证桥梁。文献引用或协作者报告不自动等于 Lean 核验；复用仍遵守第 1.2 条的 Lean 真源与 TheoryIsolation 边界，以及第 3.1、3.2 条的检索与准入规则。
- **先定关系与目标**：按问题涉及的层次，写清对象怎样生成、是否有共同来源、观察保留什么、允许哪些操作，以及结论的量词、精度和资源范围。区分相关的存在、可识别、可取得与可认证问题，从目标倒推当前缺的是信息、联合约束还是估计强度。按需寻找简洁可证明的辅助结构，如分解、引理、不变量或接口；在相同目标、适用范围和资源要求下比较足够的结构，以减少重复、简化推导或降低取得与验证成本。
- **用成对实例定位信息缺口**：寻找“现有读数相同，目标答案或操作合法性不同”的两个实际实现。找到即可证伪当前表示的充分性，找不到不等于已证充分；声称充分须证明目标及相关操作的合法性在观察纤维上不变。仅对旧读数作后处理不能补回被合并的区别；应增加能够切开该纤维的关系，或按第 2.7 条换 Γ，并交代回接原问题的映射与未证义务。
- **多向 GPT Pro 许愿，找不到就逐级退求**：研究启动、出现新缺口或路线停滞时，主动按第 5.11 条通过 Nyx 让 GPT Pro 搜索；有新线索就带着当前缺口继续追问。先说明原目标、必须保留的条件、已知障碍及最希望得到的定理、工具或构造，请它寻找能直接接上的结果；未找到时，逐级寻找足够的引理、受限版本、可用估计、反例或可检验的新方向。各级说明能推进什么、仍缺什么，原目标和完成判据保持不变；退求较弱成果不等于降低原任务的结算标准。
- **让论文搜索扩展路线**：明确让 GPT Pro 查相关论文、近期进展、经典方法、同类问题及失败边界，沿引用和结构联系寻找当前表述之外的工具。把障碍写成可检索的关系，如交叠、相容性、不可区分性、状态递推或局部到整体，同时寻找支持路线的定理与推翻路线的反例。核对原始来源、版本、定理条件及已解决范围，区分文献结论、模型推导和待证猜想；未命中只说明已查范围内未找到，不能推出结果不存在或研究原创。
- **多打比方，验证关系与方法的迁移**：主动用日常图景和其他领域重述障碍，例如把覆盖看成铺砖、加权估计看成预算分配、局部到整体看成接口拼接；也让 GPT Pro 搜索这些类比对应的研究。比方用于产生新表示、检索词和可检验路线；换表示、模型或方法时，按问题需要核对对象、假设、操作与所需性质的对应，以及量词、尺度、结论方向、误差和成本。可表达或可逆不自动意味着可操作、可验证或成本等价。说明对应在哪一步失效，缺项转成证明义务；统一关系须由可验证的对应与组合建立，同名、相同数值、直觉或统一术语均不能替代证明。
- **并行分工，汇合成果**：独立缺口可并行研究，围绕共同目标、假设与版本，在授权和隔离边界内汇合可共享的结果与反例；隔离评审席在提交独立结论前不得读取同轮其他席的结果。汇合时核对相容性、重复与遗漏，逐项消化用户追加的有效限定，按能否缩小缺口评价收益，不按席位或调用次数。
- **联合估计守住共同实现**：组合关系时明确是否属于同一实际对象、概率律、历史和条件事件，或经已证映射、耦合、支配关系关联。对每个对象同时成立的统一界可以组合，分别可达的最优值不能当作同时可达，边缘相同不能替代联合关系。上下界各按方向使用，总量的上界不能充当其中某部分的下界。
- **倒推足够的联合条件**：先写最终结论需要跨过的判据，再分解缺口，允许不同增益、情形或分支互补；不把“每一项都统一严格为正”等强条件误当目标的必要条件。区分必要条件、充分条件和为方便估计加入的强条件；较强条件失败不自动否定原目标，须回查是否仍可由较弱条件得到。
- **让实验区分路线，并守住结论范围**：按第 2.7 条预定成功与推翻判据，适用时用小实例、退化边界和极端构型检验候选，并作独立核验。分别报告数值改进、松弛可行、真实实现、有限阶段结论与统一无界结论，说明近似方向及可实现性；下界失效不等于对象不存在，方法反例不等于原命题反例。缺少结构信息时按第 2.7 条换法，结果与未解边界按第 2.9、2.10 条保留。
- **成果集中归位，区分证据与新意**：按第 2.10 条优先归入既有的对应成果位置，保留足以支撑结论的定义、假设、推导与适用边界，必要的例子与反例可归正文，不以短摘要代替实质成果。区分既有结果的应用、仓内新增的综合推导与经文献核查的原创候选；综合或改换表述不自动取得新内容资格，新增 Lean 仍受第 3.2 条 bind-only 规则约束。

*成熟锚*:结构映射、数学归约、充分统计与不可识别性、耦合、松弛与对偶、反例驱动研究。〔守护：**软**·对象对应、假设忠实性、量词范围与共同实现由研究和独立评审核对；本条不新增机器判官，不将类比或数值实验当作形式证明。〕

### 2.12 理论构建与评价的对等原则

对新旧理论采用相同的评价标准：允许从明确的模型前提出发，不得要求新框架“无前提地推出全部物理规律”，也不得把这一更强任务当作数学建模、结构统一或等价重表述成立的先决条件。应在声明的前提与范围内，主动推进定义、推导、证明和反例检验，依据逻辑一致性、对应关系的严格性、独立假设的减少以及新增的解释与约束评价成果。

严格区分模型定义、条件定理、等价表示与经验性主张：数学结论以证明检验，物理主张以可观察后果与经验对应检验。发现缺口时，指出具体缺失的条件、推理步骤或实现桥梁，并尽可能补全；不要反复用“尚未证明宇宙本体如此”替代实质分析。同时，不得把前提的重述当作推导，把术语替换当作解释，或把数学兼容性当作本体真实性的证明。


## 3. 形式化、逃逸内容、用途与研究

### 3.1 先库后证与宿主搜索能力

**先库后证**:任何 Lean 形式化前默认可出网查第三方库(loogle/leansearch/Reservoir/GitHub/arXiv 等非封闭示例),判卷门永远离线(第 3.7 条、spec A12/A17)。本款仅管本仓派出的形式化 worker;codex-cli worker 搜索是宿主默认能力,仓库无法强制,禁止改宿主 `~/.codex` 全局配置。
先查 D5 是否已有对应冻结声明。构造证明优先检索已钉版的 `.lake/packages/omegamath/src/OmegaMath/` 及其 `OmegaInit` 基础，再查钉版 Mathlib 和 spec A17 可准入的第三方 Lean 生态。已有结果用尽后才本地证明，仍无法证明则记 `AxiomDebt`/`open` 并开 upstream issue。精确命中必须 import+直接应用,只在真实 content 证明内适配参数与规范化,不重证,也不新增无消费者的 bind-only 包装/伴随定理/模块(第 3.2 条);上游已证者是唯一真源。brief/PR 保留最小检索结论:查何名、何处、命中与否,不存过程(第 2.10 条)。
需要钉版 Mathlib 已有的结果时，消费模块可按[后端选择](#写-lean-时怎样选择-omega-与-mathlib-后端)使用官方后端并直接引用。目标要求严格实现时，在独立的 OmegaMath 仓库将标准库对应移植到 `strict/OmegaMathlib/`，保留上游定义模块的目录与文件名，并在原声明全名前加 `Omega.`。可用独立基础编译的数学放在上游 `src/OmegaMath/`，引用 Mathlib 定理、实例或 tactics 的证明放在 D5。原创结果就近放在数学专题目录，模块文档首行写 `Omega original.`。D5 只导入所需模块并承接具体结论的冻结引用。模块归位和定向审计见 [Omega 数学模块指南](src/README.md)。
检索须覆盖已有的私有定义、引理与定理;仓内命中因 `private` 无法跨模块复用时,按第 4.3 条公开原声明并直接引用,不得视为缺失而重证。
派发时实测搜索可用性并报结果;能力缺失记具名 `open(wait-for-capability)`,不得报 search-complete。恢复后完成第三方检索,该检索与本地证明均失败才记 `AxiomDebt`/`open`。

### 3.2 bind-only 禁令、逃逸见证与 atom 终结

**严格禁止新增或交付 bind-only 数学声明；全部为 bind-only 的 atom 复用既有结果，不再作为新形式化靶，零新增 Lean。消化结算按第 1.2 条从简，不以账目终态作为转向实质形式化的前提。** 本禁令逐声明适用,公开定理、私有包装、别名、伴随定理与独立模块均无例外;同模块另有 content、API 便利、覆盖需求、任务终点或反驳用途均不能豁免;有消费的辅助声明、下文具名开放问题的结算结论和以下出版引用情形按各自条件处理。现有定理的直接应用是 content 证明内部的正常步骤,可以写在证明内部,也可以按下款写成有消费的辅助声明,但不得另立为无消费者的绑定声明或冒称形式化成果。
**严格 Omega Math 迁移。** 采用 [omega-math-migration](skills/omega-math-migration/SKILL.md) 原地迁移既有 D5 声明及受影响消费者。凡声称对应 Mathlib 的表示、运算或谓词，须指明钉版声明，并随交付保留可编译的 Lean 对应证明。类型或陈述改变时，在混合核验或消费侧核对原命题的量词、前提与结论。Omega 原创构造以明确规格及其已证性质为依据，尚未建立的对应在 PR 明列。依赖由 D5 消费者指向所需数学库。库源码与库指南只描述库自身数学，D5 名称、路径、链接与迁移证据归消费侧。定向报告逐声明测量库来源和公理。仅对实际完成严格编译和导出对照的声明记录配对证据，冻结记录使用规范 writer。

**OmegaMath 的 D5 出版引用。** 已有通用证明位于已钉版的 `.lake/packages/omegamath/src/OmegaMath/`，书中有具体条目需要冻结 GID 且 D5 尚无相同冻结项时，可以为该条目首冻一个直接应用原证明的 D5 声明。PR 标出书中位置与原声明，判形记 `bind-only`，数学成果归于原证明。此条只提供出版引用的准入依据。
**有消费的辅助声明(τ=0 owner 2026-10-05 裁决,原话「没必要为了解决bind-only 降低性能, 只要有消费也没问题」)**:一条 bind-only 声明(公开或私有)若有真实消费者——同一交付或既有树上另一声明在其活推导路径上实际使用它,判断标准同「逃逸见证」第 (iv) 项——即可新增并随宿主模块冻结,不必为规避本禁令而内联、合并声明或牺牲构建性能。它只是证明的组织方式:不构成新增数学内容,不为宿主模块提供逃逸见证或准入依据,宿主模块仍须由其他声明取得 `escape-witness` 或 `open-problem-resolution`;报告逐声明照实写 `proof_shape: bind-only` 并点名消费者。只为 import、覆盖、登记、API 便利或未来消费者而存在的 bind-only 声明不算有消费,仍按本条禁止。
本条分开判定**判形**(`proof_shape`)与**准入依据**(`admission_basis`);消化终结处理已有内容,不取得新增数学内容的名义。
**判形**:将待交付定理的局部别名、同次新增的公开或私有 helper、tactic 展开与定义性等式全部内联,依赖展开止于既有冻结前置与钉版上游声明。若结论仅由这些前置的实例化、前提代入、逻辑投影或重组(`.1`/`.2`/`.mp`/`.mpr`、合取、TFAE 打包)、以及规范化改写得到,即为 **bind-only**;否则为 **content**。规范化包括定义展开、只用既有冻结或 Mathlib 改写引理的 `simp`,以及在给定假设和上述步骤已提供全部原子事实后进行的求和分配、代数展开及 `ring`/`linarith`/`omega`/`norm_num`/`decide` 化简。仅把移心恒等式命名为见证、改换指标类型或加入权重,不构成规范化之外的新内容。判定程序若建立前置未提供、也不能由上述规范化得到的新命题,该命题才是候选见证;使用某个 tactic 本身不决定判形。最薄上游包装、手工重证已有上游结论及从既有存在定理取见证后作绑定,同样判为 bind-only。
**逃逸见证(escape witness)**:一个新中间命题须同时满足(i)其声明位于该定理已 elaborate 的传递常量依赖闭包内;(ii)不能由既有冻结或钉版上游前置经实例化、投影或规范化直接得到;(iii)与结论非定义等价、非别名或重述;(iv)位于结论的活推导路径上——对证明项作 ζ/β/ι 归约、删去死项与被投影丢弃的分量后仍被使用。若不用它、仅靠 bind-only 操作也能得到结论,它就不是见证;把无关新命题塞进依赖闭包不得改变判形。
**见证的两种合法形态**:(1)满足上述四项的独立中间命题;(2)公开结论本身——由非 bind-only 的计算、构造或估计链在活证明路径上直接产出,且无法仅靠既有前置的绑定与规范化得到。不得为第二种形态人为制造中间命题。源码行数、声明数量与新增参数不作判据;冻结前置身份用直接依赖的 GID 与 `statement_id`,Mathlib 不计入冻结前置,但其直接实例化同样不能充当见证。
**作用域**:新增声明与 bind-only 包装禁令覆盖新增或修改的未冻结 D5 内容,以及首次 Freeze 的全部声明。既有冻结身份只取受保护 immutable baseline 上的 `Golden/Frozen/state/<module>.lean.json`;candidate 新增首个状态片即首次 Freeze,不得用本次写出的 pin 冒充既有冻结前置或取得豁免。不得通过私有化、拆文件、换名、伴随声明或选择不同 deposit anchor 绕过。既有冻结节点仍按第 1.3 条保留,不得追溯撤销真值。
**准入依据之一(escape-witness)**:`admission_basis: escape-witness` 要求模块存在真实逃逸内容,且每条新增定理逐项通过上述判形与活路径审查;任一新增定理为无消费者的 bind-only 即拒绝该交付,不得以同模块其他 content 掩护;有消费的 bind-only 辅助声明按「有消费的辅助声明」处理,但不能替模块提供逃逸内容。除上述 OmegaMath 出版引用和具名开放问题结算外，全部为 bind-only 的候选须报 `admission_basis: none`,不得新增 Lean 声明、首次冻结、deposit,也不得另派实施席重做。探针只用于核实判形，一经确认 bind-only 即停止重复数学实施，简记复用依据并按第 1.2 条处理消化；外部具名开放问题的例外见下款「开放问题结算依据」。
**开放问题结算依据(τ=0 owner 2026-09-15 裁决)**:`admission_basis: open-problem-resolution` 是与 `escape-witness` 并列的第二个准入依据,只适用于第 3.6 条第一、二档的**外部具名开放问题**:交付的公开结论逐字对应一条已发表、经文献核对仍无证明或反驳的具名猜想或问题(OEIS `%C`/`%F` 猜想行、论文末尾 conjecture/question、Erdős 旁问等),且该结算在探针之前已预登记(issue 载逐字出处、量词写全的陈述、档位与文献核对读数)。此时**结算本身即新增数学内容**——新颖性在于「该具名断言此前未被文献判定」,不在证明步骤——故即使证明按本条判形为 bind-only(仅由钉版 Mathlib 前置经实例化、投影与规范化得到),该公开结论仍可首次冻结。四项条件缺一即评审打回:(a) 交付面只含结算该断言所需的声明:定义、一条 `result`,以及在其活推导路径上被使用的辅助声明(按「有消费的辅助声明」);不得夹带无消费者的 bind-only 伴随定理或包装;(b) 逐声明如实报 `proof_shape`(bind-only 照实写,不得冒称 content),PR 正文写 `admission_basis: open-problem-resolution` 并引用预登记 issue;(c) Scribe 带 `OpenProblemResolutionClaim`(Proved / Refuted)与 Problems 卷宗,文献核对按第 3.6 条 ②;(d) 第 3.3 条用途规则照判,不因本依据豁免。仓内 atom(理论卷子句)不适用本依据:那是消化结算的对象,仍按上款直接 cover。探针对外部开放问题核实为 bind-only 后不「转消化结算」,而是如实标注后继续实施。
**全 bind-only atom 停止重复投入**：连读 atom 及上下文,逐子句核对既有前置、参数替换、假设与规范化关系;只有全部命题子句均可由既有冻结或钉版上游前置经本条允许的实例化、投影与规范化推出,且无遗漏条件或未证前提,才可判全 bind-only。确认后简记既有结果及复用依据，不得继续把该 atom 当作待形式化靶、拆成新的绑定义务、等待未来消费者或为覆盖制造新定理。能低成本完成的消化随手结算；否则简注原因并继续实质形式化，不为追求终态追加投入。现役路径是引用一个或多个既有冻结声明,在理论仓由 `make cover` / `make cover-batch` 写入覆盖并由机器派生 `absorbed-closed`;覆盖可以由既有声明经本条允许的实例化、投影与规范化共同完成,不要求先造一条与 atom 逐字同形的定理。多子句 atom 先按既有 `make decompose` 契约建立子句链,分别完成覆盖并对齐父项;实际申报终态时仍须满足子句完整性与链闭合检查；尚未完成消化就如实保留未完成状态，不要求为此阻塞形式化。
**混合 atom**:只将真正缺少 content 的子句保留为形式化前沿;bind-only 子句按上款结算。母 atom 只有在全部子项及自身覆盖均完成后才可报终态,不得以部分绑定覆盖冒领整项完成。判形有未核实前提时不得先称全 bind-only。
**终态必须由现役 writer 产生**:不得用 quarantine、失败的 cover disposition、手改目录或手填状态冒领已处理。`cover` 只接受既有冻结项目声明 GID;仅由钉版上游(Mathlib 及 manifest 闭包)前置闭合而仓内无可用 GID 的命题 atom,**需要结算时用现有 `settle-atom`(`make settle`)写收据终结**,`justification` 写明由哪些上游声明闭合、仓内无 GID——不新增终态、不新增 writer、不做机器判形(τ=0 owner 2026-09-15 裁决:账本这类非 Lean 真源只需文本标记,无人消费的状态不值一台机器;案 #8049);判形真实性仍是本条软评审边界,不得回派数学实施或新增绑定包装补 GID。
**先库后证与停手**:上游已有证明必须直接复用,禁止重证或新增无消费者的包装。连续两次候选靶均为 bind-only(按「开放问题结算依据」准入的外部开放问题结算不计),简记复用依据后按第 7.11 条换 Γ，转向真正缺失的数学内容；消化结算及工具缺口按第 1.2 条从简处理；席位空闲不构成派题理由。
**逃逸内容须写在探针之前,不得事后追认**:预登记义务须点名拟议的非绑定事实。观测见证与拟议不同须重新预登记,不得事后改标;报告逐声明列 `proof_shape`、直接冻结依赖(GID + `statement_id`)、`escape_witness` 与 `admission_basis`。评审对任一新增的无消费者 bind-only 声明(「有消费的辅助声明」与「开放问题结算依据」所允许者除外)、无逃逸依据的首次冻结或虚报 atom 终态均 reject;判形真实性仍属第 3.5 条所列语义评审边界,不冒充现役机器分类。

### 3.3 计算性内容的用途准入

**用途准入**是与判形、准入依据正交的第三个合取:新内容不保证有用途;不改 `proof_shape`、两种见证、第 3.2 条的两个准入依据(`escape-witness` / `open-problem-resolution`)或既有冻结。用途规则的作用域为受保护 immutable baseline 未冻结的新增或字节变化 D5 Lean 模块,以及本次首次取得 state pin 的模块之并集;不随 judge-only 改动扫未变历史。分类与用途须逐声明评审,不得以同模块的无关反例掩护普通实例。
**计算性内容(按交付语义定义,不按文件名、`Certificate` 字样或 tactic)**:以有限计算或可核验实例为主要新内容者分四类——有界枚举(`bounded-enumeration`)、检查器/反射基础设施(`checker`)、数值归约(`numeric-reduction`)、已认证实例(`certified-instance`)。
**用途判据**:须在探针之前预登记计算所回答的**独立问题**(事前存在的 atom / TASK / 断言 / 具体证明义务)。**普通正向有限实例禁止准入**:`certified-instance` 与 `bounded-enumeration` 只可走经验证的 `refutes`;消费者标签、终点标签、自指终点、附加 `result` 或引用成功均不豁免。**反驳保留**:处决一条具名断言(`refutes` 边),不要求另造消费者,与其用 `decide`/`norm_num`/`native_decide` 还是一般定理实例化无关(判形仍按第 3.2 条原判)。正向、存在式或合取式反例所需的否定结论仍须满足第 3.2 条逐声明禁令,不得新增无消费者的 bind-only companion theorem。**一般基础设施**仍可报 `checker` / `numeric-reduction`:具名消费者须在活推导路径真正使用其结论,仅 import、只用定义、重命名/转发、合取或子句打包、coverage 均不算;checker 可直接解决独立终点问题(`terminal_result`),不要求再造一个 importer。四类的有效 `refutes` 均免下游消费者与类特有附加条件,仍须满足第 3.2 条既有判形与准入依据(`escape-witness`,或外部开放问题的 `open-problem-resolution`),不构成额外准入路径;仅绑定的反驳直接用于 atom 消化结算,不得新增反驳包装或伴随定理。同一交付命中多类时按最严条件判,但有效 `refutes` 优先于类特有条件;同模块无关反例不得替其他普通实例取得依据。
**一般定理支配**——已有一般定理可不加强假设得到同一结论者,先复用或 `make cover`,不单独冻;有界枚举立不了无界量化的 ∀(有限域穷举除外),其合法角色只剩探针与反驳。
**检查器须同 PR 带首个具体实例**:具体输入、证书或检查成功证明、soundness 应用、所解问题缺一不可;再包一层接口、把 refutation 留在假设位、附无关玩具例子都不算。**归约须同批履行其数值前提**(同函数、同参数、同域、同向阈值)且有 `consumer` 或 `refutes`;前提未履行者可在探针、issue 或进展报告里如实申报条件结果,但**不得据此取得用途准入或单独首次冻结**,`terminal_result` 不豁免归约的附加条件。已认证实例的用途须落实到其**结论**,且只可走上述经验证的 `refutes`;只用同模块定义不算。**源卷复述不算消费**:源句本身报告同一计算时,用一般定理覆盖或标计算实验不形式化;重算属第 2.7 条查表复制器。
**用途字段(一个当前 contract;按第 8.5 条缺项即违规)**:Lean 头部 `utility:` 记录中的 `kind` 承载 `computational_content.kind` 分类(四类之一,或 `none`),正文说明须与头部一致。普通实例的 `basis` 只能填 `refutes`,不再有 consumer/terminal 三选一许可;检查器/归约按上款条件选择(头部文法以 `terminal` 表示 `terminal_result`)。`consumer` 精确到声明 GID 与「消费者 → 前置」方向;`instance` 记录检查器的具体实例,`premises` 记录归约数值前提(逐项:已履行/缺)。反驳同时提供形式 `claim` 与否定证明 `result`,源断言到 claim 的忠实性另行评审。`kind`、`basis`、`instance`、`premises`、`result`、`claim` 是绑定当前源码的头部结构化数据,精确文法见 spec A5.1,机器消费与语义边界见第 3.4 条 SL-031 款。
**逐声明与 `none`**:报 `none` 须说明为何全部声明均不命中四类,该理由按用途语义评审,不是头部文法的新字段。任一声明命中则模块不得报 `none`,且每个计算性声明分别给出用途依据;仅当全部声明皆不命中时才可报 `none`。`none` 经评审成立后本款合取为真,无需计算性用途依据,其余用途字段为 `not-applicable(kind=none)` 的正文说明,不加入头部文法;当前报告及第 3.2 条既有判形与第 6.2 条仍适用,一般引理先落地、下一层才有消费者不受本款计算性用途要求约束。`generality: G|I|E` 与用途分类正交,一般数学结果不因 `I` 或含数值而被本款禁止。
**PR 正文必填字段(全软 + no consumer)**:`question_answered`(含预登记位置)、`dominating_theorem_search`(范围、方法、`found` / `not-found-in-searched-scope`);`build_seconds` 可选(实测值 + 树/硬件/缓存口径,或 `null`,不设阈值)。PR 正文检查后可编辑、这些正文字段无 fail-closed 消费者,故必填项是软义务,不是硬投影;头部字段的结构硬门不使正文或用途语义升硬。

### 3.4 用途机器面、停用机制与软边界

**当前机器面(候选判官 SL-031,硬、delta-only、fail-closed)**:现行选择为「present byte-changed 且 baseline 未冻结的 D5 Lean」与「首次 state pin」之去重并集,无 state、只改正文、缺头、Modified、rename/copy 目的路径均不逃逸;同时命中时按 FirstFreeze 判。所有选中模块(含 `none`)须有绑定当前源码的非错误 Lean report;缺头、文法错、缺报告、报告坏或 stale、引用悬空、输入 unknown、普通实例不走 refutes 均 Block。baseline-frozen 的 utility 棘轮与 SL-008 不变。已知普通分类仅换 label 且头后正文逐字节不变时 `UTILITY-CLASSIFICATION-DOWNGRADE` Block;分类变更(含缺失/坏 label)另出 `UTILITY-CLASSIFICATION-CHANGED`,每个选中模块出 `UTILITY-OBSERVED`。
**有界形式反驳(硬)**:`claim` 指向唯一 included、无自由项或宇宙参数的闭合 `Prop` 定义;`result` 指向本模块唯一 included、闭合 kernel theorem,claim 的编译类型必须字面为 `Prop`，result 的编译类型必须字面为 `Not claim`，证明项的类型正确性由 Lean 编译期内核检查,claim/result 公理闭包仅限既有许可集。`refutes=gid` 必须等于该 claim;新目标使用仓内可解析的 TASK 或声明 GID。额外未证假设、自我反驳、外模块/非 theorem result、正向结果伪贴 refutes、缺失或不匹配 typed evidence 均不通过。证据由 inspector 对编译项计算产生，经 source-bound loader 消费，不进入 statement identity；不展开定义、不化简、不接受定义性别名。
**阶段与历史基线(硬)**:ChangedContent、PreDeposit 共用上述检查,非 refutes 的 checker 须有 `instance`,归约须有 `premises` 且 basis=consumer;FirstFreeze 另要求 consumer 有 import 可达路径。`make deposit` 将 BASE 解析成 immutable commit SHA 并传给头部预检,仅 baseline 的 pin 取得历史豁免,candidate 自带 pin 无效,baseline 失败即错误。
**反驳证据的输入闭包(硬)**:report 中同时绑定 claim 源码路径与 SHA-256。claim 即使不在 result 的 import 闭包内也参与声明身份和闭合性检查,故模块 report facet 把该 claim 的编译导出与传递编译工件作为输入依赖,其变更、删除或传递依赖变化均使 refutation 重查;strict loader 不接受把当前 claim 报告拼接进旧反驳证据。此依赖只服务报告正确失效,不是用途或证明依赖的通用分类器。
**用途软边界(Observe + 评审)**:分类真实与否、是否真解决独立问题(`terminal`)、独立问题或 atom/TASK 到 claim 的忠实映射、无关反例夹带、消费者在活推导路径上的实际证明使用、前提是否同域同向、一般定理支配仍由独立评审按第 3.3 条「用途判据」逐声明判。**残余(如实记 `open`)**:fresh `none` 或正文真实变化后的重分类不等于机器证明一般性;观察明确标 `semantics=unverified-by-machine`,由 Observe + 评审 + #5515 接住,不冒领为机器已判「无用」。不以名字、数字、binder 数、tactic 或关键词建立通用语义分类器,证明依赖图也不自动解决该边界。typed claim/result 关系由编译项的字面类型核对,不得继续把它记成只查引用;该形式检验也不证明源句忠实性或全部用途语义。
**自查**:必须说清解决何问题、履行何义务、反驳何断言;导入/覆盖/认证数不替代用途。禁为旧管道造消费者、跨参数冒用数值界或重复计算源句所报告的枚举。

### 3.5 用途与黎曼路线的证据范围

用途与黎曼路线样本、同窗口读数及未履行用途读数见 SPEC §11.28（CLAUDE.md §3.5）。
**仍有用的区别**:`GapEndpoints` 两枚举器周期九相差的 3 词正是 gap 边界周期 3 环;保留探针发现及其证明链,无需保留整塔。既有 `clause_depth_sixty_claim_is_false` 是一般定理在 60 的实例化,仍判 bind-only;新同形 atom 走消化,反驳用途不豁免包装禁令。
*成熟锚*:旧数据可推出的信息不算新信息、数学新颖性/拒绝平凡包装、预算包络与第二次同症状停手、需求到验收的 traceability、真实实例端到端交付、YAGNI、Popper、Goodhart。理论卷的“无明确下游 theorem 消费者按 DECT 平凡病淘汰”“C8 禁枚举完备”按各自范围理解,用途例外以第 3.3 条为准。
〔守护:**判形/准入依据全软 + no consumer;用途结构与 typed refutation 硬、分类真实性与源句忠实性软**·逐声明 bind-only 禁令、判形、逃逸见证、准入依据、atom 覆盖的语义忠实性、增订「逃逸内容」子句与 PR 正文「逃逸内容」栏均由对手官评审判;当前 `tools/` 与 `.github/` 无 fail-closed 消费者读取 `proof_shape`/`escape_witness`/`admission_basis`,PR 与 issue 正文可在检查后编辑,故这些不得称硬投影或现役机器门。未来若升硬,须由候选判官内经独立评审核对的消费者(现役 SL-029 警告不提供分区保护)读取不可变且绑定 HEAD 的结构化工件,并以变异证明「缺字段或伪造分类」会使具名检查变红。**INACTIVE·推断边界**:「判形可由 elaborate 后的常量依赖闭包机器算」不构成现役保证;常量依赖闭包本身不证明全部判形或用途语义。用途结构与指定 claim/result 的否定关系由第 3.4 条 SL-031、编译项上的有界计算与同步 deposit 预检消费,不可据此声称判形或准入依据已机器分类;其余用途语义及「PR 正文必填字段」仍全软,由评审按第 3.3 条「用途判据」判,复算口径在证据样本与 #5515。按第 8.5 条,「尚未 lint 不构成豁免」:新增无消费者的 bind-only 声明(第 3.2 条「有消费的辅助声明」与「开放问题结算依据」所允许者除外)、无准入依据的首次冻结模块、无用途依据的计算性新准入或夹带普通实例,均须评审拒绝,与第 2.4 条冒领同罪;报告通过不等于全部语义通过,质量判词与机器准入权威仍分工〕

### 3.6 开放问题三档与研究线

**选题函数决定产出,已知结果不派席,核心目标按研究线推进。** 席位数不代表推进,空闲不构成派题理由。每个候选入管线前须标档:

- **第一档·新近小猜想**:论文末尾 conjecture/question(多为 2024–2026,较早年份而文献核对仍无人跟进者同属本档,年份不是界)、OEIS 评注、Kourovka 未加星问题等,开放因无人看而非难;预登记须写来源年份与归档理由。实施前联网核对文献无证明,写入预登记评注;按小时级两阶段管线:探针一席 → Stage A → 镜像核对 → Stage B → 三席评审。
- **第二档·计算前沿**:下一未知情形是未做过或认证过的有限计算;有限归约+穷举/SAT+内核验证须真正推进已知范围。以周级研究线推进。
- **第三档·核心问题**:有文献地位的核心未决问题。LLM 席不能可靠地产生深刻新想法,主要用于验证/移植/穷举。机器可自主开第三档研究线,开线预登记须写明逐字出处、文献核对读数、证明或反驳路线(关键想法、已核步骤、未决步骤)及成功/推翻/停止判据;GPT PRO deep research 给文献地图/障碍,codex 将已知引理及路径障碍形式化。成果至少是形式化地形图,突破机会来自暴露的空白。
**搜题深浅两轨混合**:开放问题搜题分深度轨与速度轨,两轨并行,共用排重与候选输出字段。**深度轨**的 brief 只附仓库地址 `https://github.com/the-omega-institute/trureturing`,由席位结合仓库已有的冻结 Lean 结果、`Library/` 文献注、理论卷与 `Problems/` 卷宗,自选适合本仓库结算的已发表开放问题及搜法;不指定档案、领域、时间窗、预计结算时长或难度。深度轨 brief 请席位按深度排序候选:问题有多位作者陈述、引用或依赖,跨论文长期未决,结算需要证明或附机理与整族推广的反例;单个小情形的求值属浅层,预期为真与预期为假的问题同等欢迎。**速度轨**的 brief 指定一个近期 arXiv 月份窗口,数学物理优先、其他领域同样接受,另收 OEIS 猜想行与长期无人跟进的论文问题;只收本仓库能经小时级管线结算的候选,且候选须带席位已亲手核对的精确小反例或可逐步写出的短证明,策略草图不算;典型形状为在限制下已证而作者相信限制可去、数值发现的精确常数、只经数值检验的充分条件、少数规模下观察到的结构性质与收尾问题清单中有有限答案者;名题、悬赏题、专家社区正在攻的问题与需要研究线的候选不进速度轨,归深度轨。两轨 brief 都指向仓库发布的已收录问题页并附 open 预登记 issue 标题作排重,候选输出字段为逐字出处、重要性、既有尝试、仓库适配依据、结算路线、结算类型(小情形/族/证明)、文献核对读数与档位。结算类型为族或证明、路线尚未完整的候选按本条研究线推进,不压进小时级管线。席位分配:GPT Pro 搜题席两轨轮流,codex 搜题席分属两轨。在仓库根目录生成 GPT Pro 简报时，运行 `mise exec http:trureturing-search-brief -- trureturing-search-brief SEAT_ID OUT [deep|quick] [WINDOW]`。生成 Codex 只读搜题简报时，运行 `mise exec http:trureturing-search-brief http:trureturing-scribe-search-brief -- trureturing-scribe codex-search LETTER ROUND [deep|quick] [WINDOW]`。Codex 读取本次会话的 `OP_SCRATCH`、`OP_SEARCH_WORKTREE`、`OP_SEARCH_OUTPUT_DIR`，深度轨另读 `OP_CODEX_EXCLUSIONS`；文件写入 `$OP_SCRATCH/briefs/codex-search-LETTER-rROUND.md`。
**研究线(第二、三档)**:长期研究复用所属 session 的 worktree(第 6.1 条),一份障碍登记(失败处及必要读数,第 5.10 条),一张已证/在证/阻塞的子引理 DAG;GPT PRO 做地图文献、codex 多席并行子引理。开线预登记成功/推翻/停止判据:多久无边际改进即换 Γ/目标,连续两周无边际改进即触底(第 2.7 条);到期五态端化,不得以进行中拖延。每个子引理 deposit 仍走两阶段管线;不得拿第一档小时节奏让长期线几小时无果即换题。登记只保留可复用结论与边界(第 2.10 条)。
**硬规则**:①先答文献有无该陈述;已有只 `make cover`,或在第一/二档靶的真实消费者内用 `FromLiterature` 前置,不绕第 3.2 条独立首次冻结禁令、不单派探针/实施席。②搜题候选与预登记须写档位及核对结果(查 X 无证明/计算未见于 Y),缺则评审打回;档位是对候选的标注,不是搜题范围。③按解决何已发表问题/推进何已知范围报进展,不用模块/席位/行数;有限证书只有排除此前未排除情形才可称部分进展。④同 lane 第三次因非数学缺陷重做即停(第 7.11 条);卷内事实错误单独勘注,不为证书做第四次 deposit。⑤外部具名开放问题的结算按第 3.2 条「开放问题结算依据」准入:证明步骤为 bind-only 不构成拒绝理由,但该款 (a)–(d) 四项条件缺一即打回。
**结算之后继续推理**:结算一个猜想不止于判定成立或不成立,还要推理结算揭示的新信息。反驳时,分析反例揭示的机理——猜想在哪一步、因缺少哪条假设或结构而失效;补上什么条件或改弱什么结论后可能成立;哪些较弱形式、特殊情形或相邻陈述仍然成立。证明时,分析证明揭示的结构——起决定作用的机制、不变量或恒等式;结论能推广到哪里,放宽哪条假设仍成立,界是否紧;同一方法还能解决哪些相邻问题。两种情形都要写明原文依赖该猜想的其他结论与后续问题因此如何变化。分析结果写入该问题卷宗的 `## Triage` 节(卷宗章节集合封闭,不另立 `##` 节),每条陈述标明已证、已算或未决。其中值得证明的新命题作为新候选,按第 3.2 条判形与准入、第 3.3 条用途规则与第 3.7 条文献尽调另行立项,不并入结算模块,也不借原猜想的开放问题结算依据取得准入。
*成熟锚*:选择效应、Polymath、人定方向与分布式验证、计算机辅助证明、预登记/停止规则、Goodhart。〔守护:**软+硬投影**·选题/档位真实性靠对手官与第 5.10 条反思;缺档位/文献核对由评审打回,开线缺停止判据无效。不可 lint 不豁免:已知结果派席、有限证书冒称进展均属第 2.4 条冒领〕

### 3.7 写作尽调与文献状态

- **述而不作,信而好古(写作即尽调)**:AI 写正式陈述(Describe 节点、定理级叙事)时须当场检索文献并表态——查到出处 → `literature-attested` + L 平面 note(DOI/标题唯一真源);确系本仓推导 → `repo-derived`;认真查过而无 → `suspected-novel`(检索留痕可审计)。**没有"回头再说"的合法值**(unassessed 为 inactive,不是合法值);冒认前人成果为新、或漏认前人成果,同为不诚实。硬门仍全程离线(DOI 在线解析只是 Observe)——**出网的是写作的手,不是判卷的门**。〔守护:**硬+软**·表态强制+attested 全链(note 存在/DOI 语法唯一/引用不悬空)机器红;"是否真已知"靠 brief 尽调义务+评审席+周期文献核查 lane(建议机器,不进硬门)〕

### 3.8 理论正文与追加纪律

- **形式化遇到理论缺口，可以直接推理补足。** 缺少定义、桥接引理、不变量、构造或证明步骤时，agent 可以在当前目标内研究并补足，继续形式化，无须等待用户补写理论或另行授权。补足的内容可以直接写成 D5 Lean 与 Blueprint Scribe，不必先写入理论卷(第 1.2 条)；选择写入理论卷时，归入理论仓既有相关卷。补足须保持原问题的目标、假设与量词；尚未证成的部分明确标为待证，不冒称定理。数学真值仍只由内核验证的形式化代码承担。
理论卷的写作、追加、勘误、引文和行数要求见[理论源仓](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev)的写卷规范。正式源码复用文献时按本仓第 3.7 条登记。

### 3.9 登记即声明模板与 delta 判官

**信息逃逸审计**：本节 delta/first-pin 选中 D5 源模块中，相对受保护基线新作者的每条公开 `theorem`/`lemma` 声明，除下款指定反驳 result 豁免外，须由写出该定理的 agent 在同一交付中按判官格式尝试忠实的四槽登记，提交源码所有者对应的 `Reg/D5/<镜像路径>.lean`、已编译的登记证明及当前 binding evidence；不得先交裸 D5 定理，再把登记责任留给后续 agent 或审计者。交付须完成登记，或按下款「登记受阻的交付边界」关联 issue 并明确披露审计未完成。已有 Reg 源码、成功登记、证明与机器状态保留，未完成登记不得冒报 `declared_validated`；Lean kernel、`sorry`、`axiom`、冻结及其它现役检查照常执行。第 3.2 条的数学判形、逃逸见证与准入依据以及第 3.3 条的用途规则独立适用。

**登记的模板契约**：带类型的 `Contract.Registration` 必须以 `readout` 字段指明所用的已 enroll 模板，模板由 `Contract.TemplateEnrollment` 声明；判官只核对这一条声明的 enrollment 判断(E1–E8)与编译产物证据,绝不替登记去搜索或猜测模板。模板是内容面数据,不是判官;判官不为某个语料模块放宽文法(第 3.4 条允许表原则)。
**delta 律**:判官只评估候选相对受保护基线**新增、字节变化**的 `Reg` 模块里的登记;另按 SL-031 的 changed/first-pin D5 选择源识别新增公开定理,只到其源码所有者的镜像 `Reg/D5/<同路径>.lean` 及该镜像显式 import 的 Reg 模块找登记,不读取 D5 的登记 payload;已在 git 里的登记**不读、不判、在任何层(加载器、读者、规则)都不因它失败**。整工件完整性检查(报告的 canonical 字节、内容寻址、封套 schema)仍是全局的——它们守 producer 的工件,不守登记。被选中的登记:未声明 ⇒ `DTR-Undeclared`;声明了但未解析/证据缺失、畸形、不一致或无有效证书 ⇒ `DTR-Evidence`;声明且验证通过 ⇒ `DTR-Declared`;新增公开定理无登记 ⇒ `DTR-Unregistered`(下款)。判词名单封闭为这四个,无别的名字;**四个判词全部为 Observe(告警)**,判官只收集登记状态、不阻断准入。判官的改动权限收归 #5214 登记即程序线,其他 lane 不改判官、只提供告警读数(τ=0 owner 2026-09-20 裁决,原话「把判官从block 改成warning … 把改的权限全部收到你这边来吧, 否则太乱了. 你只要收集他们的warning就可以了」)。
**反驳 result 豁免**：D5 `utility` 头中 `basis=refutes` 所指的 result 定理不要求四槽逃逸登记，不计入登记完成标准，也不产生 `DTR-Unregistered`；同模块其它新增公开定理仍按原标准。SL-031 的用途准入继续核对 result 是具名 claim 的闭合否定，kernel 与公理检查不变。result 按 utility 的同一选择器解析：在指定编译模块内恰有一个 included 声明的名称末段匹配，豁免取该声明的实际全名，支持任意命名空间及无命名空间；缺失或歧义选择器不产生豁免。
**登记完成的证据标准**:上述 delta/first-pin 选择中的 D5 源模块若声称完成登记，须有忠实的登记证据。登记完成须提交其源码所有者对应的 `Reg/D5/<镜像路径>.lean`,每条审计目标至少一条 `declared_validated` 四槽记录,并带已编译的登记证明及当前 binding evidence。D5 内容模板若本身新增公开 `theorem`/`lemma` 声明也在此范围内;`Reg`、`Interface`、`Impl` 中的 helper 声明不是 D5 源声明,不会递归产生新的 Reg/D5 审计目标,但仍执行其现有 kernel、`sorry`、axiom 检查。CI 绿、任何 `DTR-*` warning 或仅有告警收据都不能视为登记完成;登记缺失、无效或所需证明缺失即审计未完成,按下款 issue 路径继续数学开发与交付。它不是历史全库回填要求,不改变 DTR 四种 Observe 或 delta-only runtime,也不改变 judge ownership。登记证明属于审计证据,不取得数学 GID、Scribe、deposit 或 utility 义务。
**登记受阻的交付边界**：登记缺失、无效或受阻时，须新建或复用 issue，写明原定理、具体模板缺口或失败判词与读数、缺失证据，并在交付中关联 issue、如实说明审计未完成，继续数学开发与交付。不要求穷尽编码、反复重试、另开登记修复 lane 或另行豁免；本款优先于第 5.4/5.5 条对登记问题的即时修复要求。不得为使登记通过而修改判官（E1–E8、inspector、判官 Interface/Impl 包或 `tools/**`），不得硬套错误模板、削弱原定理或新增 bind-only 包装。issue 不是证明、`declared_validated` 或新的机器状态。
**依赖族源绑定 API**：`DependentFamily.realize` 由带类型的 `Contract.TemplateEnrollment` 登记；`Reg/Support/DependentFamily` 提供共享 enrollment。原源码镜像使用 `def x : Contract.Registration … := {…}`；直接 `realization := .source …` 登记必须设 `familyRecord := none`，完整的带类型 `DependentFamily.Registration` 证明保留在 `realization` 中，并提供合法的已 enroll 模板 `readout`、`sourceSelection` 和 `continuation := .unknown`。非空 `familyRecord` 仅用于 spec A5.3 明确的既有有限 catalog / `LegacyPrimitiveRealization` 适配器，须配套有限 realization bridge，不用于直接源声明。选择器只定位 compiler 原陈述的坐标与实际读出位置；机器核对作用域、依赖闭合、逆映射、完整陈述重构与 rigid universes，kernel 核对等价 bridge、actual 正律、全族干预、固定其它读出/锚的敏感性及 actual 观察依赖。有限角色不要求有限参数、State 或输出；退化纤维可保留。具体契约与当前限制见 spec A5.3；不能据 API 的存在冒领未编译案例。
**模板归属**：优先复用合法模板；现有模板无合法归属时，由 D5 内容所有者新增有意义的参数化数学模板，在 `Reg/Support` 完成共享 enrollment 后用于对应镜像。数学所有者已冻结时仍按其 Reg 镜像登记。不要求历史回填,不设新债务账本、兼容开关或宽限期。不得为了制造审计目标新增 bind-only D5 包装;复用既有定理或模板且没有新 Lean 声明时不产生人工审计义务。
**四槽登记的有效性标准**：**选中 D5 源模块中**相对受保护基线新作者的每条公开 `theorem`/`lemma` 声明,除指定反驳 result 豁免外，登记完成的标准是有**至少一条** `declared_validated` 四槽登记。同一定理可在多个舞台登记多条逃逸路线,不判完备性或自然性。`Reg`、`Interface`、`Impl` 的 helper 声明不属于该 D5 author target,不会递归产生 Reg/D5 审计目标,其现有 kernel、`sorry`、axiom 检查照常执行。四槽各有机器消费者:

- **原来逃逸在哪里**:`escapeFrom := some <term>` 指明常量或 binder 类型;检查其在 elaborate 后的定理陈述中出现,并与闭合舞台 State 所代表的对象作身份核对,不搜索。
- **把逃逸怎么处理**:`readout := some <已 enroll 模板应用>` 由现役 DTR 的 E1–E8、精确提取与编译产物证据核对;模板选择遵守本节模板契约,不为语料放宽判官。
- **出来什么新信息**:`realization` 中的带类型 `<桥>` 核对原陈述、闭合 Law 和实现参数;既有 `LegacyPrimitiveRealization` 等价桥继续有效,`EscapePrimitiveRealization` 只要求陈述 ⇒ Law,但强制有效 variation·sensitivity,否则报 `dtr.forward_bridge_requires_sensitivity`。契约实现保留精确 Law 检查。
- **新信息在哪里继续逃逸**:`continuation` 是闭合舞台上具名 `LayerChain` 的 `EscapeResidualWitness` 值、`EscapeResidualEmpty` 证明,或`.unknown`。前两者核对证书声明、类型及链所属舞台,内核检查 membership/empty 证明;判官不求值证书。`.unknown` 只诚实标记残余未知,没有证书,不证明不可判定性或残余无穷/不可穷尽,也不能替代必需的 realization bridge、variation/sensitivity 或其它 binding evidence;只要其余证据有效,显式 open residual 仍可构成完整登记。

登记在 Reg 所有者内声明，编译类型为 `Registration`、`TemplateEnrollment`、`RootCatalog` 或 `Seal`，数学字段由 Lean 编译器检查。判官读取编译后的构造器树或常量引用；需要计算才能取得的值具名报「无法解码」。判官不检查登记的源码写法，Reg 与实现包的依赖禁令由 `REG-IMPLEMENTATION` 执行。选中登记缺任一逃逸槽为 `DTR-Undeclared`,证据不成立为 `DTR-Evidence`,新增公开定理无至少一条完整有效登记为 `DTR-Unregistered`,完整验证为 `DTR-Declared`(含 `escape_from`/`escape_continues`/`bridge_kind`);四者均为 Observe(告警)。这四名封闭。报告复用由编译依赖 trace、utility 输入与报告格式标识决定，复用验证器只查结构与工件自身完整性，不以重算当前文件摘要判 `DTR-Evidence`；提取语义或报告格式变化按第 10.4 条更新报告格式标识。新旧公开定理只按同路径 base 字节中的同名公开 `theorem`/`lemma` 判定,只读数据、不执行 base。`private`、internal-detail、`def`、具名 `instance`、`example` 和机器伴随名豁免;源文件显式写出的伴随后缀定理不借后缀豁免。已知边界:匿名命题值 instance 在报告中与 theorem 不可区分,本门不修复该报告限制。
**声明工程与依赖方向**(τ=0 owner 裁决):逃逸声明是关于数学的元数据,不与定理混放。D5 包只放数学与内容层的舞台、模板、记录类型,只依赖 Mathlib,不 import 判官,也不 import 声明;判官是两个各有 manifest 的 Lake 包——接口包(契约类型、Sort 值索引族及其 D5 数学依赖)与实现包(E1–E8、各 gate、评定与证据),实现依赖接口;声明住在第三个包 `Reg`(自有 lakefile 与 manifest),只依赖 D5 包与判官接口包。判官实现与 `Reg` 均依赖接口；实现测试与分析消费者住在独立下游宿主包，依赖 `Reg` 与实现。D5 不依赖接口、实现或 `Reg`。`D5/<路径>.lean` 的定理,其声明写在 `Reg/D5/<同一路径>.lean`;目录根、seal、共享 enroll 是 import 这些叶子的 `Reg` 模块。`Reg` 契约可携带与原始舞台、目标、实现、束及目录索引绑定的数学义务；Lean 内核在 Reg 编译期检查这些义务的类型、闭合性与证明项。有限 variation、逐槽 sensitivity、source 族义务及 seal lowering/triviality、closure membership、catalog 冗余性和 kernel collision 的数学义务由契约承载，判官消费编译后的字段，不在报告期新造证明或复核这些数学命题。缺证、未知、缺项与不支持的证据保留为可编译的提交状态，不取得数学有效性。报告期对编译字段执行完整结构评定，包括模板 E1–E8、证据、各 gate、join、独立快照与 seal 目录及完整有序向量；伴随名仅是报告数据视图，不安装声明。纯计算可比较编译项并展开有限投影，不执行输入代码，也不取得内核证明权威。契约输入本身须能从构造器树与常量引用解码，认不出的输入以所在模块、声明名与原因具名失败。全 Reg 包(含包内任意 lean_lib/lean_exe)的传递 import 闭包不得含实现包，package require/defaultTargets 同受结构门约束。判官在报告期通过 Discovery/Decoder 按精确类型发现编译后的条目，不读取 recorder 环境扩展或执行登记代码。`Reg/Catalogs/**/RootCatalog.lean` 恰有一个 RootCatalog、无 Seal；同树的 `SealedCatalog.lean` 恰有一个 RootCatalog 和一个 Seal，根 ID 为所在模块，其余模块不得含这两种结构条目。根清单先由 Reg import 闭包和路径确定，expected 只取自 RootCatalog。判官实现改动不使任何 Reg/D5 `.olean` 失效；整份有效报告复用，只有新增或改动的登记交给新实现评定；契约接口变更须同一次交付迁移全部用法、删除旧路径，由编译依赖自动重评，不做历史兼容；不设模块名清单;可复用现役通用缓存中的编译产物与报告工件,复用条件服从第 10.4 条;不得加登记专用缓存或新鲜度机制。delta 判官仍只判改动、只告警,选择域含改动的 `Reg` 模块,新公开定理按路径到镜像 `Reg` 模块里找声明;`Reg` 模块进报告模块清单,报告复用遵守第 10.4 条的编译依赖 trace 与报告格式标识。冻结的 D5 模块可为迁出声明而编辑或搬迁,数学陈述与证明不变,pin 由 canonical writer 重钉。SL-001 禁止新增 D5→判官/`Reg` 依赖边；基线存在债务时，候选边集须是基线边集的子集，改动带债模块须严格减债；基线无债务时，同一规则执行全树禁令。sidecar 命令及跨模块 overlay 读取没有现役路径。

`reportInspector` 与 `compiledJudgeTests` 的传递 Lean import 闭包不含 D5、Reg 或 Mathlib。原生程序只静态导入无数学依赖的契约基础类型；数学契约头使用全限定常量名，运行期由现有 RawArtifacts 读取接口、登记与数学的编译产物。判官测试从实现的编译表达式枚举契约常量名，逐个核对接口编译产物，并检查两个程序的实际导入闭包。根 `make compiled-judge-test` 通过 `Meta/compiled-judge-test/mise.toml` 和 `.config/mise/conf.d/compiled-judge.toml` 固定独立判官运行时与驱动，经 `make lean` 构建测试库与程序，再运行判官和 typed-capacity 测试。缺任一配置时停止。测试库目录闭包包含 `LeanInformationAuditRegTests/Fixtures/CompiledInputs.lean`，其 imports 是运行期被检 Reg 输入的构建登记处；fixture 产物及其依赖由 Lake 构建，入口不手抄 Reg 模块表。被检数据不成为程序的原生链接依赖。缺失产物、未知常量或不符结构保持具名失败。

`Reg` 包准入规范见 [仓库规范 A5.6](docs/develop/spec/golden-ledger-repo-spec.md):声明 Lean 文件进入报告与 kernel/axiom 检查,不承担数学 GID、Scribe、header、deposit 或 SL-031 utility 义务。包配置属 judge 面,声明源码属 content 面。
**现役报告读取边界**：生产报告的所有模块均由 `RawArtifacts.Store` 读取编译部件，不建 Environment、不初始化扩展、不调用 elaborator、Meta、类型检查器或内核。判官只对编译产物中的声明、常量引用和契约构造器树做有界计算；需要求值的契约值、缺件、未知格式和读失败按具名 `contract.decode_failed` 或原始读取错误失败，不回退旧路径。契约中的数学义务在 Reg 编译期由内核检查，报告期不新造或复核证明。seal 保留非退化、bundle 非空、逐登记 lowering/triviality 与 closure membership、catalog 冗余性和 kernel collision 的数学义务，由 Reg 编译期内核检查；判官核对 seal 的 arena、catalog 与完整有序 unit vector 恰好对应导入闭包内的登记，不输出计数、状态划分、primitive 或角色桶统计。utility 关系逐字核对 claim 类型为 `Prop`、result 类型为 `Not claim`，不展开定义、化简或使用 Reg 证书。
*成熟锚*:显式优于隐式、delta-only 门先立后补账(第 6.2、6.4 条)、允许表判官(第 3.4 条)、数学真值冻结与独立声明包(第 1.3 条)。〔守护:**硬(告警)**·`DeclaredTemplateBindingRule`(SL-031 派发)判选中模块的登记与新增公开定理,四个判词均为 Observe、不阻断准入,效果由变异测试钉住;**软**·模板对登记的忠实性(是否真是该定理的读出)与「新模板而非硬套」由内容评审判;不可 lint 不豁免〕

### 3.10 陈述取最强的正确形式

**陈述的取舍只看逻辑正确与强度：在正确的陈述里取数学上最强的一个；准入仍按第 3.1–3.3、3.7、3.9 条。**（τ=0 owner 原话「只要是正确的逻辑就可以」「用数学上最“强”的表达」）表述的取舍不提交人裁决，按本条由证明与评审决定。

- **最强的含义**：假设取最弱，结论取最强；逆向或完全分类成立且在本交付内可证时，陈述等价或分类，不停在单向蕴含或存在性；常数、界与定义域取证明所及的精确范围（域、维数、完备性、紧性、连续性、分离性、有限性逐项核对）。强弱按蕴含判断：来源陈述为真时，新陈述须推出原陈述；更长、更抽象的措辞不等于更强。目标是来源陈述加上本交付内可证的加强——删去多余或可推出的假设、已在手的逆向、精确的常数与范围；需要新机器或超出预登记判据的加强另作新候选（第 3.6 条）。两个可证形式互不蕴含时都陈述；只证得其一时在 Scribe 正文记下另一方向。
- **多余的假设要删**：陈述与证明都不使用的假设、实例参数或绑定变量，以及可由其余假设推出的假设，交付前删去。保留的假设在 Scribe 正文说明必要性，给出去掉它就失败的例子或理由；未经编译核对的例子照实标注（第 2.4 条）。
- **来源有误时取最接近的真命题**：来源陈述为假或言过其实时，给出反例或缺失的条件，陈述并证明补上最弱的充分条件、或把结论改到恰好成立之处的真命题；不为迁就来源证明更弱的命题，也不把假命题改写成空洞为真的形式。外部具名问题的结算仍按第 3.2 条逐字结算或按第 3.4 条 `Not claim` 反驳，其最强的正确替代按第 3.6 条作为新候选另行立项。来源正文的更正由其所属仓库按自己的规则落地。
- **修正先登记，再继续**：预登记之后改变陈述——包括实施中发现可加强——先在该预登记 issue 上记修正（新陈述、与原陈述的蕴含关系、失败时的回退），然后继续证明，不等待答复；更强形式被证伪，或按预登记的停止判据证不下来时，交付已证的形式并记下障碍。陈述修正后重做同一交付的第 3.9 条登记、utility 头与报告；已冻结的较弱陈述保留（第 1.3 条），其加强按第 3.6 条作为新候选、以新声明交付。
- **不豁免既有条款，也不制造新靶**：最强形式若只是既有冻结或钉版上游结果的实例化、投影或规范化，仍是 bind-only（第 3.2 条），直接引用而不新增声明；来源已被既有冻结声明或钉版上游覆盖时按第 3.2 条复用，不因可加强而转为新靶，更强的形式只能作为第 3.6 条的新候选；原陈述成为更强定理的特殊情形时，不另立无消费者的推论声明。为一般性引入证明路径上没有消费的抽象层不算加强（第 4.8 条）。
- **评审逐条查强度**：冻结前评审与三席评审对每条公开陈述回答「哪个假设可去、哪个结论可加强」，能便宜验证的在探针里验证，并记下检查过哪些加强、判为本交付不可及的理由；本交付内可证的加强没有做，按缺陷打回。

*成熟锚*：最弱前置条件与最强后置条件、充要条件优于充分条件、精确常数、反例定边界。〔守护：**软**·强度与必要性由实施与评审核对；Lean 的未用变量检查只报部分未用的具名绑定，不构成「已最强」的机器保证；本条不新增判官。〕


## 4. 结构、递归归属、投影与消化

### 4.1 程序与数据的递归归属

**唯一真源,程序/数据递归分离**:每物只有一个权威定义处,下游皆投影且不作依赖骨骼(第 4.3 条)。程序=harness=治理者,数据=被治理投影;本层程序又是上层数据:引擎治理规则,规则治理内容,Lean 证明治理命题真值,Scribe 定义治理 md/pdf。上级程序服务下级程序(其数据),递归至 τ=0 人类可信 bootstrap,顶端 Gödel `open`。改真源即改程序,按 τ 付成本;改投影只重发射,≈免费。程序/数据边界、内化塔、成本塔是同一递归的三面,τ 度量距哪一级程序多远。

### 4.2 算法地址、当前形态与数据居所

**地址由算法算出,不开会。** GID 是规范地址(F 层为字面路径),地层由 import 偏序算;桶满只裂不迁,历史只追加。算法地址使并行贡献不撞址。
按 `method.host-tools`，格式、规则、词表和语料在一个 PR 中全量迁移并机器验证。禁止保留旧格式双读、历史别名、祖父条款、待晋升隔离区或弃用存根。Chronicle、冻结账本和 SPEC 修订属于现役审计链，过程材料仍依第 2.10 条处置。
**数据居所律**:harness 在 `tools/`,测试在 `tools/tests/`;程序集目录(`tools/StrataLint.*/`、`tools/tests/*/`)源码只许类型/逻辑/loader/writer/测试等程序,整个 `tools/` 保护面不得住 `kind=data`。判例、常数、目录条目、文档等声明实例须在程序目录外的数据位(`Blueprint/**/*.scribe.cs`、顶层 `Golden/`、`Meta/{FILEMAP.toml,domains.yaml}`、`Library/`、`Evidence/`、`D5/*.lean`),或测试项目内部的合成 fixture(非 canonical 数据)。类型/schema 留程序集,实例集合移出;类型内封闭字母表(S0–S4、PLANE)可写死并加一处锚定测试。数据文件的 parse 是 harness,须 fail-closed loader+schema。内容不因重要而进入 SL-022;golden corpus/判例住顶层 `Golden/`,由 strict loader 守。
**停用边界**:`Meta/StrataLint/` 旧位置不复存在,保守扩展重放/C0/证书机器已退役。当前 SL-008 只判成员状态与当前树一致,无历史单调判官(第 1.3、4.7 条)。
*成熟锚*:SSOT、事件溯源、内容寻址、mathlib 治理、trunk-based 单版本、expand–contract 必收尾、git 历史库、config outside binary、资产/引擎分离。〔守护:**硬+软**·GID/地层/词表/文件头由 lint 判;兼容垫层靠评审,识别即拆〕

### 4.3 依赖骨骼与叙事真源

包依赖方向为 D5 ← judge ← Reg（箭头指向被依赖者，Reg 亦可依赖 D5）；SL-001 以受保护 base 的 D5→judge/Reg 边集为只缩不换的债务，新增边拒绝，带债模块字节变化须严格减债，债务清零后同门自动判全树。
**骨骼=依赖偏序**:import 只向下,逻辑严格无环;叙事可有环但不承重。文档/书/论文是图的投影,不得反定结构。叙事 canonical 源为类型化 AST(Scribe):Blueprint/Papers 由 C# 定义发射,md/PDF 是产物;引用按类型在构造期解析 GID,不用已废除的行号位置锚。
**让 DAG 显示真实关联。** 按 `reuse.search` 和 `owner.canonical` 复用已有类型、函数、定义、引理和定理。

- **私有可见性须为实际复用让路**:仓内可复用代码或定理因 `private` 无法调用时,应在原定义处改为 `public` 或语言对应的公开形式(Lean 去掉 `private`,并按所在模块的导出规则公开),同步调整必要的类型可见性和调用点。不得复制实现、另写同义证明或增加只作转发的包装来绕过可见性。
- **共享内容归入共同依赖**:原位置无法在既有分层下供多个消费者调用时,将共享实现或声明提取到各消费者可合法依赖的公共模块,原调用方也引用该处;保持第 1.2 条架构边界及本条无环方向,不为复用引入反向依赖或循环。
- **依赖须在活路径上成立**:代码调用应实际使用已有实现,证明项应实际使用已有声明,使调用关系与证明依赖共同呈现成果间的 DAG 关联。仅写引用说明、添加未使用的 import 或堆叠别名不算复用;定理应用仍遵守第 3.1、3.2 条,公开化本身不算新增数学内容。
- **公开化须验证消费者**:保持原实现语义、定理陈述与假设,验证受影响的调用方和证明;涉及既有冻结声明身份时,沿现役迁移与 canonical writer 路径维护冻结状态,不得手改状态片或借公开化撤销冻结真值。

**理论输入仅参考,Lean GID/声明唯一权威**:理论卷章节/定理编号会漂移且不受机器治理,不得反向绑定形式化工件。理论引用只作 provenance,机器验格式不验编号;发射文档的定义/定理号由 Scribe 从形式 AST 的序/依赖位置生成,不抄理论号。
*成熟锚*:DAG、DRY、依赖倒置、承重/装饰分离、formalization-first、文献与结构之别、自动编号。〔守护:**硬+软**·SL-001 守向下 import,Scribe 类型化 GID+评审守真源边界,编号由发射生成;充分复用、公开接口与活路径真实性靠评审,不冒称已有机器复用判官〕

### 4.4 真源、生成程序与投影判据

**harness 只守唯一真源与生成程序,不守投影**:真源可为程序或数据(递归见第 4.1 条);`投影=f(真源)`,f 与真源受守后,重复治理投影无新增信息。
**投影判据为四项 AND**:①producer 受 harness 治理;②完整声明的输入闭包受治理且保留;③由该 producer/闭包可逐字节无损重建;④无独立 policy/oracle/history authority。全真才是投影,不得进保护面或触发保守扩展门;未知/外部依赖 fail-closed 为非投影。重算比对(如 `emit-check` 双重建)只验③,不证明闭包完整或无独立权威,也不是治理。ledger(append-only 审计真源)、certificate(信任根)、source 均须守,此为非穷尽例。
**消除守错投影的机器**:先问补偿代码是否只因误守投影而存在,若是就删守卫,无需先删投影文件。单文件可留 tracked 人读快照,不承真值;消费者由 producer 现产喂,陈旧快照不影响判决,重跑 emit 即更新。投影冲突分类器、自动重算链、FIFO 租约、freshness 仪式(含治理投影的 emit-check 比对)、字节钉定必须删除,不能因文件仍在库而保留。**消费数据不是守卫;只守镜像/工件存在的骨骼断言(如 SL-004)不是守内容**,两者不在上述删除之列,存在性另判。
*成熟锚*:可复现构建、CQRS 可重建读模型、cache 非真源、引用透明、Ashby 必要多样性。〔守护:**硬+软**·分类器判四项合取及未知/外部依赖 fail-closed,重算验逐字节重建,保护面判定禁止纳入投影;FILEMAP `kind` 承载分类,strict loader+评审守其真实性〕

### 4.5 投影分区与变更单元

**投影按真源变更分区分片(merge unit ≤ mutation unit)**:聚合独立写集合会制造合并冲突;tracked 投影路径分区不得粗于输入变更分区,即 `改一个输入单元 ⟹ 只改一个投影文件`。
**推论(逐条可机器判)**:①**禁止提交跨分区聚合物**——全局计数、跨分区 join、manifest、index、目录 digest,它们**每次必变**,留一个就足以让整条律失效;②这类聚合一律**按需现算到 stdout,不落盘**(它们是查询,不是工件);③**每片只依赖它自己那个分区的输入**,片内不得写入依赖其他分区的字段,否则耦合只是从路径退回内容;④分片的**内容地址必须绑定其分区键**,使一片的字节不能被重放到另一片路径下;⑤**分片键由 producer 从输入键派生,不得手写清单**——否则新增一个分区就要改 harness(第 4.9 条商余结构之病)。
**分区判据**:合规与否只取决于**权威输入的独立变更单元数**,**与输入文件数无关**——一个输入文件里可以装很多个分区。变更单元由 producer 从权威输入的**稳定键**派生:若某键对应的内容能在不改动其他键的前提下被权威校验器**独立接受**,该键即一个变更单元。
**只有**当键提取结果恒为一项,或存在**机器校验的跨键原子约束**使任何合法变更都必须整体更新时,单文件投影才合规。**机器判据**:producer 须暴露确定性的 mutation-key 提取;对每个能独立通过权威校验的**单键变更夹具**,重放 producer 后 **changed tracked projection paths 的基数必须等于 1**。
**还须查第二层**:producer 的 attestation/输入哈希若覆盖**整个**输入闭包,则任一输入字节变化都会重写全部输出——那是**现状违律的证据**,也意味着分片时必须把 attestation 改为每片只绑该键的最小依赖闭包,否则**名拆实聚**。
**不得**把具体仓库路径写进本条当作永久豁免:成员数会随数据增长,「恒为一项」不能由某次样本永久担保——**举例只用于说明判据,不构成对某文件的赦免**。
投影分区的反例与开放违例见 SPEC §11.28（CLAUDE.md §4.5）。
**自查**:为投影造冲突分类器、自动重算链、租约排队或 bot 回写时,先检查 merge unit 是否大于 mutation unit。
*成熟锚*:merge unit ≤ mutation unit、分区键与写热点(数据库分片)、CRDT 之「让并发写不相交」、细粒度构建产物(Bazel per-target output)、「不提交生成的聚合物」、单写者原则(single-writer principle)。
〔守护:**软+硬投影**·「分区是否与真源对齐」不可 lint,靠对手官评审与本条;硬投影=聚合物不落盘与分片键派生可由 FILEMAP 的 glob 条目 + 目录闭包谓词机器判,「改一个分区只碰一片」写成具名的 changed-path 交集测试〕

### 4.6 run-local 投影的归宿

**run-local 投影不入 Git 索引**:FILEMAP 声明的 run-local 产物按需现算。分片只缩小冲突面,出库才消除该族的合并冲突面;tracked 投影仍属 merge unit。`FILEMAP-RUN-LOCAL-TRACKED` 对声明为 run-local 的产物回索引报红,声明是权威,树须服从。

### 4.7 生产链、冻结与消化状态

主仓通过 `make deposit GID=…` 核验目标模块与 Blueprint 镜像并写入 `Golden/Frozen/state/**`。主仓提出数学陈述和编译证据，理论仓默认读取主仓 `dev` 分支上目标模块的冻结状态片，按声明名登记覆盖，并自动记录来源提交。检索、摄入、拆分、结算和归档均在[理论源仓](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev)执行。

- **冻结态(真值侧,二值)**:`Golden/Frozen/state/<module>.lean.json` 存在 ⟺ 已冻结,这是当前成员身份的唯一判据;删除状态片是合法的成员变更,不产生判词,不改变已验证陈述的真值(第 1.3 条)。SL-008 检查状态片路径、闭键 schema、模块存在与 Closed、pin 和声明清单同当前报告一致,pin 改变以 `FROZEN_PIN_CHANGE` Observe 点名;历史由 git 记录,无历史只增判官。

### 4.8 生长、抽象与容量压力

**生长自相似,裂由压力。**
**不预建空壳**;抽象只在第二个实例或已证实的压力出现时才上收(通用证明成立才归 `Metallic/`,跨族定理出现才归 `Moduli/`,桶超限才 split)。目录随首个真实工件出生。
**文献笔记上限**：`Library/**` 下新增或修改的 Markdown 文件全文不得超过 3,000 行，空行计入，末尾换行符不额外计一行；超出时拆为独立笔记并以引用衔接。SL-003 检查新增路径（包括改名、复制的目标路径）与修改路径的候选全文，不追溯未触及的已有文件；目录容量规则照常执行。
**数据文件豁免行数检查**:JSON(含 JSONL/NDJSON/JSON5/JSONC)、YAML/YML、TOML、CSV/TSV、XML/TRX、Base64(`.b64`) 均不受 SL-003 文件行数软硬上限约束,扩展名不区分大小写;根目录 `CLAUDE.md` 也豁免文件行数软硬上限;目录容量仍按既有规则计算。
*成熟锚*:YAGNI、演化式架构(evolutionary architecture)、比例约束(不把局部事实立成普遍法)。
〔守护:**半硬**·SL-003 容量阈机器判;「不预建」靠自觉+评审〕

### 4.9 商余结构与代表元

**harness 存规则,不存代表元**:它是商集函数 `H: X/~ → 判词`,只编码共性;改一个实例若被迫改 harness,其中就存了数据而非结构。成员应以目录闭包+具名 entrypoint 等规则定义,用单个派生 digest 吸收实例变化,不手抄地址表。旧 `TOWER.yaml` C0 手列 `(path,git-sha1)` 并对实例变动征收仪式成本的机制已 inactive。无共性不必造 harness,否则只是数据副本。
*成熟锚*:商集/不变量、声明式规则、glob 构建图、DRY。〔守护:**软+硬投影**·schema 可判实例表与规则+派生 digest,成员规则适切性靠评审〕


## 5. 协作、产地、独立性与自主推进

### 5.1 通信即工件

**通信即工件**:协调经库内 PR/issue/工单块/卷宗/判词,禁库外旁路;未见于工件视同未发生。工件只留第 2.10 条允许的结果,不保存协调过程。
*成熟锚*:审计链、不可否认性、异步书面协作。〔守护:**半硬**·门官查溯源 H9、禁库外信道;未见即未发生靠纪律〕

### 5.2 工件产地与独立性披露

**工件自报 skill、生产者与混合方式;未披露的独立性视同不存在。** 每个 PR/issue 正文顶部必载三项,缺项即不完整:

- **skill 上下文**:实际调用名,或“无 skill,主循环直接实施”。
- **载体/分工**:各承重产出的生产者,实施席与评审席身份、是否同模型族;同族不冒充多样性。
- **混合方式与核验范围**:并发盲评或串行、approve/reject/abstain 票数、分歧裁决结果,哪些由 orchestrator 亲验、哪些转述席位自报。只报这些结果,不留评审对话或过程副本(第 2.10 条)。
判据是能否复算独立来源数,不是出现模型名。恒定 `Generated with [Claude Code]` footer 只标开 PR 载体,不抵产地;未亲验须标席位自报,不写成读数。abstain、载体失败/回退、私有池导致缺席须披露实际布局变化。单点合法,留白不合法;“无 skill、零评审席、单点自查”是合法取值。
**会话 ID 供恢复**:三项之外,正文顶部同处写创建该 PR/issue 的宿主会话 ID 及恢复命令——Claude Code 取环境变量 `CLAUDE_CODE_SESSION_ID`,以 `claude --resume <id>` 恢复;codex 取 rollout 文件名 `rollout-<时间>-<UUID>.jsonl` 中的 UUID,以 `codex resume <id>` 恢复。其后接手并更新同一 PR/issue 的会话追加自己的 ID,不覆盖前者;承重席位的会话 ID 可随载体/分工栏列出。会话 ID 只是宿主本地的恢复指针,不附转录、日志或会话内容(第 2.10 条);会话已清理或在他机无法恢复时照写,正文结论不得依赖恢复会话才能读懂。
*成熟锚*:SBOM、author contribution/利益冲突披露、Co-Authored-By、CONSORT 盲法披露。〔守护:**全软**·内容真实性不可 lint;正文检查后可改,存在性也无硬投影,strict/required check 补不上。不得改载体为 commit message:评审/裁决/亲验普遍在提交后且覆盖不到 issue。PR 可有 advisory 存在性提醒,不进 required;issue 只靠评审。唯有快照不可变绑定 HEAD 且后续编辑使门失效才可称硬投影,当前无此机制且不为此新建(第 7.10 条)。旧“存在性硬投影、当前无 lint”承诺 inactive,撤销从不存在的检测承诺不触第 7.8 条红线。检查后改正文即保证的反例;不可 lint 不豁免,缺产地仍违规〕

### 5.3 issue 留痕的判决节点

**凡最终合入 `dev` 的变更，实施前必须新建或补齐对应的 issue。** 直接向 `dev` 提 PR 和经集成分支回流均适用。issue 须写清现有问题、实施方案和可核验的验收条件，并用 ASCII 图画出相关组件或流程在变更前后的关系。语言自选。最终 PR 引用该 issue，合入前逐项核对本次交付的验收条件。

按 `collaboration.github-contribution` 写明问题、影响范围、处置和验收结果。正文顶部按第 5.2 条披露产地，保留最小复现、关键读数、阻塞判词及持久证据链接。删除本机临时路径、重复说明和过程流水。审计和预登记保留规定的声明、精确陈述、来源、必要证据和结算判据。

**复杂研发任务。** 跨组件、上游联动或需要多项独立验收时，在实施前建立可核验的路线图。普通查询按第 6.1 条处理，单一改动仍遵守本节的立项要求。

1. 先复现问题，核对实际使用方、现有规范、预期与观察、约束和不在本次范围内的行为。把目标写成可观察的验收结果。
2. 从最终验收倒推采用、交付、测试、实现和设计的前提。用父议题组织范围，为可独立验收的工作建立 GitHub 子议题，另列必要阻塞关系。画出变更前后的职责、数据流、接口与失败去向，比较可行方案，说明安全、兼容、性能、迁移和回退。
3. 每个子议题及每项验收框写明负责的外部专业技能、执行者、输入条件、预期结果和证据位置。按职责实际使用技能，缺失时标明未验证范围。独立任务可交给同一工作区的 Heca 专家或 sshx runner 并行处理。实施和评审隔离，遵守第 5.6 至 5.11 条及具体任务的席位要求。
4. 按影响范围在本地覆盖完整功能、故障和恢复路径。涉及成本时在可比的输入、机器和缓存下测量性能。若固定版本违反既有上游约定，用最小复现直接到负责仓修复，核对修复版本后回到宿主复验。权限或能力缺口依第 5.9 条处理，形式化交付仍遵守第 1.2 条。
5. 逐项核对证据后勾选。各子议题满足自身条件即关闭并回读状态。涉及交付的验收按第 6.1 条核实合入和首次推送，全部范围满足后由交付者自动关闭父议题。未完成项保持开放并写清缺口。

**接手 issue 后及时维护该单的当前判决,不让已证伪正文继续误导。** 更新时点:①实施或派席前认领,给当前认识与处置方向;②推翻已有读数/前提时立即纠正,此项优先级最高;③根因落定;④选定处置路径,保留必要排除理由;⑤触及冻结面/收据/保护面/账本 append 等不可逆物前;⑥结案给 PR 的 MERGED 状态与合入 SHA(第 6.1 条)。
判据是外部读者能否复核当前判断;评论须有新读数或新判决,无新信息不评论,“正在看/稍后回来”等进度播报不写。产地沿第 5.2 条,不另立格式。评论是输出非请示,写完继续,不等回复。
*成熟锚*:公共当前状态、claim-before-work 防重复劳动、判决及时纠正。〔守护:**全软**·评论可改删,接手时刻又无 commit/PR/check 可钉,不为此造门(第 7.10 条);靠对手官与第 5.10 条反思,不可 lint 不豁免该更新而未更新〕

### 5.4 遇题即解与实施让渡

**遇题即解,立案不等于处置**：纯消化一致性偏差按第 1.2 条简注，不触发本款的立案和实施要求。任务范围包含仓库修改时，其余问题在既有单更新或立案后，随即按第 6.1 条先复用适合任务的 linked worktree，仅在需要隔离时创建，用 `/sshx` 或按第 5.9 条直接实施，经 PR 落地；不得以“已提 issue/等回应”为完成态。仅阅读、调查或创建/编辑 GitHub issue 的任务按第 6.1 条使用主检出或合适的现有 worktree，不要求新建 worktree，也不据此扩张为仓库实施任务。
**让渡仅限**①对方已认领且有实测读数或在飞 PR 证明在动;或②唯一真源明确属对方,自己动手会造第二真源。让渡仍写被堵面与恢复动作;对方停滞即在单上认领收回。默认先动手,发现上述条件再让渡,不先设等待窗。
*成熟锚*:fix-forward、owner-until-handoff、patch 随 issue。〔守护:**全软**·及时动手靠评审/反思;硬投影=需仓库实施的立案处置计划须有相应 worktree/PR 或让渡依据,否则属冒领〕

### 5.5 目标阻塞与最小 hotfix

**目标途中遇阻及时 hotfix,不要等。** 本款对基础设施的最小修复优先于第 5.4 条立案、第 7.11 条权限外转向与第 5.9 条等灯亮;无论阻塞属谁的面,默认当场修通,立案并行。“已立案/等裁决/等对方/等定时任务”都不是完成态或停摆理由。本款不扩张内容语义裁决权,也不把缺失搜索能力说成可用。
**四项边界**:①仓库修复按第 6.1 条先复用合适的 linked worktree，仅在需要隔离时创建；只读调查按第 6.1 条使用现有检出。PR 直接对 `dev`,走全部 required checks;不 admin、不改预算掩盖、不降检测。CI hotfix 的完整验证及集成条数例外见第 8.12 条,不套第 8.14 条多层流程。②先作最小可通路修复(受预算正门重建/补缺种子路径/拆一层目标),完整根因另开 lane,两个 PR(第 6.2 条)。③仅内容语义 τ=0 裁决(真值口径/冻结/axiom/spec 数学)记 open 等 owner;基础设施/缓存/脚本/CI 拓扑/工具链自己修。④同单保留修复结果与必要读数,修好结案,不保存过程。
绕开只解决本 lane,不得称阻塞已修;需要实施修复却只写“等灯亮/只立案”、让同一阻塞反复挡别的 lane 均违规。*成熟锚*:fix-forward、owner-until-handoff、Andon 当场处理、Boy Scout Rule。〔守护:**全软**·及时修复靠评审/反思;硬投影=需仓库修复的基础设施/脚本/CI/缓存阻塞处置同处给 hotfix worktree 或 PR 号;τ=0 例外须点名待裁决语义,只写等 owner 不算〕

### 5.6 利益回避与旗判分离

**利益回避,旗判分离。** 对手官≠证师,评审独立于实现,提问者不判自己的答案。
*成熟锚*:同行评审、四眼原则、职责分离。〔守护:**流程纪律**·sshx 实施/评审席分离、异 bias 隔离属质量层;准入层不依赖它,由第 7.4 条零信任机器门判。旧“禁自并+人审 H7”inactive〕

### 5.7 单点错误与独立核验

**再聪明的单点也会错。** 正确性靠机器可判的绿灯与独立收敛,不靠单点自信。
*成熟锚*:纵深防御、对抗评审、瑞士奶酪模型。〔守护:**流程纪律**·三席+异模型由 sshx 编排,不可 lint;纯消化任务不派三席,见第 1.2 条〕

### 5.8 模型多样性与诚实声明

**模型多样性 > 单模型自证。** 同族视角共享盲区;能引入不同模型族的独立视角就引入,仅单模型则如实声明,不冒充多样性共识。
*成熟锚*:ensemble、独立同行、相关性风险。〔守护:**流程纪律**·sshx 混排模型族,能力受限时诚实披露〕

### 5.9 自主推进与四态归位

**自主推进,永不弹窗。** 对可逆且符合已核准 GoalArtifact 的实施/评审/修复/迁移/编排默认前进,不逐步求确认;用形式验证+sshx 判对错。禁弹窗/AskUserQuestion 等交互式问人,所有停等情形归四态:

- **机器可判**:判了就走。
- **形式不可判**:Gödel `open`,不是待人裁决。
- **能力/授权/资源缺口**:记具名 open 约束等灯亮(spec 第 11.9 节超仪注册表),其余 lane 继续。搜索缺失依第 3.1 条 `wait-for-capability`,不得冒报 search-complete;基础设施等目标阻塞优先第 5.5 条最小 hotfix,内容语义 τ=0 仍为 owner-open。
- **harness bug/门自锁**:agent 自主解,永不需人;需要人说明规则/harness 未完备(第 7.13、7.14、7.16 条)。
用户主动指令是新输入,执行并入账;机器不得主动索取裁决/确认。自主做完如实汇报,汇报是输出非请示。*成熟锚*:异步自治、fire-and-report、最小权威。〔守护:**元准则**·四态穷尽,无“人判断/等人”态,违者属第 7.16 条复辟〕

### 5.10 失败战史与重开工单

按 `artifact.results` 和第 2.10 条保留失败结论。新案前查既有卷宗及编年中的有效结果，持久性取决于实际消费者与存储契约，不冒领 SL-013。
**卡死工单不复活,关闭旧单并重开新单。** 失败/被拒/长期滞留的终局工单带陈旧标签、耗尽重试、过期上下文,运维修活会继承死状态,属第 4.2 条兼容垫层。新单用新号、新上下文,旧单仅留必要判词,历史归 GitHub/git。判据是是否带死状态,不是复活难易或是否曾重启成功。
*成熟锚*:无指责反思、组织记忆、不可变工作项、crash-only。〔守护:**软**·SL-013 为 deferred `NoFindings`,不守散文;查旧结论、避免死路、不复活靠实际审计工件/自觉/对手官〕

### 5.11 sshx 载体、公开证据与运行契约

**多模型对抗共识**:`/sshx`(`consensus-rnd:sshx`)派隔离席设计、实施、评审;载体按 skill 契约及下列阶段约束分派,nyxid-oracle 只承担推理,不承担验证。

- **oracle 默认只用于推理,不用于验证**:nyxid-oracle(ChatGPT Pro)默认只接推理任务——思考面板、设计、研究、文献地图、搜题与证明路线推演;sshx 的 oracle 席同样只排在推理阶段。验证任务——评审与复审各席(含 architecture/quality/tests)、适用的独立终止或完成审计、判形与忠实性核对——不派 oracle,由能在 `work_target` 执行的载体承担。oracle 的推理结论不算验证结果,进入验证前须由能执行的载体或 orchestrator 亲验。验证席因此同属一个模型族时,按第 5.2、5.8 条如实披露,不冒充多样性。
- **目标迭代无总轮数上限**:不记录 skill 可选的有限 `pass_budget`,设计/修复/复审/适用独立终止审计不得因轮数停止仍可推进的目标。按证据修真实缺口,无进展须查根因换法,不原样空转。独立实施/评审、无未解 reject、适用完成审计及 PR MERGED 要求仍在;真实能力/授权/资源缺口按第 5.9 条。单次调用、有限重试、失败回退仍按各自契约,不等于目标轮数上限。
- **`/goal` 下执行 sshx 永不阻塞持续目标**：席位缺失、载体或 oracle/broker 失败、超时、重试耗尽和阶段 `abstain` 只结束对应调用或阶段，不得据此停止目标、将目标标为 `blocked`、等待用户确认或结束持续执行。立即自主诊断修复、按可用载体换路，或由 orchestrator 在授权范围内直接推进可执行工作；单路不可用就换路，不原样空转。缺席、失败、未证明和未核验照实披露，不冒领独立验证、完成审计或交付完成。本款优先于第 5.9 条及 skill 中把 sshx 调用或阶段失败升级为目标停摆的约定。
- **默认不用 `isolated-token-subagent`**:覆盖 skill 的默认席位布局;推理多席阶段保留一 nyxid-oracle,原 subagent 名额并入其余席,其余席及预测席按 skill 分派。实施、探针与验证阶段不得派或回退 nyxid-oracle,无合规载体则该阶段 abstain。失败回退按 skill 的 `WorkerMode` 优先序,无可用载体则 abstain;各阶段均不得回退 subagent 顶替。
- **tests 席不派 nyxid-oracle**:须在 `work_target` 真跑验证;nyxid-oracle 无工作树执行能力,其“跑过什么”一律 `ASSUMED-UNVERIFIED`。
- **推理提示词要求**:每个 nyx oracle/GPT Pro 推理提示词(含 nyxid-oracle/ChatGPT Pro brief)必须包含原文「深入思考与推理, 如数学推理按照正式定义定理证明推理」。
- **每个 nyxid/ChatGPT Pro brief 必含 `https://github.com/the-omega-institute/trureturing`**,搜题/设计/研究等推理任务均适用;按需给 `/blob/<head-sha>/<path>`、PR/issue/checks 具体 URL,缺仓库地址即不合格。让席位独立取公开状态,不只转述状态;前提是实测仓库 `visibility=public`,私有时另测可达性,不假定。
- **公开证据边界**:nyxid 可读已发布状态,不能核本地未推送分支/工作树。要交它推理的内容能推就先推(可用 draft PR/临时分支);不能公开须在 brief 明写,相关结论标假设,由能执行的载体或 orchestrator 亲验。
- **禁止旧 oracle CLI，统一走 broker**：禁止执行 `nyxid oracle` 及其任何子命令，不得通过脚本封装、sshx 席位或失败回退间接调用。独立提问统一执行 `mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask <brief文件> <输出文件>`；sshx 的 `nyxid-oracle` 席统一使用其 broker runner。两者均通过 `nyxid proxy request oracle …` 访问 NyxID oracle broker——先读池列表，再发一次流式 `chat/completions` 并据流的终态判完成。池按列表现选在线 worker 最多的 active 池，用 `mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker pools` 查看，`NYX_POOL` 可显式指定；不凭记忆写死 slug。broker 不可用或调用失败时显式报告失败，不得回退旧 CLI。
- **文献与受限网页读取路线**：文献、学位论文、机构库或出版方页面因反爬挑战、机构拦截或直接请求失败而读不到时，改用 codex worker 的联网检索、Claude Code 的 `WebSearch`/`WebFetch`，或按本条 broker 路径调用 GPT Pro(`nyxid-oracle`)，检索可合法阅读的版本(作者主页、机构库、arXiv、会议版等)。NyxID Firecrawl 是可选的正文抓取路径：`nyxid proxy request api-firecrawl v1/scrape`(请求体 `{"url":"<地址>","formats":["markdown"]}`；PDF 同样返回 markdown)；余额不足或不可用不构成须上报的资源缺口，将文献缺口标为 `ASSUMED-UNVERIFIED` 或因来源读不到而搁置候选前不要求先试 Firecrawl。读数记录所取地址与正文字符数，不绕过付费订阅。oracle 只用于推理与检索线索，不用于验证；其转述或摘录须由能执行的载体或 orchestrator 取原文亲验；仍读不到的照实标注。
- **codex prompt 以文件 stdin 喂入**:`codex exec [flags] < promptfile`,不作位置参数,避免 shell 破坏美元号/反引号/尖括号/引号/换行后造成空 prompt 与无输入挂起。
- **flight 在飞时 caller 对该 work_target 的读数不作数**:测试可能置树于瞬时变异态。要读须取 sha256 并交回后复读比对,或只读派发前 diff 快照;读数冲突先核自己的采集条件,再判对方。临时快照不按过程档案留存(第 2.10 条)。


## 6. 工作树、PR 分层、债务收缩与完成

### 6.1 Reusable collaborative worktrees and MERGED delivery

新实施分支、PR 和 Issue 采用贡献指南的[命名与正文格式](docs/CONTRIBUTING.md#branch-pr-and-issue-format)。专用研究工单沿用各自工作流的正文字段，产地披露按第 5.2 条。

Keep the main checkout on dev for authorized synchronization and observation. Implement and stage changes in linked worktrees.

**新建与复用。** 先复用兼容的已登记工作树。确需隔离时，普通开发按[贡献指南](docs/CONTRIBUTING.md#your-first-change)使用 `make worktree`。启用 `automatic_cleanup` 时，从干净的主检出指定未使用的目标路径，`BASE` 必须对应远端当前 `dev`。此时 Make 调用 Chrono 的 `start` 建立并登记新树，不自动挑选旧树。核对返回的路径、分支和提交，基线移动或创建中断时先保全并检查现场。需要独立集成证据时按[宿主说明](.chrono-harness/USAGE.md)使用 `chrono-worktree start --kind integration`。

Without automatic cleanup, the `make worktree` allocator queues a clone-local maintenance event and never waits for global cleanup. It preserves an unexpired attached tree for the same branch or selects a compatible clean registered linked tree whose current HEAD committer age is strictly greater than 4 hours or whose native stale marker matches its HEAD. Cross-task reuse switches branches in place and preserves ignored caches. Trees whose HEAD age is strictly greater than 6 hours are excluded from allocation and evaluated for safe removal by the maintenance worker. Exactly four and six hours do not qualify. Age uses only `git show -s --format=%ct HEAD`; reflogs, allocation records, path mtimes, process activity, cwd/open files and cache reads never renew it. A recent commit, including a WIP checkpoint, refreshes the age. The main checkout, registration identity, source ownership, branch compatibility and pin compatibility remain protected. No occupancy lock, activity probe, OS scope or intentional worktree lock participates in lifecycle eligibility. Existing-directory reuse precedes the low-disk creation gate. Low disk queues maintenance and refuses new allocation until a later measurement passes; creation never performs cleanup itself.

**Agent attribution and reminders (SPEC A20.2).** Native linked-tree creation records an immutable registration creator and a branch-bound current allocation in its private admin directory. Identity uses the first present `WORKTREE_AGENT_ID` (namespaced override), `CODEX_THREAD_ID`, `CODEX_SESSION_ID`, then `CLAUDE_CODE_SESSION_ID`; malformed or missing identity is unknown, and historical creators are never backfilled. Successful explicit same-task setup can update allocation; branch drift invalidates mismatching allocation, and canonical re-registration starts new attribution. Relevant lifecycle entrances emit one advisory stderr summary filtered by creator or valid current allocation, with both labels and maintain/checkpoint/stale/named-remove guidance. `make worktree-pending` shows it on demand. Release is derived only from the actual branch's full-HEAD stale marker; new commits invalidate it, removed registrations disappear, and local release/removal does not certify delivery. Unknown/incomplete state cannot certify zero pending. This current state has no timestamps/history and cannot alter age, reuse, deletion or primary exits; observation, `with` and compiler/cache children never claim allocation.

**Read/write routing.** For reading, search, statistics, diff, viewing commits/PRs/issues and creating/editing GitHub issues, use the main checkout or a suitable existing worktree; these activities do not require a new worktree. Prefer `git show <commit>:<path>` for pinned reads. Never switch a shared checkout's branch for reading. Repository edits, worktree-mutating tests, mutation verification, checkout changes, incompatible builds and builds with write side effects first reuse a suitable linked worktree; create one only when isolation is needed. Builds that write are not read-only. Suitability is registration, identity, branch/base and pin compatibility; lifecycle custody and activity scopes are not prerequisites.

**连续任务直接复用**：只要后续工作已经确定且能在当前 linked worktree 继续，就保留这棵树；无需先执行 `worktree-return`，也不得为承接该后续工作另建第二棵树。这里的“直接”指在同一 linked worktree 内切出下一任务分支：前项有交付时先完成 PR MERGED 与首个 dev push 核验；确认没有未交付的改动或提交，核对工作树干净（含普通未跟踪文件）、无未完成 Git 操作及下一任务的版本与缓存兼容性后，执行 `git fetch origin dev`，再从新鲜取得的 `origin/dev` 用 `git switch --no-track -c <下一任务分支> origin/dev` 切出新分支。保留旧任务分支、目录与兼容缓存，主检出仍在 `dev`。只有没有可兼容续接的后续工作时，才按下文归还；确需隔离时另建 linked worktree。

The main checkout remains on `dev`. Continue work in the assigned linked tree, commit meaningful/WIP units promptly, and mark the branch stale when finished. Worktree reuse and removal follow the native HEAD-age/stale policy; no lifecycle lock or activity prerequisite applies.

Use `StrataLint worktree with` only as a command wrapper that validates the registered tree and runs the requested command. It does not acquire lifecycle scopes, propagate descriptors, inspect holders or create custody files. Native Git transaction errors remain ordinary Git errors. A command may overlap another participant; timely commits and the stale marker are the lifecycle coordination contract.

Checkpoint with `make worktree-checkpoint MESSAGE=FILE` after every recoverable unit of work, before long checks, before hand-off and before normal end. Label unfinished snapshots WIP. A checkpoint certifies saved bytes only; it does not certify tests, publication or merge. Use no heartbeat or empty commits. When finished, run `make worktree-stale` (or `make worktree-return`) promptly; it records the full current HEAD OID in native `branch.<name>.worktreeStaleHead` configuration. A new commit invalidates that marker. The optional `WORKTREE_PATH=DIR` selects a registered tree; omitting it uses the current tree and preserves executable `PATH`.

Without automatic cleanup, the allocator uses ordinary Git registration and native errors. Creation uses `git worktree add --no-checkout` without `--lock`, `--reason` or an unlock stage. Failed setup retains registered material for same-destination identity recovery or explicit removal; no token certificate, liveness check, holder inspection or custom lock cleanup is used.

形式化工具不要求先提交：`ledger-align` 按 `repository.ReadCurrent()` 的工作树读取契约，通过 `repository.ReadCurrentProjection(...)` 读取当前真值输入，不按 delta 选择；deposit/cover 只改工作树、不自动提交。可恢复的修改仍按上述时点及时本地 checkpoint，包括未完成的 WIP；发布前须完成当前逻辑单元的源文件、规范投影及相应检查。

**worktree 的位置与清理**：新建路径取 `<主检出父目录>/trureturing-<session-id>`，普通开发传给 `DEST`，集成命令传给 `--path`，不得放在 `/tmp`、`/private/tmp` 或 `$TMPDIR` 下。任务完成后及时提交并运行 `make worktree-stale`；该入口只写 OID 绑定的 native branch config，不要求 PR、远端、merge、join、clean 或 branch switch。省略 `DEST` 时，自动清理模式使用 `../trureturing-<NAME>` 新建。仅未启用自动清理时按 HEAD `%ct` 严格年龄和 stale marker 选择，HEAD 年龄大于 6 小时的注册树可进入维护清理。新维护工作程序、`make worktree-clean` 与 `make worktree-remove` 均保留已有分支 ref、脏工作树、活动租约与未完成的 Git 操作，并在删除前保全声明目录内的忽略文件。已安装的旧维护服务通过重新安装切换。自动清理模式以登记回执为准，未启用时创建入口只发送事件，不等待清理。主检出始终受保护，源/身份/base/pin 检查继续生效。`make worktree-remove NAMES="<目录名>"` 仍用于显式删除。低磁盘按下款通知维护并复测，空间不足时拒绝创建。

**未启用自动清理时的维护队列**：每个 Git common directory 只运行一个维护执行者，由宿主 launchd 或 systemd user service 管理，事件触发并定期补扫。使用 `make worktree-maintenance-install` 安装，`make worktree-maintenance-notify` 发事件，`make worktree-maintenance-status` 读取状态，`make worktree-maintenance-run` 同步执行一轮，`make worktree-maintenance-uninstall` 注销。服务只清理本克隆的过期注册树；显式删除和手动 sweep 使用同一独占锁。分配事务使用该锁的非阻塞独占模式，忙时回退新目录。新目录初始化由独立的目标路径事务锁保护；维护器跳过尚在初始化的目标，不等待它，初始化结束或进程退出即解除。创建入口只写入持久事件，不启动脱离宿主的进程，也不等待清理；维护失败保留事件和失败结果，不阻断其他新目录的创建。低磁盘仍拒绝新目录分配，通知维护后重新测量，不绕过磁盘门。安装服务时按主检出已提交的发行摘要核验工作程序，并将其放入 Git common directory；可用 `make worktree-maintenance-install` 重新安装受保护的 Chrono 程序。

**只用主克隆的 linked worktree**：lane、席位、交付与研究树都由主检出所在的克隆按本节入口建立，不另建 git 克隆（含浅克隆、本地路径克隆与“独立 dev 根”）。缓存的自动 donor 只在本克隆内寻找（linked worktree 显式全量播种时克隆其所在克隆主检出的 `.lake`）；未用 `STRATALINT_LEAN_CACHE_DONOR_REPOSITORY` 显式指定 donor 时，额外克隆的主检出会另取一份独立的 `.lake`（Release 恢复或重新构建），与主克隆不共享 clonefile 块；`clean-lanes` 与 `clean-all` 只回收本克隆登记的 worktree，额外克隆及其 worktree 不在回收范围内。需要隔离时，在主克隆上另开 linked worktree，并用 `StrataLint worktree with` 校验注册身份后运行命令。

For allocation, the strict age thresholds above are `>14400` and `>21600` seconds. Future timestamps never qualify by age alone. Retain trees with unreadable timestamps. Eligibility for maintenance does not authorize discarding pending work. Apply the retention and removal checks in SPEC A20 and A20.1, including Git locks, unfinished operations, active leases, ignored files and branch refs. Without automatic cleanup, disk shortage queues maintenance and keeps creation blocked until sufficient space is measured.

Apply `candidate.landing` to the published branch. Confirm the remote commit, required PR checks, MERGED status and the first `dev` push for the merge SHA, including affected entry points. `make pr` and `pr-watch` report checks only. Join task writers and build jobs when publication requires it. Follow the continuation or stale-marker rules above. Independent review follows §5.6 with the pure digestion exception in §1.2. Integration follows §§8.12–8.14.

### 6.1.1 Git 性能与跨机器初始化

**每台机器、每个克隆就地初始化，按实际能力启用增量扫描。** agent 或开发环境首次使用克隆、创建或复用 worktree 时，确认本地 Git 配置与监视状态；已生效者复用，不反复初始化。`.git/config`、索引缓存、监视 socket 与宿主服务均为本机状态，不能靠提交或 clone 分发，也不在机器间复制。本节是操作约定，不宣称现有 worktree 入口已自动执行这些步骤；使用现役 Git 命令完成，未实现的入口不得报为已有能力。

- **能力检测**：核对命令行、IDE 与 agent 实际使用的 Git 版本及文件系统。支持内建监视时，在本克隆启用 `core.fsmonitor=true`，实际启动并用 `git fsmonitor--daemon status` 核对；布尔配置要求所有相关 Git 客户端均能正确解释。缺少内建支持时，可使用已安装且经验证的 Watchman 后端；无可用后端或启动失败时保留全量扫描，并说明未启用的原因。`core.untrackedCache` 仅在目录修改时间语义适用时启用。
- **配置与进程范围**：仓库级设置写入 Git common directory 的本地配置，监视进程按 worktree 管理。宿主会回收脱离任务的进程时，使用宿主支持的服务管理机制；明确其当前会话或登录启动范围。worktree 回收时同步注销本任务安装的服务，进程归属仍遵守第 8.6 条。首次预热后再量重复查询，不把预热或配置成功当作缓存已持续命中。
- **对象库维护**：多个 pack 的对象库可用 `git multi-pack-index write` 建立统一索引，并对新索引运行 `git multi-pack-index verify`。长期克隆按需用 `git maintenance start` 注册原生后台维护，同一 common directory 只注册一次；短期 CI 检出不安装长期宿主服务。已生效的配置与调度直接复用，不在每次查询或每个 worktree 重建共享索引、重装调度或重复启动全库维护。
- **调用与验收**：后台调用尊重本地配置，不无条件传入 `core.fsmonitor=false`；合并同轮重复的 `status` / `diff` 查询，写入后重新读取。用相同命令比较预热后的耗时、累计 CPU 与必要的内存读数，并对照全量扫描核对新增、修改、重命名和删除的识别。`core.preloadIndex` 等并行设置按目标机器实测选择；局部调整只写对应 worktree 配置，不把单棵工作树的结果推广为所有机器的默认值。优化须保留变更识别语义，不以隐藏未提交内容换取性能。

〔守护：**软**·跨机器操作纪律；支持情况、配置与服务生效范围、性能及变更识别以目标机器实测为准，本条不新增自动初始化器或机器门。〕

### 6.2 PR 层序、delta 门与债务收缩

**一次 PR 只剥一层,层层独立落地,禁多步改造攒大 PR。** dev 持续变动,须以小批量控制漂移。
**层序不可交换**:①先立只判 delta、对存量盲的门 → ②分批补账,每批一层一 PR → ③存量空后同门自动判全树,此时 no-op,不需第二次人工动作。先扫存量立刻全仓红会逼反序,与第 6.4 条冲突。
**delta-only 是定义域限制,不是旧状态运行时兼容机制**;第 4.2 条仍禁双读、legacy alias、grandfather 表、deprecated 存根、待晋升隔离区。
**base-owned 债务集 D 必须机器强制五项 AND**:①candidate-new 身份立即拒;②`D_head ⊆ D_base`,必须集合包含,计数不增不能防等量换债;③触及债务面的迁移步使 D 严格下降;④`D=∅` 同门自动判全树;⑤删除收缩机制自身会红。缺任一即 grandfather 垫层;D 是 base 数据,不是 base 判官代码。blob ratchet 可让与 base 字节相同的旧源码带诊断,新增/改动必须零诊断,无需身份表且满足①②③,但不证明④⑤。只缩不换不保证何日清零,须分批补账推进。
**INACTIVE·旧判据**:“删掉机制后旧状态是否失去专用路径”会把任何 delta 作用域误判为垫层,不可用;“计数只降+零时全树”也不足。
**开工前五项判据**:①规模对齐本仓 PR 分布,不显著超 p75;2026-08-29 最近 60 个已合 PR 样本 `min=1,p25=2,median=5,p75=13,max=233`。超出须说明本层为何不可再分,第 6.3 条只豁免文件数拆分理由。②一句话说明单一职责。③独立过全部 required checks,意义不依赖后续 PR。④不留 grandfather/豁免表。⑤每层落地前 `git merge-tree` 试合当前 dev,核对所动文件是否已在 dev 退役;退役跟着删,不搬。顺手加改动或评审跨无关主题时须检查是否混入下一层。
*成熟锚*:小批量持续交付、单一职责、Strangler Fig、expand–migrate–contract、Mikado 最小落地步。〔守护:**软+硬投影**·单层真实性靠评审;超 p75 无不可再分理由(或第 6.3 条依据)打回。protected-base delta 引用可判定义域;`merge-tree` 读数及“本层文件∩dev 已删文件”空集可验查 base,交集非空仍搬无效。正文检查后可改,说明/读数不因称硬投影而升硬(第 5.2 条);不可 lint 不豁免〕

### 6.3 冲突面、判词分区与拆分成本

**拆分看冲突面与判词;不拆唯一条件为零冲突面 AND 全批同判。** p75 是冲突风险代理,执行阈值先核理由是否成立;五项零冲突条件只消除文件数这一拆分理由,不能豁免混合判词分区。
**零冲突面五项 AND**:①全为 `RawChangeKind.Added`,无改删;②路径两两不相交且由内容地址/真源键派生,无共享可变文件;③无跨分区计数/manifest/index/digest 等聚合物;④一个 canonical producer 一次运行产出,同输入逐字节确定,非手写;⑤全部 required checks判据不依赖后续 PR。全真则 PR 给五项及读数,不用另写不可再分,评审不得仅因超 p75 打回;任假回第 6.2 条。全真但各部分独立受判且未必同判,拆分仍可防红项连坐绿项。
**分区顺序**:先量实际判词分布,找哪维使部分红/部分绿,按该维分区,再由依赖闭包限定边界,同连通分量不跨 PR。判词可分性定分区、闭包定不可切处,文件数两者都不定。只按目录/族/连通分量/卷拆而未量判词分布,不得称分区已验证;本条不新设求解器或机器分区规则。
**成本与收益并列**:N PR 对应 N 轮 required CI、N 正文;worktree count follows compatibility and task needs, with cross-session reuse(缓存随 ff-merge 作废)。同文重复只证明重复评审/冲突成本,不证明全批同判或总收益为零。纯新增回滚便利、没有文件数红规则,也不能推出整个 PR 必放行;说拆分由机器要求时须点名红判词,否则给真实理由或不拆。
分区判词与唤醒域的样本读数见 SPEC §11.28（CLAUDE.md §6.3）。
**硬软分列**：SL-008 检查状态片路径、闭键 schema、模块存在、Closed、pin 与声明清单同当前报告一致；pin 变化为 Observe。依赖由源码 import 解析，状态片不存前置边，登记或重新钉定不检查全账闭包。内容成组的软评审纪律不冒充事件配对或依赖闭包机器门。
*成熟锚*:Goodhart、避免 cargo cult、精益、判据化例外、bulkhead 故障隔离;“风险为零则拆分收益为零”只限所论冲突维。〔守护:**软+硬投影**·零冲突五项可由 RawChangeKind/changed-path/producer 确定性重放判,但当前无此规则,记 open。全批同判须真实判词读数;理由适用性靠评审。明知五项全真且全批同判仍按文件数拆,与攒大 PR 同属阈值代替理由;混合判词仍须分区,不可 lint 不豁免〕

### 6.4 运行中的不变量先立门后补账

**系统在动,先立门后补账**:建立“全体 X 满足 P”时,先约束新增 X 满足 P,再补存量,否则两步间会漏新违例、永追移动靶。门必须只作用新增、对存量盲,避免立门全树红反逼先补。
〔守护:**软+硬投影**·新增域可由 changed-path 交集判,先后顺序靠评审〕


## 7. 治理、准入、成本与因果恢复

### 7.1 无外部特权与机器保证的 open

**一切皆 harness,无外部特权**:agent 是图的变换,无门上位置;判红不能绕,包括 admin。“不绕”是纪律,不是机器锁。保护开关 `enforce_admins` 的历史读数见 SPEC §11.28（CLAUDE.md §7.1）。该开关任一值都挡不住管理员先改保护/required-check 再合,不是有效锁或唯一恢复路。关闭只是未论证现状,“等替代品再开”不是规则。
**机器层保证仍 open**,enforce_admins 取值不改变它;需要独立治理的组织级 ruleset/角色+审计才构成真正保证。harness 有错仍按 τ 付 W(多模型独立验证)+D(保守扩展证明)+E(可审计论证)成本,改图 PR 也过门(第 7.12 条);不得用更廉特权绕过。

### 7.2 真值机器、自建与保守扩展

**harness 判形式对错,可持续自建而不违前真。** lint/编译/双射/状态/一致性由机器判;新规则/分类/流程须保守单调扩展,旧判对者不得新判错。SL-022、一致性检验与升层让新 harness 判旧 harness,内化塔不封顶;同层不自证一致(Gödel、PZG 16.2),不可判者标 open,不交人或冒领可判。
*成熟锚*:反射/内化塔、保守扩展、Gödel 第二不完备、可判/半可判分列。〔守护:**元准则+半硬**·全部 SL/编译/SL-022 判可判者;自建受保守扩展义务与元门约束。现役成本形为候选判官+SL-029 警告+独立对抗评审,保守重放/C0/证书机器已退役,不冒充现役巡检〕

### 7.3 分类与规范先于实例

**先定义类,再处理实例**:新工件/流程/决策类先经评审/元门在 harness/规范定处理方式,再办实例,不得即兴。分类即坐标化(GICT 7.5),读数即分类(PZG),产物按 spec 路由定址。
*成熟锚*:policy-as-code、类型先于值、schema 先于数据。〔守护:**元准则**·新类经评审/SL-022,实例由机器按定义判;无定义标“未实例化(案号)”,非“未知”〕

### 7.4 零信任准入与独立 required checks

**零信任提交:机械 harness 判准入,dev 集成、main 发布、worktree 隔离。** 维护者、agent 与 fork 均过相同机械门;评审增加质量,不替代检查。

owner 原话:「只要是独立的部分就跑独立的CI, 不要混在一起了」「把CI改成白名单体系, 改了这些文件, 跑这个特定的workflow」「CI里面串行没问题, 我要的是workflow并行」「写在workflow里面检测吧, 用workflow做唯一真源」。

- `dev` 是集成主分支;实施经 PR 合入。`main` 是发布分支,依 spec A14 的 release PR 与 tag 推进。
- 实施分支由 `WorktreeCommand` 的 creation grammar 创建,会话复用独立 worktree;生命周期清理仍识别其 `LifecycleNamespaces`,不因创建词表变化缩小清理范围。
- CI 是一个 workflow `ci-current.yml`:`detect` 作业一次列出改动路径,按 `Meta/ci-units.json` 中唯一 `CI_UNITS` 与执行声明判定命中单元和 current 子检查;主仓 CI 验证 FILEMAP、源码、当前快照及与基线的差异，主仓另维护 Lean 缓存和 Scribe 资源发布。工具仓 CI 构建工具，运行工具测试、selftest 和编译反证。主仓的单元作业只在命中时运行,作业之间并行、作业内部串行。唯一 required check 是 `required` 作业:检测成功、每个单元恰在命中时运行且通过才绿,失败、取消或与命中不符均红。检测校验并按白名单匹配完整改动路径列表,不设路径数量截断。普通 PR 与 push 的 current 按实际变更执行同一定向检查。检查只执行候选代码,base 只作为固定数据。
- required 名称与部署状态按 §8.12 的真实运行核验,本地文件不证明远端 ruleset 已更新。`make pr`/`make pr-open` 默认 arm auto-merge,required checks 绿后自动合;`AUTO_MERGE=0` 或 `DRAFT=1` 不 arm。PR merge-ref 检查与 dev push 检测保留 M1→M2 的残余边界,`strict=false`。
- PR 保留必要来源与 §5.2 产地信息;不留过程转录(§2.10)。

〔守护:**机器检查+部署核验**·ruleset 的实际 required set 由远端配置承担,不由本文合成;候选自审、保护面标注和独立评审的边界不变。〕

### 7.5 base 判官永久禁令与 SL-030 边界

**base 判官永久禁止(τ=0 owner 裁决)**。裁决原话及撤销说明见 SPEC §11.28（CLAUDE.md §7.5）。
**定义**:为判候选而 checkout/restore/编译/执行 protected base 或任何非受审 HEAD 修订的代码,即 base 判官;含 base worktree/checkout、`git show <base>:<脚本> | bash|python|dotnet`、指向非候选自身内容寻址构建的 `--judge-root/--judge-dll`,以及 base 拥有的 derive/verify/classify/floor。**执行 base 代码禁,读 base 数据许**:可读 `HEAD^1` SHA 做对象 diff,以 `RevisionSnapshot`/`git show` 取 FILEMAP/账本/拓扑/workflow 哈希等字节喂候选判官。
workflow/脚本/make 永久不得物化或执行 base 树代码,不得以兜底/地板/过渡/防篡改复建。独立检查入口只运行候选判官。owner 接受候选可削弱自审判官的残余逃逸(`38b865a59c`,#5285),以 SL-029 按端点分树分类(仅快照证成的删除端按 protected-base FILEMAP,其余端按 candidate FILEMAP)给出非阻断警告,并保留 SL-022 标注、dev push 检测与独立评审,不另造 base 判官。
**SL-029 现役语义(τ=0 owner 2026-09-24 裁决)**:允许判官与内容以一个完整 PR 交付。合法混面 delta 恰报一条 `ADMISSION-PLANE-MIXED`,显示为 `Warning`,准入效果为 `Observe`,随后继续全部普通验证;警告随完整 `check` 和 `check-delta` 的结果输出,其它 Block 仍拒绝,SL-022 标注不变。缺失、畸形、歧义、不安全的 FILEMAP、错误的策略文件分类或无有效 base 登记的删除端仍是基础设施失败。混面不削减适用的 engineering 义务;生产 CI 按 workflow 内的单元白名单选择测试/检查。警告不强制分面,不能防止同一 PR 同时修改判官和内容;候选自审的残余边界仍在,不得把警告、标注、后续检测或评审冒充准入时点的独立保证。
**停用与证据边界**:base 判官的隔离曾被候选提前写 `$GITHUB_PATH` 伪造 dotnet 破坏(#4380/#5132),且自身造成全仓自锁;永久禁令管这种形态,不是只删某实例。base 执行地板、分面分类器、纯 revert 分类器均已移除。旧“候选判官=狐狸判鸡舍/永不候选自判/base 侧法官”属 verify-conservative 时代 inactive 成本形,不作现役指令。检查只搜字面 `HEAD^1:` 会漏变量修订,须依 git 动词及代码/数据用途判;producer/agent 侧读取 base 数据和读 HEAD 自身对象不在禁令内。判官面 PR 由 SL-030 判,不重复写普查过程。
*成熟锚*:hermetic CI、单写者、验证输入不凭来源身份、Andon。
〔守护:**硬(τ=0 裁决)+ 半硬(SL-030)+ 软,诚实分栏**·**机器面**:SL-030「Judge surface reads no other revision」(`tools/StrataLint.Engine/Rules/Trust/RepositoryRules.JudgeSurface.cs`,Block,trust)对候选 delta 内的判官面文件(`.github/**`、`tools/scripts/workflow/**`)逐行扫描能物化修订文件的 git 动词——`show <rev>:<path>`、`cat-file -p/blob/--batch`、`archive <rev>`、`worktree add`、`checkout <rev>`、`restore --source`、`read-tree`、`checkout-index`——修订不是字面 `HEAD` 即红,修订为变量时 fail-closed;workflow 中 `actions/checkout` 的 `ref:` 指向 base(`base_ref` / `pull_request.base`)亦红。四次有案的 base 判官形态(`worktree add`、三次 `git show HEAD^1:<脚本> > 文件`)在它面前**全部为红**(`JudgeSurfaceRevisionRuleTests`)。它不与第 8.13 条 冲突:该律禁的是**对 workflow 本身写测试**,而 SL-030 的测试喂的是合成文本、不断言真实 workflow 的内容,正是该律明列的豁免类(消费 workflow 文本的生产逻辑及其夹具)。**反例集合(两维,写不出就不能说「保证」)**:①绕过——面外脚本(`tools/scripts/ingest.sh`、`agent/**`、`report/**`)里物化、再由面内调用;**扫描器支持的语法之外的一切编码**——它支持的 shell 语法是:单/双引号(双引号内反斜杠只转义 `$`、反引号、`"`、`\`、换行)、`$'…'` ANSI-C 引号(解码 `\xHH`、八进制、`\cX` 控制转义(含 `\c\\`,操作数按反斜杠对消耗)与 C 转义;首个 NUL 截断)与反斜杠转义、`$(…)`(定界与命令词法共用同一注释/引号状态:替换体内未引用的词首 `#` 到行尾为注释)/反引号(含转义的嵌套反引号)/`<(…)` 替换、含描述符前缀(数字或 `{name}`)与 `>|` 的重定向(操作符只由未引用的字符构成,引号内的 `>` 是目标)、`| ; & && ||` 与 `( ) { }` 边界、`if/while/…`、赋值、`!`、`time`、`coproc` 前缀、反斜杠续行、`#` 注释只到行尾;动词位动态(`git $(…) …`、`git $V …`)即 fail-closed;命令位动态(`$GIT`、`"$(command -v git)"`)且后随受管动词即按 git 判,后随其他词不判;**git 选项按显式元数模型解析**:各动词的选项表由本机 `git <verb> -h`(git 2.50.1)派生成 flag / 取下一词或附着值 / 仅附着可选值三类,含 `--no-` 形与唯一前缀缩写,未知或歧义选项 fail-closed——`show` 例外,其选项空间是整个 log/diff 选项集(表由 `man git-log` 派生),未知选项当 flag,只会多判不会少判;支持的 YAML 载体是:`.github/**` 下的 YAML **整体由 YamlDotNet 解析**(GitHub Actions runner 同一解析器族),任何位置的 `run:` 标量(块/流映射、引号/纯/块标量、标签、锚点与别名、合并键、多文档皆由解析器处理)、job 级 `uses:` 同一映射内 `with.command` 标量与 `ref:` 标量;解析失败、`run:` 值非标量皆 fail-closed 红。**不支持即不判**(fail-open,写在这里就是反例集合):heredoc 体、`$((…))`、`case … in <pattern>)` 的模式括号(`$(…)` 内:模式的 `)` 会提前闭合替换)、参数展开(`${X}`、`git${X}`)、别名与函数、`bash -c` 拼接、`eval`、经 `env`/`command`/`exec`/`sudo`/`xargs` 等包装器调用 git;`curl` 从 raw.githubusercontent 按 SHA 取脚本;C# 进程内 `git show`(候选判官自己的读者,按定义允许);Python / JS 载体;②检查被跳过——`IsAffectedBy` 谓词漏路径、判官二进制被同一 PR 改弱(第 7.5 条已接受的残余逃逸,SL-029 仅警告,不提供隔离保证)。故 SL-030 是**早反馈**,不是「不存在 base 判官」的证明;复辟仍由**评审**按定义判、由**真跑**(第 8.12 条“安装后首个真实 run 立即核验”款)暴露自锁。其余现役机器面:SL-029 混面警告、SL-022 保护面标注(改 workflow 与判官保护面须按实际 rc 入账)。按第 8.5 条,面外形态「不可 lint」不构成豁免——重建 base 判官即违规,与第 2.4 条冒领同罪〕

### 7.6 退出语义与 bootstrap 脚手架

- **baseline 的 exit 语义分离**:0=内容全验通过;1/2=违规/基础设施,红;3=SL-022 元层变更——标注入账 + 强制 candidate `lake build` 阻断地板(**记录在案的 bootstrap 脚手架**;组件 C 所述保守扩展门取代此路径的目标为 deferred,相应保守重放/C0/证书机器已退役,不构成重建指令;改 harness 的成本与保守性义务仍在)。

### 7.7 strict 禁令与并集保证

**strict 严禁开启(τ=0 owner 裁决)**:不得要求分支追平 base,一致性须用别法解决。2026-08-10 窗口 dev 约 16 提交/小时、CI 约 344s/轮,追平 2.15 次/PR、48% PR 至少追两次;禁令反驳须同口径读数,不以“更安全”重开。
**一致性义务**是被验树即落地树。PR 入口固定 native `github.sha=M`,全部检查检出同一 M,候选判官以第一父 `B=M^1` 为数据检查 delta。普通 push 固定 `H=event.after`,按已核验的事件范围与登记展开的模式判断 hit,沿用 PR 的选工和源码检查;契约见第 9.5 条与 `ci-current.yml`。PR 只把 head/merge 缺口缩为 check-time M1/land-time M2:检查后 dev 前进可能落 M2,不保证严格同树,也不许可 strict。
**替代检测/缓解**:①准入容量只判本次碰过目录,阈值比全仓不变量留 1 格,使两个并发新增并集仍在界内。②全仓不变量留检测层,架构测试超限即红并裂桶(第 4.8 条)。③共享聚合物按第 4.5 条分片。④PR merge-tree CI 判 check-time union 错误,M1→M2 残余由 dev push CI 检测并快速勘正(第 7.8 条)。内容寻址的独立定理/前置、逐定理叙事及路径 GID 不因粗路径分类成为真交互;全仓目录计数/共享汇总才有聚合交互。
提高并集保证只能走**批量>1 的合并执行者**,构建真正落地树并先验,且先实证 `merge_group` 事件实际 workflow 来源/修订。〔守护:**硬(裁决)+软(记录)**·禁令归 owner,读数限上述窗口〕

### 7.8 可逆性、风险与检测红线

**预防贵、检测廉;可逆错误须可发现、可勘正。** 四态不要求全 closed,纪律 D 要求异常检出或入账;spec 第 11.14 节判词可诉允许判错、当庭勘正。按可逆性×风险分级:

- **不可逆/信任根/检测机制本身**(元层、Hearts、axiom、发布、检测/门控能力):事前 fail-closed 硬门。
- **可逆/低风险/内容工件**(诊断码、罕见编码、内容细节):允许错误,由 conformance/canary(spec 第 11.19 节)/审计发现,案号追踪、快速勘正与申诉。
**红线:检测机制与不可逆动作绝不降级。允许 open 不许浮账,允许错不许发现不了。** 不穷举无限绕过,投资有限合理防御、可观测性与快速恢复。
*成熟锚*:四态账本/纪律 D/判词可诉、SRE error budget、assume-breach、fitness function。〔守护:**半硬**·不可逆等事前硬门;可逆层靠巡检/canary/案号/申诉,分级细化 worth 与最小门槛〕

### 7.9 错误驱动的制度生成

**错误不可穷尽,实际出错即立制。** 新错误首次出现时按四步闭环:①按第 2.1 条检出/入账,只留有用结论(第 2.10 条);②当场定义该类处理规范(第 7.3 条),按需立类,不预建空壳或即兴;③可机器判的清理规则立即化为 lint/门/巡检,经保守扩展入塔;④先 delta-only 约束新增,再按第 6.2 条分批单 PR 补账,D 空后同门自动判全树,不留垫层。
错误是 harness 的燃料(生于忧患),每类只付一次学费;首次换永久规则,第二次同类即 harness bug,最高优先修器。*成熟锚*:免疫、回归测试、判例法、SRE 行动项、TDD 红先行。〔守护:**元准则+半硬**·SL-019 检查非消化结构化异常，目标 writer 校验所处理记录，SL-013 不产 finding；立制走 SL-022 与适用的保守扩展义务，回归与第 5.10 条避免重犯；同类范围靠对手官，避免逐实例过窄或过度门控。〕

### 7.10 有案防御与成本边界

**防的必须发生过,不能只想得出;没出过错不许立制。** 每个防御机制须能点名本仓案号、有效事故结论或有据外部判例,否则属臆想,应删。事故证成的机制仍须负担自身成本;SL-029 原分区门防自己无意削门有案可查,现按第 7.5 条改为警告且不再强制隔离,base 判官虽同有事故依据却因自锁成本按第 7.5 条永久禁用。恶意防御须有实际攻击者;无限攻击面不靠穷举预防,按第 7.8 条快速检测/勘正。
*成熟锚*:先定实际 adversary、YAGNI、post-incident controls。〔守护:**软**·事件真实性靠对手官;新增防御 PR 须引用案号/有效事故结论,缺则无效,不留过程档案(第 2.10 条)〕

### 7.11 同症状停手与根因处置

**同症状第二次即停处理实例,去修根因;不能修则停止该形态投入,量化、立案、转向。**
①**同类=症状相同 AND 处置动作相同**,不取表面相似;每个实例各有局部解释不消除系统性。把本次动作与上次逐字比较,相同即同类。
②**第二次即停手,不是停工**:转答“为什么会有第二次”,答出前不处理第三例。③权限内最高优先修器。④仅内容语义裁决、宿主能力、唯一真源归属等实际边界使修器不可达时,停止同形投入 → 量次数/单次成本/总量 → 立案或补既有单 → 转向独立工作。**投入前先查既有问题/卷宗**,不能探索后才查。等灯亮合法,边等边撞不合法;基础设施/缓存/脚本/CI/工具链阻塞优先第 5.5 条最小 hotfix,不扩张 τ=0 语义裁决权。
⑤停无效投入不降检测、不弃目标;当前形态产出为零须量化如实报,不以“还在推进”掩盖。第三次同动作、第三个局部解释、明知待裁决仍派同形下一轮均违规。
*成熟锚*:Andon、五问法、error budget、根因分析、报废前停产。〔守护:**软**·同类与及时停手靠对手官/反思;第三次仍同形处置的 PR/issue 须给前两次必要读数及不修根因理由,缺则该轮投入无效,不留过程流水(第 2.10 条)〕

### 7.12 信任地层与成本递归塔

**改 harness 永远允许,但越核心越贵;成本市场自动筛选。** 与内化塔(PZG 17.4)同构,不由人作准/不准裁判。

- **τ**:受管路径各有封闭信任地层;0 为不可伪造能力链/canonical writer/GID 代数/bootstrap gate/保护面清单等信任根,越大越外层,内容为 τ_max。
- **`C(τ)=C_leaf·α^(τ_max−τ)`,α>1**:内容≈免费,每向核心一层×α,信任根 α^τ_max。三种机器可算货币为验证宽度 W(独立席/异模型/人审数)、证明深度 D(lint→类型→Lean→保守扩展证明)、保守扩展义务 E。
- **承重保守扩展律**:`∀a, τ(a)≥τ: H(a)=admit ⟹ H′(a)=admit`,新 harness 不推翻旧 admit(可更严拒新坏,不可松旧判)。范围越核心越大,核心改动须证不破坏整塔。
- **递归**:改 τ 的保守性由更核心 τ−1 harness 判,至 τ=0 人类可信 bootstrap 注入;同层一致性不可自证(Gödel/PZG 16.2),塔顶成本不可判/∞。塔无封顶;dev-baseline 判 candidate 只是 inactive 旧例,现役不执行 base 代码。
- **筛选**:仅 `Benefit>C(τ)` 才改;成本梯度排轻率改动、容真正收益,对错/成本机器算,不需人判准入。
*成熟锚*:反射、PZG 18.11 成本单调/17.8 Con 燃料、保守扩展、庇古/科斯定价、proof-of-work。〔守护:**元准则+半硬**·τ/C 可算、保守律可机器验不等于已有执行器;旧 golden 重放/C0/证书机制均 inactive。更核心层验证、τ=0 可信注入且顶标 open;落地的 harness τ 机制仍 open,属 τ=0 元改,立永久工单渐进实现〕

### 7.13 自主解锁与停用成本形

**解锁必须有成本、有账本、错误可放大检测**,满足三者 AI 自解、不碰人;现役成本为候选判官+SL-029 警告+独立对抗评审,不以 base 判官/`verify-conservative` 为成本。停摆等人、裸 admin 零成本捷径、把 τ=0 一概推人均不成立;记录/恢复是问责,不抵成本。
**INACTIVE·旧成本形**:“base 可证安全修+独立评审”、base 标签 AdmissionEffect 的负例地板过滤、base-owned 自锁检测器/回归、候选驱动证书及“永不候选自判”均为停用机制,不作现役解锁凭据或复建指令。旧 verify-conservative 由 `--judge-root` 指定 `dotnet $JUDGE_DLL` 且只认退出码、base 不复核,允许候选 `return Accepted`,故该旧证书有漏洞;不改变当前由候选自审的明确权威(`38b865a59c`,第 7.5 条)。
**账本与放大检测**:保留必要安全论证、PR 与独立评审结果,不留过程/回执副本(第 2.10 条);解锁后立即恢复门和检测,解锁者自身错误同样须很快被放大检出。旧 ceremony/保守重放再判义务 inactive,不得为它重建退役机器。
**自锁与真红**:门对 no-op/revert 也 fail 是自锁、未作区分检测,越过不降级;能区分候选、只红坏者是真红,越过即降检测,严禁。旧“仅 base-owned no-op 自锁证明后才允许候选参与+base 回归背书的 admin”条件逃生舱亦 inactive;现役撤因例外仅依第 7.14 条。

### 7.14 现役因果撤因与四条件恢复

**TEMPORARY·现役撤因通道**:dev 全部 required checks由绿转红且机器归因到 first-parent merge 后,其 **exact inverse revert 可 admin merge、不等自身 CI**。owner 原话「**revert 是在恢复,相当于时光完整倒流**;**倒流回来的状态,不需要判官验证**」。这是撤回已验证部分的恢复,不产新状态。
**现役条件恰四项 AND**:①只恢复可逆面,不触冻结/atom/内容;触及则正常门+既有 revocation/errata。②PR 引 dev 红具名判词原文及肇事 merge SHA。③合入后首个 dev push 全部 required checks必须真跑并留结论,只免自身等待不免落地检测。④仍红即未恢复,继续定位,不得二次绕过。只授权撤因,不扩修器/内容/任何前向变更或 admin 权限,第 7.8 条不变。
**精确逆**:`git revert -m 1 <merge>` 完整撤那一笔而保留后续提交;落地树不必等于 last-green 或任一祖先整树。
**先归因撤因,再修器**:钉 last-green run/SHA、first-red run/SHA、failing dev SHA 第一父与全部 required checks具名判词,沿 first-parent 找绿→红 edge。该 edge 只给候选 transition,还须过**因果门**:最小复现/反事实固定其他输入,只移除候选 delta 即消除同一判词;显式对齐 `BaseSnapshot`/candidate 输入版本,排除滞后一拍。未闭合即 `ASSUMED-UNVERIFIED`,继续诊断,不得因及时而猜撤无辜 PR。
归因成立立即开该 merge 的逆 PR,不排无关 PR 在恢复前;自身被红门挡可援上述四条件。不得借此删冻结状态片、删改 atom 或绕过冻结状态删除的现行判定。逆 PR MERGED 才算落地,其后首个 dev push 全部 required checks全绿才算恢复;仍红按新判词诊断,不把 merge 冒充完成。
**撤因与修器两个 PR**(第 6.2 条):根因修复走正门,CI 分类/逐原 PR 集成/稳定条数依第 8.12 条,多层判官改造依第 8.14 条,最小单层 hotfix 依第 5.5 条直达 dev。与第 8.15 条并行:内容 lane 可先改投 `integration-theory-<date>` 自保,不必等恢复;改投不能替代撤因或声称 dev 已绿。
**必要反例**:#4198 在健康 base 上是真 revert,自身 engineering 224/225、1 fail,故无条件放行纯 revert 会隐藏真红。其余反例读数与核实范围见 SPEC §11.28（CLAUDE.md §7.14）。候选 edge 不等于根因,计划须读 BaseSnapshot、candidate 程序集及测试发现输入,不能由 base 独定。
〔守护:**全软+deferred**·归因、字段/引用由判词、复现/反事实与对手官核验。恢复结果须列 failing run、具名判词、归因 merge SHA、revert PR、恢复后首个 dev 全部 required checks run,PR 引判词原文与已归因 transition SHA。当前 tools/.github **no consumer/deferred**,有无字段现役门同判,正文可改,不称硬投影。未来升硬须候选判官中经独立评审核对的消费者(现役 SL-029 警告不提供分区保护)读取不可变 SHA-bound 工件,编辑使门失效,fail-closed 验上述时序。旧 base `pure-revert-detect.sh` 直通 classifier inactive(删除 `7ffc6b054a`),本款无机器放行;若重建只能候选规则,依第 7.13 条自锁条件并补四项判据与两维反例集合,禁 base 脚本/CI 直通〕

### 7.15 deferred 全路径精确逆目标

**DEFERRED·更广终态(no current consumer)**:owner「**未来你不能用管理员权限,而是规则允许**」的目标是 CI 识别 revert 后三 job 跳过全部重步骤直接产成功 required checks,由 auto-merge 合入,全程无人无特权(第 7.16 条)。该目标未有当前消费者;第 7.5 条与第 7.14 条 的现役禁令不许 base 侧自动 classifier 或 CI 直通。本款不授权新 classifier/CI bypass/其他机制;合规实现建成前仅四条件临时 admin 通道可用,建成后停 admin 路径。
**DEFERRED 目标的判据恰好三项,不多不少**:①**精确逆**——逐 path 比对 OID / mode / gitlink **四组反向相等**(候选新 == 目标旧 ∧ 候选旧 == 目标新),path 集合完全相同(`--no-renames`)、**无额外 path**;②**目标须为 first-parent 链上的 merge**,即一个 PR 的落地单位;③**逃生舱自身不得被该 revert 触及**。该目标**不需要**再判「门是否自锁」——倒流回来的状态不需要判官验证,**判它是不是倒流就够了**;**不限作用路径**,任何 PR 的精确逆都属其目标范围,**不设 harness-only 之类的路径白名单**——「一模一样逆某个 PR」本身已经是最强的约束,再加路径限制是重复设防。
**DEFERRED 目标中的冻结恢复边界**:上述「不限路径」的 owner 具名裁定包含含冻结条目 PR 的精确逆。当前成员身份按 `Golden/Frozen/state/<module>.lean.json` 状态片，冻结状态删除的现行判定不变。目标的倒流语义是:那些条目本就不属于被撤销的那个状态,删除它们是**恢复**而非**解冻**,与第 1.3 条「勘误 ≠ 解冻」同向,由「精确逆某个 PR」这一机器判据代替 revocation 的人工判词。该目标只覆盖「某个 PR 的一模一样逆」;任何**非精确逆**的冻结条目删改仍遵守冻结状态删除及 errata 的现行判定，SL-008 对它不变。凡依该目标删除冻结条目,PR 说明须列出完整被删条目以供追账;此 all-path/frozen 范围**不进入现役四条件 admin 通道**。
**DEFERRED·尚未统一的来源边界**:第 7.13 条的自锁判别与第 7.14 条 的四条件恢复操作面,和上述不另判自锁、全路径三条件目标的资格面并未统一。两面分别保留,不合成七条件、不选择其一替掉另一面;更广目标不得冒充当前放行规则。

### 7.16 稳态全自主与无须人审铁律

**稳态全自主:对错机器判、方向 open 驱动、错误检测勘正自增 harness;人只创世一次 + Gödel 顶标 open(终态)。**
> **〔永久铁律·此条永不改(不可修订、不可加例外)〕 harness 完全禁止任何"需人审"门。**
> 一切准入/门控/合并必须**机器可判**——形式验证(Lean kernel 无 sorry 无私 axiom)+ 多模型对抗 + **candidate build/test/selftest、Lean/kernel、候选自带判官的 `check --protected-base`、冻结账本**。**任何门一旦产出 "requires external human review / 需人审 / 等人裁决 / awaiting human" 之类结果,即判定为 harness bug**,须立即改为机器门,machine-decide admit/reject,**绝不得让任何工件因"等人审"而阻塞**。
> 人只做两件**不可机器化**的事,且都**不是判断**:①**创世一次**(τ=0 内容寻址、公开可独立验证的初始态,信任来自可验证非背书);②**授权不可逆物理动作**(付费/平台账号/物理删除等能力-资源缺口,是"等灯亮"的 open 约束,满足即机器自动激活——不是让人判对错)。除此之外**系统里没有一处"最后要人来判"**;Gödel 顶诚实标 `open`(不可判是逻辑性质,非"轮到人")。
> 具体执法(自主解锁与成本边界见第 7.13 条):SL-022 等元层变更由保留的机器手段判定与收口——candidate build/test/selftest、Lean/kernel、**候选判官**(候选自带;base 判官已永久禁止,第 7.5 条)运行 `check --protected-base`、冻结账本;其中 rc=3 如实表示 `protected-surface change (SL-022); content checks passed`。本铁律守的是“门不得退回给人”，不守某台具体机器。本律是第 2.2 条(对错机器判)、第 2.5 条(人只授权不可逆动作)、第 7.12 条(改核心按 τ 付机器可算成本)、第 7.16 条(稳态全自主)的收口与硬化——**永不改**。
**终态人完全不参与**:本仓项目指令各章的“靠人/人类门控/价值选择/τ=0 人审”均是 bootstrap 临时脚手架,随对应机器门建成移除。对错由 Lean+多模型对抗判;方向由 open 队列(未闭 residual/两颗心脏/Frontier)给边界,但当前无现役机器选择器,下个建设单元选择仍 open,不以人判断替代或在此另设政策。错误经检测、勘正、自增 harness 保守扩展;能勘正的 revert/errata/判词可诉(spec 第 11.14 节)无需授权,τ=0 由升层保守性与一致性检测判。
**四态穷尽,无“人判断”态**:①机器可判的对错/τ 成本,方向策略仍 open;②Gödel 不可判 open/sorry,对任何 judge 同为逻辑边界;③内容寻址且公开可独立验证的初始状态(声明哈希/一致性/保守扩展),可信来自透明可验而非背书,bootstrap 是建此状态而非人授权;④能力/资源/付费/平台/物理操作待满足的 open 约束(spec 第 11.9 节超仪注册表),满足即自动激活。agent 的 meta-judge 也是机器判断,没有问人位置。
**第 7.8 条红线不变**:渐进拆脚手架必须先有更强机器门,不得移除检测。每建一块方向 worth/保守验证/内容寻址信任/检测勘正机制,拆对应人审/admin 脚手架;脚手架自身只是按机器判决代行。`enforce_admins` 任一值都不是有效机器锁,不能替代独立治理的组织级 ruleset/角色+审计,保证仍 open(第 7.1 条)。
*成熟锚*:自主自治系统、控制论自组织与负反馈自稳、适应度函数内生方向、内容寻址信任(创世块/Merkle,可信来自可验证非背书)、超仪注册表"等灯亮"、Gödel 边界对所有 judge 等价(非人独有、非机器短板)。
〔守护:**元准则**·四态穷尽(机器可判 / 标 open / 可验证初始态 / 等灯亮 open 约束),无"人判断"态;稳态由机器门保障;渐进拆脚手架,红线"先有机器门才拆"〕


## 8. 工具、宿主作业、等待与 CI 真跑

### 8.1 分层 make 入口与器谱

**一器一门,门随层设**:构建/发射/校验/开工走所属层唯一 make 入口。根 `Makefile` 管内容(`make test` 增量数学门,`make help` 活器谱);固定源码包的 `tools/Makefile` 管工具([完整解决方案测试](docs/CONTRIBUTING.md#test-the-full-managed-solution)及 build/selftest 目标,在主仓用 `make tools-help` 查看固定命令参考)。层内只委托 canonical 实现,跨层零配方复制,哪层坏修哪层。
**有 make 目标就走目标,不现搓配方**:`make lean LEAN_TARGETS=…`/`make lean-report-scoped LEAN_TARGETS=…`、`make check-fast`(快速结构测试)、`gate`、`test`、`worktree KIND=x NAME=y DEST=<主检出父目录>/trureturing-<session-id>`、`worktree-clean`、`pr HEAD=branch MESSAGE=file [AUTO_MERGE=0] [DRAFT=1]`、`lean-cache-ensure`、`lean-cache-{to,from}-github-without-mathlib`、`emit/ingest/deposit/cover`。pr 与 pr-open 同义,以消息首行为标题,建 PR、隔离 App token、默认 arm auto-merge 并同步等 required CI;`AUTO_MERGE=0` 关闭自动合并,`DRAFT=1` 创建草稿后直接返回、不 arm、不等 CI;不外套轮询。canonical 器的前置/失败/收据契约受测试约束;需重复三遍先铸器并接 make,不留 scratchpad。〔守护:**软+硬投影**·sleep 可搜而原语可用性不可 lint;完成依赖等待须给原语名或哨兵退出码,不认等了多久〕

### 8.2 本地早反馈与远端 CI 并行

**本地 Lean 核验默认定向，全量须显式确认。** 需要 Lean 核验时，用非空 `LEAN_TARGETS` 的 `make lean` 或 `make lean-report-scoped`，覆盖受影响的目标及其必要依赖。全量编译及其间接入口仅用于用户明确要求的整库核验或定向检查无法覆盖的具体集成义务。确需全量时，先说明所需范围及原因，再在每条入口命令中显式传入 `FULL_BUILD=1`：`make lean FULL_BUILD=1`、`make lean-cache-prepare FULL_BUILD=1`、`make warm-donor FULL_BUILD=1`；`build`、缓存生产及其他间接入口同样适用。`make gate` / `ci-unit` 先用 `make gate-plan` 判断范围，若选择会触发全量编译的检查，调用时也须显式传入 `FULL_BUILD=1`。直接脚本调用将 `FULL_BUILD=1` 写在该条命令的环境赋值中，不能用空目标、裸 `lake build` 或默认导出变量规避确认。缓存缺失、报告失败、重试和“最终检查”均不自动构成全量理由。Make 全量入口及其直接脚本入口在缺少 `FULL_BUILD=1` 时拒绝执行；CI required checks 保持原有范围，全量 CI 作业须在调用处明确确认，不要求再跑一遍本地全量。〔守护：**硬+软**·入口强制确认参数，必要性由指令与评审核对〕

本地检查使用与 CI 相同的独立程序。器代码迭代用 `make check-fast` 与定向项目测试;数学迭代用非空显式目标的 `make lean LEAN_TARGETS=…`；需机器可读声明、公理与材料时，先用 `make lean-report-prepare LEAN_TARGETS=…` 编译缺少或过期的输入和工具，再用相同目标运行 `make lean-report-scoped LEAN_TARGETS=…` 提取报告。`make deposit GID=…` 按所选 GID 构建报告并执行冻结。`emit` 从所选 Scribe 的类型化声明引用取 Lean 输入；这些本地入口只构建目标、其准入检查点名的 utility 输入及各自 import 闭包。定向报告绑定其输入范围，空范围、解析失败、缺失或陈旧输入非零退出。`make test [BASE=<commit>]` 按变更路径准备定向输入、生成所需局部报告并执行 check-current。`make gate BASE=<commit> [PURPOSE=pull-request|push]` 调用钉版的 `trureturing-ci-check local-gate` 运行与 CI 相同的适用单元、子检查、测试过滤器及 TRX 校验,只把固定 base 当数据；本地包含 staged/unstaged/untracked 与 rename 两端,不删除 remotes；`make gate-plan` 仅输出选择。定向测试 `StrataLint.TestEvidence.Tests`、`StrataLint.Engineering.Tests`、`StrataLint.Configuration.Tests`、`StrataLint.Runtime.Tests`、`StrataLint.FileMap.Tests`、`StrataLint.RepositoryFileMap.Tests`、`StrataLint.RepositoryConfiguration.Tests`、`StrataLint.Rules.Tests`、`StrataLint.Engine.Tests`、`StrataLint.RepositoryContract.Tests`、`StrataLint.ResourceObservation.Tests`、`StrataLint.RepositoryTopology.Tests`、`StrataLint.ReportSupervisor.Tests`、`StrataLint.InstructionContract.Tests`、`StrataLint.Cache.Tests`、`StrataLint.Cache.Native.Tests`、`StrataLint.Cache.Release.Tests`、`StrataLint.PlaybookScript.Tests`、`StrataLint.DeclaredTemplate.Tests`、`StrataLint.CliIntegration.Tests`、`StrataLint.LeanReportScript.Tests`、`StrataLint.WorktreeContract.Tests`、`Trureturing.Truth.Tests`、`StrataLint.LeanCacheScript.Tests`、`StrataLint.ArchitectureTests`、`StrataLint.WorkflowScript.Tests`、`StrataLint.Scribe.Tests`、`StrataLint.ScriptTests`、`StrataLint.Tests` 或 `StrataLint.Lean.Tests` 时，用 `make test-project TEST_PROJECT=tools/tests/<项目>/<项目>.csproj`，可附 `TEST_FILTER=…`。在主仓根目录使用完整的仓库相对项目路径。定向测试不接受绝对路径或解决方案路径，失败时不回退到 Tools 整包。无参数的完整解决方案从主仓根目录按[全量测试步骤](docs/CONTRIBUTING.md#test-the-full-managed-solution)运行。

按 `delta.local-ci` 核对本地与远端结果。Local WIP checkpoints may remain unpublished; publication requires a complete, currently checked source/projection unit. 本地保存遵守 §6.1 的时点；发布边界完成后及时推送，必要的其余本地核验与 CI 并行，不以完整本地验证作为推送前置。源文件或投影输入变更后，发布前重跑受影响的生产者及检查；连续 WIP checkpoint 以明确的 publication base、publication tip 与两者间的累计 diff 标识同一完整评审单元，不要求压成一个提交，不重写已发布历史。改 CI 自身仍按 §8.12 核验真实事件。

### 8.3 worktree 与 Lean 缓存入口

**普通 CI 与受保护分支缓存。** PR 和 push 按候选的实际变更编译选定 Lean 目标与依赖，执行对应 Scribe 和测试检查，并只读恢复缓存。受保护的 `dev` 非删除 push 触发独立整库缓存刷新作业，与手动 build 共用仓库级串行队列。用 `make pr-watch PR=<编号> HEAD_SHA=<完整提交 SHA>` 等待固定提交的 required 检查，同一 PR 的同一提交只启动一个等待任务。失败时读取对应 job 的诊断。见 [spec A22](docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)。

**项目缓存的本地恢复。** dev 主检出使用 `make lean-cache-from-github-without-mathlib` 恢复项目编译产物与原生模块报告。已有私有 build 可显式指定 `REFRESH_STALE=1` 替换。linked worktree 用 `make lean-cache-ensure FULL_BUILD=1` 从热的主检出播种。显式候选 Release 验证按 spec A22 执行。

普通 PR 和受保护分支 push 的 required CI 为选中的每批目标运行 `lean-report-prepare` 和 `lean-report-scoped`，报告覆盖目标、utility 输入及 import 闭包。独立 Actions producer 和执行构建的 Release publisher 使用 `make lean-cache-prepare FULL_BUILD=1` 编译所需程序和输入，由 Lake 逐模块生成或复用报告。续跑保存未完成的原生工件。完整快照须由成功的准备命令和本次调用的工作量记录确认。

**Start with compatible reuse** according to section 6.1. In particular, observation-only tasks need no new tree or cache preparation. For edits or builds that write, validate and reuse a suitable linked tree first. When isolation is needed, choose the creation command and destination under §6.1 for the checkout’s cleanup policy.

**普通任务按目标使用本机 Lake 缓存。** 创建 worktree 和编辑文档无需准备 Lean 缓存。在干净的主 `dev` 上运行 `make warm-donor FULL_BUILD=1`，会将支持原生缓存的构建产物及输入映射写入当前工具链的本机 Lake 缓存，同时保留主检出的构建输出。定向核验使用 `make lean LEAN_TARGETS="<非空模块列表>"` 或 `make lean-report-prepare LEAN_TARGETS="<非空模块列表>"`。Lake 复用当前工作树的有效产物，从本机共享缓存读取命中项，在工作树内编译目标及其缺失依赖。Git 依赖源码按 manifest 固定的提交取得。定向分析 `make lean-report-scoped LEAN_TARGETS="<非空模块列表>"` 从编译产物提取报告。

独立播种使用 `make lean-cache-ensure FULL_BUILD=1`，在命令行显式传入参数。仅全量路径可从兼容 donor 以 clonefile 播种。定向命令的 `LEAN_CACHE` 收据包含 `method:"lake-local"` 和 `clonefile_attempts:0`。编译工件与模块报告的缓存契约见 SPEC A22。

### 8.4 诊断信号与产生处的质量

**用器看征不看愿,原材料在产生处保证质量。** 判结果看退出码、判活看 CPU 增量、完成看哨兵与产物,不认耗时、静默、口头。误导信号须修 producer harness,不把反复警惕的负担转给读者;输出须按实例/时间窗定标、一信号一义、唯一权威、坏即显式 fail-closed,以“好原材料无法被误读”为目标。
**读数口径**:过载只认 CPU idle%+memory_pressure,不拿混入阻塞/等待线程的 load average 判断;append-only 日志计数分本次 boot 的 current/full/last,不裸计全史回答现在;索引、窗口与口径须随计数。按 `evidence.program-state` 认命令真实哨兵。exit=143 须对齐 sync 时间戳区分 restart/watchdog;codex 归因另守第 8.5 条。被信号骗一次即补产生处,缺工具先铸,同类新事需重复三遍先铸器(第 7.3、7.9、8.1 条)。

### 8.5 codex 异常的实际日志硬门

**【硬门】codex 失败/超时/无结果及 sshx 异常退出/abstain,必先读实际日志,禁猜。** 未读原始日志前不得归因、写事故结论、提本仓/上游 issue、报完成或按表层症状选修法;表层只证明观察者没看见,不证明 codex 行为。
**权威输入**:CLI rollout `~/.codex/sessions/YYYY/MM/DD/rollout-*.jsonl`;载体若有实际 prompt、stdout/stderr、退出码/终态信封也须读,不能假定收到的题等于派发意图。按动作与时间戳看相邻间隔、命令频次及终止方式:连续活动≠hung,0% CPU≠死(可在等构建),超时≠题难,空 stdout≠未干活。不能把验证器失败当数学难度而让步命题。
**结论必须引用实际存在日志路径**,缺引用/路径不存在即归因无效,须撤回重做,不是待补证据。按第 2.10 条只留必要结论和来源,不拷贝日志或保存过程。〔守护:**硬门(行为)+半硬(机器)**·路径存在性可判,尚无 lint,#707 仍须先解 CI 路径不可移植问题;到位前由评审守,尚未 lint 不豁免〕

### 8.6 宿主作业所有权与后台边界

**长任务走宿主后台作业机制,不 shell 甩后台**:Claude Code 用 Bash `run_in_background:true`,其他宿主用等价作业/会话句柄。预期超前台预算或时长未知的 本地检查/gate/lean-report/worktree/全量 dotnet test/codex/sshx/CI 等待均适用;Bash 前台 timeout 上限 600s,更大值截断并在 10m 以 143 杀任务。
一条宿主调用承载真实长任务,内部 wait 全子进程,真实退出码落哨兵,判绿只认它。禁 `nohup … &`、`(…) &`、`setsid … &` 让 launcher 先返回:其 exit 0 不代表任务完成,宿主可能清整进程组;脱离生命周期/通知后 pgrep 也不能判完成。并行开多个宿主作业。
**例外**:脚本内部并发 `&` 后 wait 收拢合法,但 **& 与 wait 必须在同一条命令**,启动器返回前等完全部子进程,不能事后补 wait。写命令时核“返回时真实任务结束了吗”;对象是程序实际行为,非对 detach 的印象。`seat.sh dispatch` 等席位全生命周期才返回。无宿主完成信号易衍生 sleep 轮询,第 8.7、8.8 条仍适用。
**进程终止归属**:只终止本任务自己创建、并持有其 pid 或进程组句柄的进程,如自己的子进程、`start_new_session` 创建的组或宿主作业句柄所指进程。
禁止按命令名、参数或路径模式跨进程终止,包括 `pkill -f`、`killall`、按 `ps | grep` 结果批量 `kill`;同机多个驱动者与席位共享 runner 名、`codex exec` 参数、`claude` 参数及 `<主检出父目录>/trureturing-*` 路径前缀,按模式匹配会终止其他会话的工作。
本树 cwd 只用于列出遗留进程候选,不单独构成终止依据;终止须凭本任务自己创建并持有的 pid/进程组句柄或宿主作业句柄确认归属,无法证明就不动,只报告。操作要求见 [`docs/implementation-brief.md`](docs/implementation-brief.md)。
〔守护:**软+硬投影**·shell 文本可搜,意图不可 lint;进程终止归属为软约束,靠评审;完成须给真实哨兵退出码。转录自审须同时判①尾随 & 且同命令无 wait;②已知长任务在前台且无后台选项。已知类含 `seat.sh dispatch`、`mise --quiet exec http:trureturing-nyx-broker -- trureturing-nyx-broker ask`、`make {lean,lean-report,本地检查,gate,worktree,pr-open,cover,cover-batch,deposit,emit,ingest,test}`、`dotnet test`。只查①会漏②,运行输出/判词绿也不能证明未违规。匹配限定命令位置(行首、`;`、`&&`、`|`、`$(` 后),先剥 heredoc 体,不整命令豁免,避免散文/源码假阳与体外漏检。`mise --quiet exec http:trureturing-transcript-selfaudit -- trureturing-transcript-selfaudit` 统计 Bash 调用与阻塞式任务读取，输出违规和合法计数。按用户指令行号分窗的挂钟与第 8.3 条裸 lake 另据转录核对;每次反思必跑,只留有用结果不存转录副本(第 2.10 条)〕

### 8.7 原生同步等待与外部轮询边界

同一研究线的编排者可从主仓根目录查看探针、实现及架构、质量、测试三个评审席的最新判词。导出派发时的 `LANE_FLIGHT_PREFIX`，若当时指定过运行目录，也导出同一 `LANE_RUNS_ROOT`。将 `lane` 设为派发时的研究线名称，然后运行：

```sh
mise --quiet -C Meta/research-seat-attempt exec http:trureturing-seat-attempt -- trureturing-seat-attempt --lane-verdicts "$lane"
```

每行给出席位、尝试目录和判词。没有结果文件的席位显示 `none -`。

派发同一研究线的一个席位时，导出本次会话唯一的 `LANE_FLIGHT_PREFIX`，设置研究线名称 `lane`、席位 `role`（`probe`、`build`、`arch`、`qual` 或 `tests`）、简报绝对路径 `brief` 和该席独占的工作树绝对路径 `worktree`。从主仓根目录解析派发脚本的安装位置并运行以下命令。

```sh
mise --quiet -C Meta/agent-scripts install http:trureturing-agent-scripts &&
agent_root=$(mise --quiet -C Meta/agent-scripts where http:trureturing-agent-scripts) &&
mise --quiet -C Meta/research-seat-attempt run dispatch-lane-seat -- "$agent_root" "$lane" "$role" "$brief" "$worktree"
```

重试延续该席的尝试编号。找不到简报或工作树时返回 2。派发器或 runner 失败时返回 3。

**等待 PR required checks。** 跨仓操作优先使用目标仓库的 `pr-open`、`pr-watch` 入口。目标仓库没有专用入口时，从当前 PR head 的检查链接取得各条必需 Actions 运行的 run ID，用 `gh run watch <run-id> --interval 300 --exit-status` 等到结束，合并前核对该 head 的全部必需检查。本仓已提供原生入口，按第 8.11 条执行。 同一 PR 的当前 head 只用一个仓库原生 watcher。禁止用 `gh pr checks --watch`、`gh run watch`、API 或自写循环等待这组检查。watcher 不可用时，该 head 的检查结论记为未验证。

**等待单次 GitHub Actions 运行。** 检查 push CI 时，先用 `gh run list --event push --branch <分支> --commit <完整提交 SHA>` 确认此次推送触发的目标 workflow 和 run ID，再在宿主后台作业中执行 `gh run watch <run-id> --interval 300 --exit-status`，每五分钟刷新一次，直至运行结束。其他事件触发的 Release 发布或缓存重建，确认对应 run ID 后执行 `gh run watch <run-id> --exit-status`。同一 run 复用这个 watcher，收到完成通知后读取退出结果。不要在 watcher 外反复调用宿主的 `wait`、`gh run view` 或另起等待循环。

**其他等待有原生同步阻塞原语时就使用它。** 用一个宿主后台作业运行对应原语，如子进程 `wait` 或 make。

**Make 作业。** 将 `make` 作为宿主作业的前台命令，保留作业句柄。作业完成时读取真实退出码。交接使用历史日志时，读取最后一行以 `EXIT=` 开头的记录。例如 `EXIT=2` 表示 Make 失败。日志尚无该行时，通过原作业的完成通知接续，退出值仍待确认。

**sshx 研究席。** 派发时保存载体的作业句柄、flight ID、attempt 和启动回执。收到对应作业的完成通知后，按回执读取这一尝试的状态、结果与 completion sentinel。恢复时可用同一版 `run-codex-worker.sh --project-paths --flight-id <id> --attempt <n>` 还原路径。读取 `status.json` 的 `reason_code` 并核对运行器退出码。缺少 sentinel 时保留运行器的失败结果。

收到终态通知后，负责研究线的编排者可用下列命令一次收集该次尝试的报告。从已安装组件的主仓根目录运行，把 `worktree` 设为受检工作树的绝对路径，`flight` 和 `attempt` 取自启动回执，首次尝试为 1。命令从启动时的临时目录读取 status、结果和完成哨兵，报告工作树的改动、合并结果及匹配的 PR。

```sh
mise --quiet -C Meta/research-deposit exec http:trureturing-research-deposit -- trureturing-research-deposit --collect-lane "$flight" "$worktree" "$attempt"
```

`COLLECT_OK` 表示报告已收集。研究线的处置依据是报告中的席位退出状态、工作树和 PR 状态。缺参数、缺状态文件和无效工作树分别返回 64、65、66。

从主仓根目录查看进行中的研究线时，将 `lane` 设为派发时的名称。若当时指定过 `LANE_WORKTREE` 或 `LANE_BRANCH`，也导出相同的值。

```sh
mise --quiet -C Meta/research-deposit exec http:trureturing-research-deposit -- trureturing-research-deposit --lane-status "$PWD" "$lane"
```

报告列出本地提交和工作树状态、远端分支提交，以及开放 PR 的草稿状态和检查结果。工作树已回收时仍可读取远端和 PR。

交接时只有未完成 Make 日志、或只有旧席位的 flight 与 attempt，可以在宿主作业里启动一次对应命令。它订阅文件系统通知，在目标记录出现或到达 `AWAIT_DEADLINE` 时返回。

```sh
mise -C Meta/operator-completion exec http:trureturing-operator-await -- trureturing-operator-await make "$logfile"
mise -C Meta/operator-completion exec http:trureturing-operator-await -- trureturing-operator-await seat "$flight" "$attempt"
```

命令返回 0 表示已读到记录，124 表示截止时仍缺记录。收到宿主的完成通知后，按上文读取实际工作结果。

**其他确无原生等待原语的外部状态才可有界轮询。** 间隔对齐实际事件节奏，每轮给时间戳和关键读数，开跑前固定判据。临时读数供判断，按第 2.10 条处理。

### 8.8 完成通知与唯一等待通道

按 `job.wait` 选唯一等待通道。宿主会主动通知时，禁止另用 `TaskOutput` 或同类接口等同一作业，通知后按路径读取产物一次。无通知的外部事件依第 8.7 条，PR required checks 依第 8.11 条。
*成熟锚*:事件驱动、单等待通道、回调/epoll、收到事件后消费、弃用 API 不因可调而沿用。〔守护:**软+硬投影**·转录可枚举 block=true/timeout 违规;现役自审器 `judge()` 三元组的 (iii-a) 枚举 TaskOutput block=true,(iii-b) 判 Bash 同时含 sleep 与宿主 `.../tasks/*.output` 路径。`--selftest` 15 例含通知后单读/只 sleep 无任务路径/创建后台作业三阴性对照,防过度收紧。器不在任何门,CI 无会话转录,每次反思自审才生效,不称硬门。反例两维为非 sleep 延时、变量间接路径、非 Bash、宿主目录布局变化,以及无人运行;尚未 lint 不豁免第二等待通道〕

### 8.9 所有脚本的通用性与可复用工具的仓库居所

**所有脚本必须通用,不得绑定本机。** 本条覆盖所有语言、目录和调用方式的脚本,包括 agent、构建、CI、运维、实验、一次性探针、搬运胶水及命令或配置内嵌脚本。禁止写死个人用户名、主机名、本机绝对路径、固定 checkout/worktree 位置、工具安装位置或个人缓存/日志目录;禁止隐式依赖个人 shell 启动文件、alias、已激活虚拟环境、私有全局配置或未声明的环境变量。
**环境差异必须成为显式输入。** 项目内路径由脚本位置或显式指定的仓库根定位,不得假定调用者的当前目录或仓库克隆位置;外部路径、服务地址、凭据和运行选项通过参数、配置文件或有文档的环境变量传入,默认值不得夹带本机配置。启动时校验必需输入、工具及版本,缺失即明确报错,不得静默回退到作者机器的私有目录或配置。声明支持的平台与依赖及可复现的安装方式;平台差异通过明确的能力检测与适配处理,不得把当前机器环境当作通用前提。
**Python 依赖缺失必须安装后再继续。** 若实际使用的 Python 解释器报告 `ModuleNotFoundError` 或 `ImportError`,用同一解释器的 `python -m pip` 将缺失包安装到该解释器的全局 site-packages;系统 site 不可写时使用该解释器的 user site。标准库在目标版本缺失时安装对应版本的官方 backport/兼容包。安装后立即用同一解释器验证 import,再重跑原失败入口;不得用临时 `PYTHONPATH`、仓内临时 shim、切换到另一解释器或跳过测试掩盖缺库。记录实际解释器、包名和版本,并保持脚本的声明依赖与安装方式可复现。
**可移植性须按实际范围验证。** 交付时在不同工作目录、包含空格的路径及不加载个人 shell 配置的环境中验证适用入口;未验证的平台或条件须明确说明,本机跑通不等于跨环境验证。宿主能力配置的例外不豁免脚本通用性。〔守护:**软**·通用性与验证范围靠实施及评审,本条不宣称已有全脚本可移植性机器门〕

**可复用工具由所属仓库跟踪。** 跨会话复用的自审、落地和巡检工具须纳入版本控制。Agent 脚本在 [trureturing-agent-scripts](https://github.com/the-omega-institute/trureturing-agent-scripts) 维护，主仓通过 `Meta/agent-scripts/mise.toml` 指向固定发行。工程工具在相应组件仓维护。`agents/` 宪章封闭面由 SL-000 拒脚本。禁放 `~/.claude`、scratchpad 或其他宿主目录，以便多机共享、PR 验证和积累修复用例。
仅本会话一次性探针/搬运胶水可例外存放仓外,不豁免上述通用性要求,判据为第二次是否还用;被 CLAUDE.md/记忆/skill 引用即跨会话,必须入仓,仓外引用按第 9.2 条悬空。胶水入仓不因此欠单测债(第 9.1 条)。*成熟锚*:monorepo tooling、vendoring、IaC、可移植性。〔守护:**软+硬投影**·归属靠评审;CLAUDE.md/skill 工具路径须仓内 tracked,指向 ~/或 scratchpad 即红〕

### 8.10 语言服务器与语义读数

**语义分析用编译器/语言服务器,不拿文本当语义**:C# 用 C# LSP,Lean 用 Lean LSP;查引用/定义/调用可达/模块互依均如此。缺语言支持先装/配,实测成功再分析,不退回 grep 猜。
文本可用于字面量、禁令词/魔法串、注释/文档、粗筛后逐个语义确认,以及 LSP 覆盖不到的 shell/Makefile/YAML。符号工具也会因定位错误产假读数,必须说明完整口径:哪个符号、哪个位置、采集方式。
Lean LSP 内置 `lean --server`,无需另装;C# 由官方 `csharp-lsp`(`lspServers.csharp-ls`,`.cs→csharp`)提供。**宿主能力例外**:`.claude/` 被 `.gitignore` 排除,LSP 配置不随仓分发,与 codex 搜索同属本地能力;本律约束分析方法,不承诺可移植配置,换机须实测可用性(第 8.9 条例外)。〔守护:**软**·方法真实性靠评审;承重符号结论须在 PR/判词给工具+符号+位置的语义读数采集方式,只给 grep 不承重〕

### 8.11 PR open/watch 的消息与退出契约

用 `make pr HEAD=b MESSAGE=file [AUTO_MERGE=0] [DRAFT=1]`（同 `pr-open`）调用钉版 `chrono-pr pr-open`。消息文件首行是标题，其余为正文，不经 Make 或 shell 展开。按显式 HEAD 核对远端分支并固定 SHA，隔离 App 凭据。默认开启自动合并并等待 required checks。`AUTO_MERGE=0` 仍会等待，`DRAFT=1` 优先，建草稿后返回，不开启自动合并或等待。只需创建或复用时用 `make pr-open-only`。

`make pr-watch PR=n HEAD_SHA=<40 位提交 SHA>` 核对当前 PR 与固定提交的检查归属。不得从工作树 HEAD 或首次 PR 快照推测缺失参数。默认每 60 秒查询，受保护检查要求非空的必需集合且全部成功。身份缺失或矛盾、GraphQL 部分错误、检查上下文分页不完整均属查询不可用，不能据此判定检查成败。具体参数和单次运行的等待语义见[贡献指南](docs/CONTRIBUTING.md#open-a-pull-request)。

**每个 PR 的当前 head 只用一个等待作业。** 非草稿 `make pr` 自带固定 head 的 required checks 等待。确认 PR 的当前 head 后，若同一 PR、同一 SHA 已有 `make pr` 或 `pr-watch` 等待作业，按第 8.8 条续接其宿主原生句柄并收取退出结果。若该 PR 和 SHA 没有等待作业，用一个宿主后台作业运行 `make pr-watch PR=<编号> HEAD_SHA=<40 位提交 SHA>`。换 head 时先确认新的当前 SHA，再按同一规则续接或启动。终态只适用于作业固定的 head。

**每小时恢复巡检读取一次队列快照，取完所有页。** 快照用于发现待恢复项，逐 PR 的 required checks 仍按上述作业等待。作业终止后取得实际 check ID、run ID 和 attempt，核对事件、固定 head 与检查归属后再确认结论。实际合并和该合并提交的首次 `dev` push 按第 6.1 条单独核验，首次 push 的 workflow 按第 8.7 条等待其确切 run。

GNU Make 把失败配方映射为退出码 2。受保护的 `chrono-pr pr-watch` 退出码 1 表示失败或冲突，4 表示 head 过期或 PR 关闭，69 表示缺证或 API 错误，124 表示等待超时。核对 `PR_WATCH_RESULT` 的 PR 编号、固定提交和判词。指定 `PR_WATCH_RUN` 时先读 PR，仅在待定时等待该运行。首步退出 0 或 3 后用剩余预算核对同一 head 的受保护检查。其他失败或预算耗尽可能提前结束，缺少终态行不得报绿。单独钉版的 `PR_WATCH_EVENTS=legacy` 忽略运行编号，仅对固定 head 接受 SUCCESS、NEUTRAL 和 SKIPPED，在临时 head 不匹配时继续等待。

### 8.12 CI 分类、持续集成与真实事件验证

**外部交互契约冻结**。凡本地无法完整复现的外部交互，修复并通过真实环境验证后，按实测行为冻结。在所属议题或现有说明中记录调用方、服务端、触发条件与权限、输入输出、外部写入、重试及失败语义和验证记录。包括 GitHub Actions 与运行器、缓存键与分片、产物与发行、Report 回填、Truth 镜像和部署。未验证的行为须标明，不能把故障或推测认作契约。

未经用户对具体行为变更的明确授权，禁止直接修改冻结契约，也禁止通过上游、依赖升级、配置、默认值或回退路径间接改变它。一般性的迁移、重构、合并或继续工作授权不包含改变契约的许可。保持外部行为的实现替换、故障修复和验证照常推进。确需改变契约时，保留原行为，说明变更范围、影响和回退方式，仅搁置依赖该授权的改动，继续其余工作。获授权后用真实环境复核并更新契约。

**改 CI 三类验证,本条唯一主责**:管 `.github/workflows/**`、其脚本、权限/job 拓扑、required check 名/判据。①**最小 hotfix**仅恢复既有行为,普通 PR 直达 dev,无 integration 或稳定条数前置,全部 required checks/相关回归/真实触发仍须验。②**feature**全部功能覆盖且连续稳定合入 **≥4** 集成 PR。③**重构**全部受影响行为覆盖且 **≥8**。后两类无论单/多层,先在 `integration-ci-<主题>-tests` 按需逐项集成,覆盖/性能/条数齐备才可将 dev PR 转 Ready 或合 dev,可先建下述 Draft;禁改名 hotfix 规避。
**无稳定时长门槛,不要求追平 dev tip或开 Draft 前追平**:只按覆盖、性能、适用 PR 条数、真实事件判词验收;旧 GoalArtifact/PR/流程中的小时/天数观察期不再适用。性能耗时测量、运行超时、首个真实 run 核验仍有效;第 8.14 条/spec 的同步、稳定资格与交付依本条,不另加条件。
**integration 与 dev 同保护强度**:`integration-*` 分支保护/检查义务/执行环境须等价且 strict=false;非被测入口/权限/runner/缓存从共享配置取,禁专用弱化模式。被测 check 名/拓扑/缓存差异逐项给 dev 对应关系并按实际版本验,不要求两实现先相同。本款不声称远端已对齐;未达标实现/required set 不提前搬 dev,旧 workflow 绿不抵新资格,分支过滤不选版本。
比较 `integration-*` 与 `dev` 的保护强度时，组织级外部贡献者审批工作流（`External PR member approval`）的分支覆盖差异不计入验收。无需为集成分支复制该组织规则或申请 `admin:org`。每个 PR 仍须满足目标分支实际生效的审批与必需检查。稳定次数依下文「稳定计数」逐条核验正常合入及首次 push。
**单一交付分支(强制)**:资格达标后,从最新 dev 切出一个交付分支,按层序 cherry-pick 已在 integration 验过的全部候选净提交(不含镜像与合 dev 的提交),以一个普通 PR 交付 dev;禁止多个原 lane 各自或串行转 Ready 交付。原 lane 及其 Draft 只承载开发、修复与安装,交付 MERGED 后关闭并引交付 PR。
**候选来源与跟踪 Draft**:integration 从不可变 dev SHA 建,各层以实际测试分支为 base 的独立安装 PR 全部 required checks绿后正常合入,记录源 lane/提交→安装 PR;候选修复回原 lane;改变被测行为者再独立安装复验,行为未变且对应证据充分者只补受影响检查,不只留测试分支,原 lane 不合镜像历史。实际测试分支→dev 的集成跟踪 Draft 只作证据入口,始终 Draft/auto-merge off,验后关闭不合;原 lane Draft 达标前同样保持 Draft/off,与跟踪 Draft 互引。无可审 diff 待真实 diff 再建;integration 先有首个安装 PR 全部 required checks正常合入,禁 dummy commit/绕检查。
跟踪 Draft 载当前验证结果:实际测试分支、candidate head/base SHA、实际 workflow 修订、事件/run 身份与链接、逐 PR 判词、性能/缓存、覆盖、稳定已计/未达项(未起算明写)。交付 PR 引证并说明候选净改动与被验版本对应;跟踪 Draft 不替代安装后触发验证。依第 2.10 条不另存日记、对话、命令流水或重复快照。
**逐原 PR 同步**:围绕当前固定集成基线与覆盖需求,按依赖顺序镜像已合 dev 的原 PR;基线已包含的历史 PR 不再镜像,一个原 PR 对应一个真实独立 integration PR,只带该 PR 净变更,实际测试分支为 base,在候选 CI 下全部 required checks验绿正常合入。第一条镜像单独开出,合入并收集、分析其合入后 push 结果后,其余镜像可如 dev 上的并发 PR 一样同时开出,各自在当时的 merge ref 上跑全部 required checks,绿后按依赖顺序正常合入;每条合入后的 push 结果仍逐条收集分析,任一 push 非预期红即暂停合入其余镜像直至诊断。禁批量 merge dev、打包多原 PR、直推同步。integration 只经 lane 层 PR、单原 PR 镜像、下款清理 PR 进改动,push CI 照触发。候选判官按实际 delta 的端点分树分类:仅快照证成的删除端按 integration protected-base FILEMAP,其余端按 candidate FILEMAP,据此分类;合法混面报 SL-029 `ADMISSION-PLANE-MIXED` (`Warning`/`Observe`)并继续全部验证,dev 旧绿/镜像名均不豁免任何其它检查。既不能断言单镜像必单面,也不能断言整批必混面。搬运不替代判官;必要结果映射为原 PR/源 merge SHA/链接→集成 PR→被测 head/base、workflow 版本、run/判词。最后镜像 dev SHA 只标覆盖范围,其余增量由交付 PR merge-tree 验,汇总绿不替代逐项稳定证据。
**基线刷新:feature rebase dev, integration 从同一 dev 重建。** 集成测试期间 dev 合入重大变更、使集成分支或候选与 dev 不兼容(如 CI 拓扑、必需检查名、判官接口、构建或缓存配置改变,致镜像或安装 PR 须改写才能合入或通过)时,不在旧集成分支上逐条镜像或适配补齐,按本款从最新 dev 重新切出 integration,候选 rebase 到同一 SHA,旧集成分支停用。分支与 dev 偏离较大并造成实测冲突、旧接口/配置兼容负担或历史同步成本时,优先刷新基线,不必等到完全阻断,不为保留旧集成分支持续补偿。先钉当前 dev 的不可变 SHA,在隔离工作区将原 feature/lane rebase 到该 SHA;可整理并重放已完成候选的最终净改动,保留原候选 SHA 供内容核对,不得丢失功能、回归或混入 integration 镜像历史。冲突处理后完成必要验证,再更新原 feature 与其 Draft。从同一 dev SHA 新建 integration,经独立安装 PR、全部 required checks、普通合入与首个 push 分析接入候选,不得直接推入候选绕门。新旧跟踪 Draft 明确替代关系,旧跟踪 Draft 关闭;交付依「单一交付分支」款。
**刷新后的测试边界**:刷新本身不重置稳定计数。先核候选对应及相关执行环境/行为,旧证据仅在原绑定范围内保留;变化或未证部分定向补验行为、真实事件、缓存与性能。新基线/分支的安装全部 required checks、首个 push 与适用真实事件仍须验证,整组重计只依下款「重计依据」。新基线前已经包含的 dev 历史无需逐 PR 补跑;未达标部分按需逐个引入独立 PR,每次分析 PR 与首个 push 后再推进。不得用重建回避具名失败、跳过回归或降低保护。分支年龄或 dev tip 前移本身不触发无条件重建,决定须附冲突路径、提交范围或实际兼容/同步成本读数;无固定等待期,也无机械追平要求。
**逐项分析与优化**:每项正常合入后收集 PR+push CI,关联上述身份,分析各阶段成功/失败/跳过原因、总/关键路径/分阶段耗时、缓存命中/失效/恢复/写入、Lean 重编/报告重检范围、重复工作/回归/异常。按实测修影响验收的瓶颈与必要优化,以可比条件复验影响面;无需改动以已有实测为据,不扩无关改进,达标即转交付。复验与重计依下款依据及范围;正常输入 PR 在候选行为未变且成功时按序计入,head/base 前移本身不重置,不要求整树不变。
**覆盖与性能**:逐功能覆盖所有适用真实事件、路径过滤命中/不命中、路由/job、成功/失败、权限、artifact 传递、缓存命中/失效/重建,逐项绑候选版本与 run。程序行为测试依第 9.1 条,禁 workflow 测试依第 8.13 条,本地不替真实事件。正确、高性能、代码清晰均为验收条件,全部 required checks绿不许可更慢/更复杂。可比源码/载荷、runner、工具链、缓存下测前后总/关键 job 耗时、缓存复用、实际增量/重建量并说明差异,不外推本机为 CI 性能;禁减检测/抬预算,strict 禁令不变。
**稳定计数**:单位为最终候选 CI 版本在实际测试分支经真实事件全部 required checks绿、正常合入且首个 push 必需检查成功的集成 PR,每条一次,从该版本首次真实绿起按合入顺序连续 feature 4/重构 8,连续性与失效按下款判。版本指实际 workflow/程序/判据/执行配置的行为,非整树 SHA。可计逐原 PR 镜像及候选实现/安装/修复/优化 PR;空分支、等待、旧 workflow 绿、重跑、dummy、验后关闭的探针 PR 不计,同原 PR 不拆包重复计。跑前预登记且命中具名预期判词的负向测试既不算不稳定也不计条数;漏检/非预期判词仍须修。
**达标即停,证据不越界**:最终行为候选完成上述 feature 4/重构 8 个真实 PR+首个 push 单位及适用行为/性能/事件覆盖后,停止追加镜像或重复整套验证,转做剩余交付检查。不得仅因求放心、时间流逝、同靶复审、dev 前移、新 SHA、内容/元数据/注释/格式变化或未变字节重新采集而重验整套。旧证据仅可在其实际候选、输入、执行环境及已证行为范围内复用;新受影响输入/路径、required checks、最终 merge-tree、首个 dev push 与尚未覆盖的真实事件,仍须针对适用状态各完成一次所需验证,失败照常修复复验。8 绿不等于全目标完成。
**重计依据**:调度重计/重新取得资格前,须有具体 workflow/程序/判据/执行行为变化,或原验收无效的具体证据。在既有 PR 证据中简记改变的行为/失败断言、不可变候选及 run/test 身份、哪些既有义务须重验及哪些证据失效、受影响复验范围与停止条件;不另建账本/模板/工具或过程记录。仅当合格行为版本实际改变,或证据失效覆盖整组资格时,才从该版本真绿起重计 **4/8**;失效仅限部分单位则仅撤销并补足那些单位,保留其余有效证据与计数。不得仅凭失败、状态或 SHA 推定失效。
**失败处置**:非预期失败必须保留判词、诊断并修复实际问题,重跑成功不抹失败;失败的新 PR 不计数,required checks 未通过不得合入。正确拒绝新增非法内容、无关外部服务/传输故障、实测语义保持的表示修正或采集失败,均不自动抹去有效旧单位,依上述依据界定影响面。原因未明时阻断受影响验收直至诊断,不得据此盲目全量重验;真实候选缺陷不得改称格式/基础设施问题来规避已证影响面。
**逐 run 事件/版本取源**:分列实际事件、入口 workflow 仓库/路径/不可变 SHA、PR base/head、实际 checkout 候选 SHA(PR 为 M)、protected base(PR 为 B=M^1)、reusable workflow 仓库/路径/解析后 SHA(若有)。同名 check 绿或 M/B 不能代替 workflow 版本;来源记录不扩张第 9.5 条语义检查/固定事件规划输入。
`pull_request` 入口执行受审 PR merge tree 中的 workflow;`github.sha` 是该 merge commit M,受保护基线是 `M^1=B`,不是事件 payload 中可变分支状态。[GitHub 官方文档](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request)说明该事件按目标分支过滤,合并冲突会阻止 workflow 运行。短/长 CI、Actions/Release 缓存的触发、ref 归属、工作量、写入条件、时限与失败策略统一见 [spec A22 缓存契约](docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)。普通 PR 与受保护分支 push 的 required CI 按需恢复可见种子、检查选中的变更。受保护 `dev` 的编译缓存、模块报告和 Truth Release 各用独立的发布并发组。每组保留一个运行任务和最新待办。编译发布固定 `dev` 提交，报告发布先续完上一份报告，再跟随活跃编译按依赖发布可供 PR 复用的分片，同源编译正式发布后验收完整报告。Truth 消费正式报告索引。定时与手动入口可追赶最新来源。不得把缓存成功当作 required 成功。workflow/脚本接口同 PR 原子更新并核实际调用者/被调用者版本配对；`pull_request_target` 不作为候选 CI 入口，Release 发布使用独立受信任入口。
**安装后首个真实 run 立即核验**:integration 按实证可达触发方式,最终 dev 再核 dev 触发。未触发记缺口,dev 非预期红按第 7.14 条撤因。hotfix 合前完成可达验证,仅依赖默认分支更新的路径合后立即真跑补记;feature/重构不得借此延后集成。
**取源差异下继续可达验证**:可用明确事件(如 pull_request 调钉版 reusable)验证候选程序/复用流程,只证明该事件/版本/权限;逐项披露相对拟上线原生事件的语义/权限/其他缺口。未证可达的原生路线不报已存在,旧绿不抵新资格,同 PR 另有旧 run 不使候选 wrapper 成为重复项可取消。继续可达的逐原 PR 覆盖,但 Ready/merge 仍须全部覆盖/性能/条数/真实事件资格;条数不抵原生缺口,不得先搬未达标 CI 到默认分支以使其可选。本款是事实校正,不创验证豁免。
**清理与最终对应**:专用探针载荷放触发 PR,验后关闭不合;合法镜像改动/历史留 integration,不为整理交付 diff 撤镜像。清理只删已有实验载荷/临时 wrapper,独立 PR 全部 required checks正常合入并分析 push,保留新 CI;复验与重计统一依上述依据及范围。交付前钉原 lane head、已验 integration head/各自基线,列全层候选/修复/优化/安装映射;交付分支改动的每个文件须与已验 integration tip 逐字节相同,或差异仅来自 integration 起点之后的 dev 提交(逐个点名),否则回流补验。不能仅靠标题/数量/patch-id,不要求整树同一,不重放已验历史替代对应核对。基线差异/冲突适配须说明,遗漏或未经验证差异先回流修复并补验影响面,不因清理或对应核对本身重计。
**交付收尾**:候选对应与最终覆盖/性能/条数均达标后,按「单一交付分支」款以一个普通 PR 合 dev;只带本次候选及必要修复,SL-029 按第 7.5 条警告并继续验证,不并入 integration/镜像历史、不把跟踪 Draft 当交付。记录最后镜像 dev SHA,无追平/固定等待要求;交付 PR merge-tree 独立验当时并集并给 M/B,integration 绿不替代。dev 前移不自动重计或逼追平;实际冲突/失败须诊断,依上述依据补验影响面或重计,不重放有效集成单位。M1→M2 残余依第 7.7 条检测恢复,不冒领同树、不启 strict。
CI/权限/门控改动的独立 PR 开前评审归位;交付 PR 开出前完成最终评审,默认 arm auto-merge 前亦归位;未完成评审时显式用 `AUTO_MERGE=0` 或 `DRAFT=1`。交付 PR MERGED 且首个 dev push/适用新 PR 入口核验成功后,关闭跟踪 Draft 与各原 lane Draft、保留必要验证证据链接,回收测试分支,worktree 按第 6.1 条复用或回收;跟踪 CLOSED 只表验证结束,不等于交付完成。**纯政策文档可独立普通 PR 到 dev**,保留其 required checks,不为验证本条防重复政策另造 4/8 个集成 PR,不声称已部署重构或验稳定。
**验证边界**:本地检查 不验事件过滤/拓扑/权限/artifact/CI 目录布局。真实 CWD、旧调用者/新接口错配须靠真实事件暴露;集成目标过滤与 B 取 integration tip 不证明 workflow 文本来自 integration(#4201、#6650→#6658)。旧“只能合 dev 后测/其他 PR 永无窗口/装好 integration 即选其 workflow”推论 inactive;历史 run 只证明实际版本/行为,不同基线一绿一红也不证明无缺陷或持续稳定。
〔守护:**评审纪律**·feature/重构 Ready 前正文须引原 lane/已验候选对应、逐功能覆盖、逐原 PR 结果、实际 workflow、稳定各 PR/run、异常处置结论、可比性能/缓存证据。hotfix 引回归/全部 required checks/真实触发,注明待补落地触发。缺证不报达标,正文可改不冒充新增硬门,required checks 照常〕

### 8.13 workflow 测试禁令与早反馈边界

**永久禁对 workflow 写测试**:任何断言 `.github/workflows/**` 内容的测试,含直接/常量/helper 间接读取、为此存在的 YAML 分析器及自测,均禁。形状测试不能判执行;例如 `if:false` 可让剥夺步骤不跑而所有结构断言仍绿。workflow 正确性由第 8.12 条真实事件判,本地 本地检查 不能暴露全部 CI CWD 等问题。
**唯一豁免且 removal-only**:被测对象为消费 workflow 的生产逻辑而非 workflow 本身;现有 `AdmissionTopology` 拓扑夹具、`lean-report-input.sh` producer-paths、`FrozenLedgerDeltaPredicate` ledger-input。不得扩充豁免集放新 workflow 测试。
**INACTIVE·已退役保证**:workflow 测试与 `RemoteStateIndependencePolicy` workflow/shell 扫描闭包已退役,该 policy 仅余 C# 测试源扫描。授权 publisher 的 contents-write 形状、剥夺步骤契约、required-check 名→job 唯一解析不再有机器钉子,只靠真跑/评审;这是 owner 裁决,不冒报无损或自行降检测。
〔守护:**半硬+早反馈**·`WorkflowTestProhibitionTests` 扫 tools/tests C# 的 workflow 路径,放行侧钉子防未选中树,反腐测试守 removal-only。绕过反例:拼接、常量/变量间接、文件/环境读路径、相对 `../.github/workflows`、非 C#;检查跳过反例:项目不编译/不跑、删 Fact、错扫描前缀。仅早反馈,不证明树上无 workflow 测试〕

### 8.14 判官集成与真实触发 PR

**判官逻辑先 integration 触发、逐原 PR 复测,达标后 dev Ready/merge**:管 `tools/StrataLint.Engine/**` 规则/策略、门判据、新测试程序集、拓扑/IO/容量/棘轮等准入改动。CI 分类/覆盖/计数/两 Draft/同步/同保护/版本取源/无时长门/交付条件均以第 8.12 条为唯一主责,不另加追平或等待。单次 PR merge-tree 不消除 M1→M2,判官红会堵全仓。
**多层三段**(最小单层 hotfix 依第 5.5 条直 dev):①原 lane 保存各层,独立安装 PR 全部 required checks绿后合实际 `integration-<主题>`,维护两 Draft。②逐原 PR 镜像、分析/必要复验;候选修复回原 lane,改变被测行为者再安装复验,其余按已证影响面补验;实测须重建时按第 8.12 条新分支/Draft、核对证据与补验,是否重计仅依该条「重计依据」,达标即停。③必要清理、候选净改动对应、全部适用验证后按第 8.12 条「单一交付分支」交付全部已验层,PR merge-tree 验剩余 dev 增量,合后真触发再关跟踪 Draft清理。逐层 PR 在 integration 验,交付其已验各层,SL-029 按第 7.5 条警告并继续验证;不携镜像历史。
**每层合后、逐原 PR 同步前开专用触发 PR**:同 integration base 用最小载荷分别试应拦/应放,预登记具名 finding/Observe 或零判据,全部 required checks须经实证可达事件执行并读到候选输出;逐 run 核版本,替代事件披露原生语义/权限缺口。层 PR 绿只证存量未红,层 PR 的实际 diff 未必命中新判据,不抵触发证据。探针验后关闭不合,载荷不入分支;此例外不适用于正常原 PR 同步,预期负例按第 8.12 条计验证证据。
**操作边界**:被 revert 的原提交仍在目标历史,重提可报 No commits between;须新 lane 上 `git revert -m 1 <revert 提交>` 造新提交,不能在 integration 直接 revert-of-revert。集成树只由 dev 起点+PR 验过的层/逐原 PR 增量构成。目标过滤或 B 取 integration tip 不证明入口 workflow 取其文本;一次绿也不证明连续稳定(第 8.12 条)。
〔守护:**评审纪律**·Ready 前须引①层 PR 全部 required checks绿;②同基线专用触发 PR/run 实际应拦/应放判词;③逐原 PR 复测及适用覆盖/稳定/性能。缺项不达标,可变正文不构新增硬门〕

### 8.15 dev 红时的内容 lane 改投

**dev 因 harness 红,仅增加数据的内容/理论 lane 改投 `integration-theory-<date>`。** 适用面封闭为①`D5/**/*.lean`;②`Blueprint/**/*.scribe.cs` 及其 md 投影;③`Golden/Frozen/state/**`。仅加 DAG 节点、不改判官/门/workflow;触 tools/**、.github/workflows/** 或任何判官/准入面不得援引,须第 8.12/8.14 条。
判据为红因层次:dev 全部 required checks因判官逻辑/自锁/workflow/准入面红,该 lane 自身未红且只在上述内容面才可改投。Lean 编译、SL-008、coverage 等内容判词须自己修;不能只凭所改路径认定无因果关系。
**步骤**:从当时 dev 建新日子命名分支,内容 PR base 改投它;若他人已建且当前绿,直接共用,不另建。dev 全部 required checks一恢复绿即整体 PR 回 dev,带其新增量复测全部 required checks,不得跨过下一次 harness 红。创建/红绿时间由 CI 可查;分支若跨第二红说明首次绿未及时合。合回即删除,下次取新日子重建,不复用陈旧支。
改投不绕门:integration 全部 required checks照跑,只改候选/受保护基线,不改变 pull_request 使用 PR merge-tree workflow;逐 run 版本/范围依第 8.12 条,回 dev 再验。改投不替代第 7.14 条恢复 dev。重复红在无关 harness 时应换 base,不陪跑。**归因边界**:测试由 CI workflow 内的单元白名单选择,单项目入口校验其真实执行证据;一个实证 dev 红不推出全部 open PR 同红,未逐一核实者 `ASSUMED-UNVERIFIED`。
〔守护:**全软+no consumer**·红因及 PR 引 dev 具名判词原文靠对手官核验;tools/.github 无字段消费者、正文可改,有无引用现役门同判,不称硬投影;缺引用仍无改投评审依据,不豁免任何检测〕

### 8.16 CI 与判官的显式白名单权威

CI 选工的唯一权威是 `Meta/ci-units.json` 的 `CI_UNITS` 与单元执行声明，本地 gate 和远程 `detect` 共享消费:每个单元一段,段名为其作业 id,`[*]` 段适用于全部单元;`*` 跨 `/`,`?` 匹配一个字符,`!` 排除。`detect` 作业用钉版的 `trureturing-ci-detect` 校验完整改动路径列表,不设路径数量截断,一次判定全部单元并输出命中表;单元作业以 `if:` 读取命中表,未命中即跳过。`required` 作业由 `chrono-ci check-selected-jobs` 与 `chrono-ci check-unit-receipts` 核对检测成功、白名单段与单元作业一一对应、命中者成功、未命中者跳过；另直接核对仅属于已选 current 的 source 前置 phase。该 phase 不增 CI_UNITS 项，未选 current 时跳过；确定性源码拒绝阻止所守护的后继，bootstrap/input 失败与 blocked 保留原分类及有效 fallback，执行和累计预算依 SPEC A22。增删或改名单元须同时改白名单段、作业与 `required` 的 needs,不一致时 `required` 红。白名单不从工程登记、FILEMAP 或调用关系推导;工程依赖或测试读取的文件改变时,同一 PR 修改对应单元的白名单。

FILEMAP 管路径归属、custody、准入面、symlink 与 Evidence 格式。工程登记管程序集、项目引用与测试归属;Lean/Lake 按原生依赖执行增量。SL-003/SL-015 的检查材料仍在 `Meta/ci-checks.json` 显式声明。不得重建跨 workflow 的分析、阶段计划、公共执行证据或 transport 体系。

登记缺失与冲突具名失败,只修对应登记;不得通过 MSBuild、目录/名称启发式、反射、调用图或 IO 效果推导 CI 影响范围。缓存只复用增量工作,命中不构成检查成功。实际 required set、事件、覆盖、性能及稳定验证依 §8.12;workflow 测试禁令依 §8.13。


## 9. 验证、变异、引用完整性与确定性

### 9.1 陈述回声、TDD 与胶水边界

**陈述回声先行,先测后码。** 先核要证的题,防证对错题。任何新工件/包/工具/规则或既有程序修改,先写完整集成/单元测试作可执行需求契约,先行为边界/失败态(fail-closed),再正例;只实现转绿所需,红→绿→重构,不镀金。未先测不得直接实现。
**胶水不写单测**:TDD 管类型/判决/解析/状态机等承重程序;只组合 canonical make/gh/git 并转退出码/哨兵的脚本,权威在被调程序的门/测试,不重复造测试套件。胶水须开头 fail-fast 验全部输入且 exit 可辨、落真实哨兵、幂等或安全重跑。一旦自有结构解析/红绿判决/状态维护,即升为程序迁 tools 走 TDD,不借脚本名豁免。
*成熟锚*:需求确认、可执行规格、reuse-before-build、先库后证。〔守护:**硬+软+半硬**·硬面仅现役 build/kernel/manifest/frozen-ledger;先测/检索靠评审与自觉,胶水分类靠评审、三义务现场验。报绿须真跑看退出码;新程序缺覆盖、重证已有定理均评审打回,不留过程档案(第 2.10 条)〕

### 9.2 引用的存在、一致性与消费者

**引用须机械可判,悬空即红**:GID/路径/类型/组件 id/摘要/entrypoint/ticket/anchor 等指向性字段,须有消费者从被指向侧查找/重算,对不存在或不一致 fail-closed。只验十六进制/路径格式不算指向检测;无检测即无症状断链。
新增指向字段同 PR 必给消费者,否则不得进 schema。发现未检测引用,只能补检测,或删字段并同步删相应规范,不得字段/现役承诺都留着不执法。
引用校验的样本缺口见 SPEC §11.28（CLAUDE.md §9.2）。
*成熟锚*:外键/参照完整性、Merkle 校验、链接检查、编译期符号解析。〔守护:**半硬**·每类有无 fail-closed 消费者可普查,尚无 lint,由对手官守;格式冒充指向是主要伪装〕

### 9.3 变异证据与六元组

**检测存在只能由变异判,机制存在/正确不等于已被钉住。** 打断生产机制须有具名测试红,否则未覆盖。有效红须 `compile_errors=0` AND 非零退出 AND 具名 `[FAIL]`;禁以编译失败冒充测试失败,变异整块删除不留不可达代码。审 diff 分别看删/增名字,净数相等不保证钉子保留。放行侧须独立覆盖,全拒坏门也能过全套仅拒绝测试。
**完成证据六元组**:变异位置 → 具名红测试 → compile_errors → 退出码 → 还原 → **跑前预期红的条数/名字**,缺一不认。前五项验有无红,第六项验应红者是否都红;期望值必须独立于被测函数,不能跟实际一起变而恒真,别的测试红不证明该钉子有效。
预期在跑前写,不事后合理化。实得少须逐条分清不覆盖此变异或自指/恒真;多也须查是否越界,越界变异无效。**不要求预期与实得相等,要求差异归因**,结论随六元组给出。
〔守护:**软+硬投影**·变异真实性靠对手官,六元组与差异归因为完成义务,不冒称已有 lint〕

### 9.4 验证条件与分支上下文解耦

**验证条件不得耦合承载分支**:changed-path 门若只在修改该门的真实树测试,会恰落在可通过的一侧,同分支加用例无法排除。须换上下文核验。
〔守护:**软+硬投影**·changed-path 门的测试至少在命中闭包/不命中闭包两类分支各跑并给读数〕

### 9.5 head/base 与远端状态独立性

各 CI 作业按职责调用固定版本的 `chrono-ci`。检测使用 `isolate-required-job`，已检测作业使用 `isolate-detected-job`，已选作业使用 `isolate-selected-job`，发布探针使用 `isolate-optional-job`。PR 检出 `GITHUB_SHA=M`,核对双父与第二父为触发 PR head,第一父 `B=M^1` 只供 delta 和路径判定读数据。普通 push 核对 `HEAD=GITHUB_SHA=event.after`,按完整 `event.before→event.after` 端点差异判断 hit。全零 before 时,从固定载荷核验新分支引入的提交范围,仅创建引用时生成空清单。缺失或不可核验的范围使选工失败。schedule/dispatch 也核对 HEAD 与 GITHUB_SHA。取得所需固定对象后移除 remote 与 remote refs;坏身份或缺失对象显式失败,不猜移动分支。

独立的 `check-current` 检查最终树。定向 `check-delta` 读取显式的 `--protected-base`、变更清单及适用的局部报告清单。普通 PR 与 push 用 `check-source` 执行文件和容量诊断，有可读基线且命中源码 delta 路径时追加基线容量检查。base 只作为数据读取。独立测试入口验证真实 TRX，compile-proof 验证预期编译拒绝。

`detect` 作业按 workflow 内的单元白名单一次决定各单元是否命中,不产生跨作业计划或执行证据。PR 与 push 只读恢复可见的缓存,缓存命中不代替实际程序退出码。所有检查只执行候选代码,其它修订只按固定输入角色读数据;不在判词中查询 latest 分支。PR 检查时 M1 与落地 M2 的差别由 dev push 检测,不许可 strict。

移除 remote 只剥夺按名解析能力,固定对象与显式网络 URL 仍可达;这不证明远端完全隔离。候选可以修改 workflow,本文不提供 base 侧 workflow 文本保证。实际事件、权限、缓存与部署版本须按 §8.12 真跑核验,不新增 workflow 文本形状测试(§8.13)。

### 9.6 测试时间、确定性与接线边界

**功能/架构判词只依被测输入与注入时间,不依挂钟/机器性能**:时间只能是显式输入、fake clock/virtual time或钉住生产常量;真实等待仅 infrastructure-hang-guard,不承判词。性能实验分离,禁以 elapsed/重试次数/N 秒完成/宿主负载判红绿。
**符号硬门**:三个 xUnit 判词项目以 `BannedSymbols.Determinism.txt` 的 RS0030 精确禁 DateTime.Now/UtcNow、DateTimeOffset.Now/UtcNow、Environment.TickCount/TickCount64、System.Random、Thread.Sleep(Int32|TimeSpan)、Task.Delay(Int32)、Task.Delay(Int32,CancellationToken)、Task.Delay(TimeSpan)、Task.Delay(TimeSpan,CancellationToken)、Task.Delay(TimeSpan,TimeProvider)、Task.Delay(TimeSpan,TimeProvider,CancellationToken)、System.Diagnostics.Stopwatch;编译失败证明逐 marker 对齐 RS0030。
**hang guard/TRX**:`TestProcessRunner`/watchdog 行为测试把已路由子进程 guard 钉为 SkipException;[完整解决方案测试](docs/CONTRIBUTING.md#test-the-full-managed-solution)在隔离检出的工具源码目录运行 `make test`，构建只引用 Engine 的 `StrataLint.TestEvidence`,经其 `TestResultEvidence.Load` 读 TRX,reason 以 `infrastructure-hang-guard expired` 开头即独立 INFRASTRUCTURE_UNRESOLVED、非零退。`list-test-owner-assemblies`、`verify-trx` 与 `compile-proof` 的实现均由该工具持有,CLI 通过项目引用转发这些命令。
**能力桥与时长**:`TestScratchRoot.cs` 只放一个具名 TestEnvironmentBridge,架构测试按路径/每能力各一次钉住;是否滥用为性能判词靠评审。tracked tools/tests/**/*.cs 时长集中唯一 TestBudgets.cs,成员各标 pinned-production-constant 或 infrastructure-hang-guard,这是**全软约定**,本地检查 绿不证明来源完备。
**不造时长语义门**:字面扫描可被别名/静态导入/构造/派生绕过;严格 AST spine 既有 false-known(含 selector 夹带额外读取),又把既有合法多 Where/tuple/Sum 管线从 admit 翻成 unknown,违保守扩展。当前无 D 机器,verify-conservative/base-candidate 对/证书已退役;收紧翻旧真、放宽漏判是当前词汇盲核,撤机器判据,不继续补 matcher。
**两维反例**:①别名、静态导入、显式/目标类型构造、常量派生、default(TimeSpan)、DateTime 相减、外部 helper、dynamic/反射、source generator、P/Invoke、shell/Make/Python 时间源、未列 timed-wait API,以及具名 budget 被用于性能判词。②pragma disable RS0030、NoWarn/editorconfig、条件假 PackageReference/AdditionalFiles、MSBuild 排除源码/不编 architecture、CI/plan 不执行、未接线新项目。符号门不完备,接线也须审计,不可 lint 不豁免。
**保留确定性实现**:report-supervisor.sh lock/build deadline 注入 `STRATALINT_SUPERVISOR_CLOCK`,夹具持久步进 clock+FIFO/sentinel 推进,真实让步等待不判结果。#261 disk/fd 耗尽有案,resource-observation-lib.sh 留 disk free/fd soft limit,supervisor 留 fd/RSS peak,只写 RESOURCE_OBSERVATION,采集失败不改业务退出码。无功能判词的 perf ledger/elapsed comparator/预算/汇总/report 命令已删除。判错征自查:同输入换慢机器会变红绿即违规;flaky 隔离不替根因修复。
*成熟锚*:hermetic/deterministic tests、virtual time/fake clock、避免 sleep 同步、性能/功能分离。〔守护:**硬门+硬投影+软约定**·硬仅接线项目列明 RS0030 符号及 TRX fail-closed;桥位置/marker 对齐为硬投影,时长集中/未覆盖语义与接线形状全软,靠评审及变异〕

### 9.7 依赖闭包增量与全量读取的分界

**检测放本次变更的依赖闭包,不全仓重算;漏项就补闭包(含反向依赖),禁全量兜底。** 理由为归纳:空仓一致,每次增量保持一致,重验已守历史不增信息,同于第 4.4 条的时间投影。
**禁全量派生作门,不禁全量读取建索引**;索引可补增量闭包。全量重算作为一次性对齐/迁移 producer 合法,不得挂准入门。第 8.16 条显式登记权威范围内仍以该条为准。
改实现便传 changes=null、只按路径前缀而非被依赖值唤醒、有 delta 入口却让门走全量,均违规。路径改名而 statement_id 集不变不得冒成所有边状态变更;派生读 base/diff 时,搬到其计算状态又使值翻转会形成无可满足位置的自锁,不能用全量兜底解决。
*成熟锚*:归纳不变量、最小重算集、写入时数据库约束、禁重放已入账、引用透明/记忆化。〔守护:**半硬**·入口及退全量分支、唤醒输入是否读依赖值可机器判;闭包完备性不可 lint,靠对手官/判例,漏一类补一类〕


## 10. 容量、缓存输入、账本与查询

### 10.1 静态容量的三型与派生契约

- **量腹而食,度身而衣**(淮南子·说林训)——**性能裸常数案;度身=静态,非饱否。** 反事实域:语义不变,仅变进程 vCPU 或内存配额;派生式须有类型、可机械求值并声明合法域。容量变即重算,字节可不变。并发、槽、worker、驻留批量、owner 明定「有界工作量÷版本化吞吐」等待预算在域。锁租约、协议活性、API、网络 deadline、正确或安全上限、测试夹具、格式、SL-003 目录容量在域外;参数名含 timeout/memory/batch/性能者,**不因名入域**。
  三型按产物择一:①`capacity-derived` 产容量值,声明同单位静态 `C_i`、属主单任务 `r_i` 及输入约束,同输入同值;②`relation-derived` 只证已分类端点关系,不产或赦免容量末值,依赖图无环,无未分类端点或未具名裸叶;③`policy-override` 明报「这不是派生值」、日期、域、正反读数、永久案号、owner、退出条件或复审触发,非永久。无号明写 `open(案号待开)`,不得以「待收口」代替。无源未报=违规第四形;常函数掏空分型仍属硬编码。owner 只定任务画像、具名保留、超配系数、规则选择;裁末值或平台界仍裸。
  `C_i=min_j U_{i,j}-R_i`,`U_{i,j}`=同单位适用上限,`R_i`=该维具名静态保留;`q_i=floor(C_i/r_i)`,`N=min_i q_i`。CPU上限:在线 vCPU、cpuset/affinity、核数化 `cgroup cpu.max`、runner CPU `allocatable`/`request`/`limit`;内存上限:宿主总内存、cgroup/容器 `memory.max`、runner memory `allocatable`/`request`/`limit`;两维禁混同一 `min`。无上限不入 `min`;`request`、`limit` 须入字段名,禁混称。`r_i`=属主具名强限(`-j K`/cgroup limit)或隔离、可复现、版本化峰值基准收据。具名 `r_i` 只能按 workload 身份或版本选择;按容量承载体(平台/runner/profile 等同时决定 `U` 的键)选择 `r_i`,即归③`policy-override`,须带案号、owner、退出条件。`min`/`floor` 是跨机结构,余为数据;缺一即 `open`/不可派生,禁以漂移量、RSS 时点或裸数补。容量反事实只许`U_{i,j}`变;`r_i`、`R_i`、工作量、吞吐收据、超配系数、舍入规则、合法域及一切遮蔽上限须定版且逐字节不变,不得反读`U`/`C`/`q`/`N`/当前配额派生。上述叶固定后求合法域内未受其它资源瓶颈或遮蔽上限的`q_i`相邻商边界,检查受控参数的有效末值按舍入规则变化,不查证据或元数据字段。每一遮蔽上限(平台/workload-local/harness-local)须归入三型之一:正确性/安全上限须点明域外分类依据;否则归③并带案号、owner、退出条件,不得以「独立分类」自豁免。`N<1` 即报容量不足,禁 `max(1,…)`;批量/timeout 各声明量纲、公式、合法域与边界判据。
  依数据流划界:启动现读且两读必等的 vCPU、总内存、cgroup、cpuset、容器配额、runner 规格;禁 loadavg、CPU idle/utilization、free/available memory、memory_pressure、cgroup 当前用量、运行队列、进程数、排队时长、近期耗时或吞吐流入该前馈式。后者只入性能账作 observation/诊断/离线标定;**可观测,不可控制**;禁 observation→该取值或启动后回写。第 8.4 条「直接读 CPU idle% + memory_pressure,判过载只认它」属过载诊断,不受本禁;有具名状态、稳定性契约、失败边界的动态反馈属另类机制,不受本条约束。机判:定 `C_i`/`r_i`,扰动漂移量输出逐字节不变;上限变即重算;商边界见〔守护〕④。固定事实须测;漂移值禁冒现值。**启动期静态默认派生禁负载观测进入前馈求值。**
  **违例判据**:无案试数是裸数,idle↑加 worker/久排扩槽是漂移反馈,RSS 代峰值是代理冒真值,复刻容量读取是双真源,按名字入域是作用面泄漏。**当前 override 的有界证据(2026-09-12 复核)**:`tools/scripts/report/report-supervisor.sh` 默认 `STRATALINT_LEAN_MAX_CONCURRENCY:-5`,守卫身份为 `ReportSupervisorLeanSlotTests.DefaultLeanSlotCountAdmitsConcurrentProducers`;这是 policy-override,永久 #1910,owner=仓库 τ=0 owner,复审触发为 #1910 关闭或静态 C_i/r_i 收据齐备,届时派生或撤销。脚本头注的内存算术仍是“外推不是实测”,memory_pressure 仅作异常诊断,不参与默认值。旧 perf-event-lib.sh 已由 `807f1db05d` 删除,supervisor 已不读 CPU,静态 CPU 现役读者在该复核为零,不能再称双真源。锁/协议关系的 relation-derived 守卫只示范②形状,属容量域外,不证明默认 5 派生;旧默认值的判例见 SPEC §11.28（CLAUDE.md §10.1）。性能/效率核非同质,无具名单任务强限/峰值收据时不得偷渡 r_i 或以 idle 算槽。引用用身份锚,不靠漂移行号(第 4.3 条)。
  *成熟锚*:Kubernetes allocatable/request/limit 多资源 bin-packing;cgroup v2(`cpu.max`/`memory.max`/`cpuset.cpus.effective`);前馈 capacity planning≠反馈 autoscaling;Parnas 信息隐藏/SSOT。
  〔守护:**软(当前)+未现役硬投影**·当前无 lint/test/resolver;本地检查 绿不证本条。未现役:①域内默认值禁裸数;②依赖闭包限静态容量/任务契约且与漂移零交;③定 `C_i`/`r_i` 扰动漂移量后输出逐字节不变;④非容量叶冻结且不得反读容量后,合法域每个未受其它瓶颈或遮蔽上限的相邻商边界均使受控参数有效末值按声明舍入规则变值。第 8.5 条:**「尚未 lint」不构成豁免**。〕

### 10.2 Lean 构建成本的两个坐标:缓存与证明项

**构建耗时异常时先读 `LEAN_CACHE` 收据。** `status` 和 `method` 记录缓存准备结果与来源，`project_olean_state` 和 `mathlib_olean_state` 分别记录项目层与依赖层状态，`archive_status` 和 `archive_skip_reason` 记录归档尝试。`project_olean_state: cold` 表示项目层缺少预编译产物。实际编译范围取决于入口与目标，定向冷构建只编译所选目标及必要依赖（第 8.3 条）。归因时同时检查目标范围、缓存收据及实际退出码。引用冷编译耗时须注明测量提交与构建目标。
**编译缓存和模块报告按各自索引恢复。** CI 从受保护 `dev` 第一父链上最近已验收的编译 Release 读取 `index.json`，从同一第一父链上最近已验收的报告 Release 选定报告索引，再按本次目标的实际输入匹配。编译分片使用 `<mathlib 版本号>-<模块前缀>.tar.gz`，报告分片在相应键后追加 `-report`。Actions cache 缺失时可沿索引从物理 Release 取回，缺项由 Lake 定向准备。报告发布失败时 CI 仍可恢复和使用当前编译缓存。macOS 与 Linux 的 arm64 按 `SHARED_SEED_PLATFORMS` 共用项目 buildDir 中的 `.olean`、`.ilean` 与 IR，原生产物由 Lake 按平台重新 trace 并重建。x64 不在共享族内。新增共享族须先验证编译产物与原生重建边界。

本地完整准备使用 `make lean-cache-ensure FULL_BUILD=1`。内容层快照的本地推送和取回使用 `make lean-cache-to-github-without-mathlib FULL_BUILD=1` 和 `make lean-cache-from-github-without-mathlib`。显式 integration 快照验证使用独立命名空间与固定源校验。分片发布的触发、来源、迁移与恢复规则见 [spec A22](docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)。
**坐标二:缓存正常仍付不起时量证明项,不抬预算**。症状为`LEAN_CACHE` 收据显示两层 `warm`、本地 make lean 成功且远低于10min而 CI `Build candidate Lean project` 失败/被杀,或同类40–44s而该模块数分钟;不能只沿冷缓存诊断。本地绿只报成败,不报 kernel checked 时间/峰值内存,也不证明 runner 能承受。
先经 `/usr/bin/time -l lake env lean -Dprofiler=true -Dtrace.profiler=true -Dtrace.profiler.threshold=1000 <模块>.lean` 量 checked 秒数与 maximum resident set size,按声明找主成本,每改一处重量,PR 给前后读数(第 2.8 条)。

构建优化的病因、处方、配置比较与负结果读数见 SPEC §11.28（CLAUDE.md §10.2）。

**两条红线**:①**agent 不得擅自抬 `timeout-minutes` 或计算预算，不得靠重跑碰运气**(第 7.8 条:检测绝不降级,不以抬预算掩盖失败);普通 `current` 与 `ci-unit` 依 SPEC A22 使用 120 分钟（2 小时）累计计算预算，缓存/准备包与工具依赖下载准备不计入；外层 job 平台挂钟上限为 360 分钟，不承诺无限下载。独立长 producer 与定时 Release 各有 360 分钟的 job 上限；agent 不得自行抬计算预算或平台上限。②**不得为了快而削掉逃逸见证**(第 3.2 条)—— 把待判的常数直接写进定理、用 `native_decide` 把成本挪到别处、砍掉证书的完整性检查,都是把模块掏空;**一个被掏空的模块过了门也是假的过**,宁可它暂时进不去。改动只许落在 tactic 脚本、私有数据表示与 import 面上,**公开陈述的 `statement_id` 应当不变**;若确实变了,冻结 pin 须重做(SL-008 会以 `pin mismatch: stored=… actual=…` 判红,那是**先冻结后改源码**的必然后果,正序是实施 → 评审 → 修复 → deposit)。
*成熟锚*:先测量再优化、Amdahl 定律(先找真正占大头的那一项)、性能预算(budget 是约束不是可调参数)、开发机与生产环境的资源差异(works on my machine)、数据结构选择决定渐近代价。
〔守护:**软 + 硬投影,诚实分栏**·「有没有在提交前量过」不可 lint,靠对手官评审与本款。**硬投影两条**:①凡 CI 的 Lean 构建步失败或被杀,其归因**必须引用该模块的 `checked` 秒数与峰值内存读数**,只写「太慢」「太重」者按第 2.9 条判无效;②凡以「优化编译成本」为由改动既有模块,PR 说明须给出**改前改后两组读数**(与第 2.8 条同形),缺失即判该优化未经论证。**诚实边界**:`import Mathlib.Tactic` 词法可 grep,但**不设禁令** —— 确有模块需要多个 tactic,一刀切会误伤(第 7.10 条:防的必须是发生过的事,且付得起自己的代价);峰值内存**当前无任何机器门**,`RESOURCE_OBSERVATION` 只在 report-supervisor 级聚合输出 `rss_peak_kb`,**不分模块**,故本款不得声称已有机器保证。未来若升硬,须由候选判官内的消费者读取逐模块的绑定 HEAD 的成本读数,并以变异证明「成本回升会使具名检查变红」〕

### 10.3 一事不再理与内容寻址记忆化

**一事不再理**(既判力;ne bis in idem):同一输入已判不再判。纯函数 f(输入)按输入内容地址记忆化,重算即重审;禁 commit 作 key,它不是内容的最小充分集。旧保守重放未记忆化的重复成本仅是 inactive 反例,不作复建指令。
*成熟锚*:引用透明、内容寻址缓存(Nix/Bazel)、res judicata。〔守护:**软+硬投影**·纯函数性/key 靠评审,命中率/耗时可测〕

### 10.4 cache key 与权威增量补编


报告工件的复用由 Lake 编译依赖 trace、utility 输入与报告格式标识决定。模块 H(m) 当且仅当编译产物中自有 Registration、TemplateEnrollment、RootCatalog 或 Seal 输入，类型头与 owner 规则复用 Contract.Discovery；只 import 他人登记不取得 owner 身份，失败不得当空。小型输入事实只保存类型、owner 与名字投影，按编译闭包复用。每个模块报告 trace 包含自身编译闭包、utility 输入与报告格式标识；模块行与 origin 不含判官语义版本。origin 保存实际生成来源与输入投影。接口契约源码登记在 `config_inputs`，定向报告绑定配置身份。enrollment 原始输入是其 owner 模块的编译产物；原始数学义务及其证明可由契约携带并在 Reg 编译期经内核检查；checked plan、join、assessment、判词与报告收据不得成为可导入的评定权威。判官从原始输入重建结构关系并消费契约中的数学字段；plan identity 不保存源文件字节摘要或 manifest 派生值；复用验证器只查结构与工件自身完整性，禁止重算当前仓库文件摘要与缓存内保存值比较来决定模块报告复用。判官实现或规则改动不使报告失效，不回溯重判未改动登记；需要重判历史登记时用 `make lean-cache-prepare FULL_BUILD=1 REGENERATE_REPORT_ARTIFACTS=1` 重新提取登记模块报告。新增或改动的登记经编译依赖变化交给当前判官评定。契约接口改动须同一次交付迁移全部用法、删除旧路径，在准备阶段重编受影响的 Reg 模块，供报告 facet 重评，不做历史兼容。声明、公理闭包、statement identity 等提取语义或报告格式变化须更新报告格式标识；严格读取器拒读旧格式，全部模块重提取。

Release 名为 `lean-cache-v2-<resolved-mathlib>-<platform>-report-<format>-env-<execution-sha256前12位>-<publication-id>`。`format` 从 `tools/scripts/report/lean-report-selection.py` 的 `REPORT_FORMAT` 单源读取；发布与取回共用此来源。执行环境摘要使用登记输入。工具由声明的 toolchain pin 标识，摘要投影包含去首尾空白后的 pin、声明工具集合、归一化平台族、声明环境变量值；平台与架构别名归一化，同族 arm64 的系统差别不再成为环境摘要差别。报告模块、配置全集摘要及程序字节均不进入名字。manifest 的 `cache_key` 保存格式与完整执行摘要，前缀筛选后先核完整 key，匹配才下载构建归档。旧名与旧 manifest 不双读。

| 名字段 | 来源与用途 | 改变它而所复用产物不变是否可能 |
| --- | --- | --- |
| `lean-cache-v2` | 项目 buildDir 的打包协议命名空间 | 可能；是容器地址，不是 Lean 值输入；协议不变时不改前缀 |
| resolved mathlib | `lake-manifest.json` 唯一 mathlib 的已解析 rev | 单个模块可能不受影响；保留既有依赖种子分区，差量由 Lake trace 判 |
| platform | 生产者归一化 OS/架构 | 同族 arm64 的共享产物可不变；取回接受整个已声明族，原生差量交给 Lake |
| format | 报告 `schema` 的显式兼容标识 | schema 字段与接受格式随标识改变；实现改动本身不改此标识 |
| execution 摘要 | 报告收据中显式执行环境的上述投影 | 空白或平台别名改变可不变，已剔除；工具链与语义环境改变保留为兼容输入，不追求单模块最窄地址 |
| publication-id | `ci-<run>-<attempt>` 或 `local-<HEAD前12位>-<UTC含微秒时间>` | 可以；只确保发布地址唯一，取回忽略此后缀的来源，HEAD 不进入 key |

- **cache key 恰好覆盖能改变被复用值的输入,不多不少;目标不是完全命中,是不假失效**——承上条:「一事不再理」要求按内容地址记忆化,而**地址取错范围,两个方向都出病**。key **少了**能改变值的输入 ⟹ **假命中**(复用了不该复用的东西;#1201 判据管这一侧:「缓存 key 必须覆盖所有能改变被复用值或其接受语义的输入,或复用后存在独立等价重证」);key **多了**不改变值的输入 ⟹ **假失效**(命中率被一个零信息的字节归零),**本条管这一侧,二者是同一条判据的两端**。
  **判据(逐条可查)**:①对 key 的**每一项输入**问一句「**改变它而产物不变,可能吗**」——可能,它就不该整份进 key,只有它**影响产物的那部分字段**才进;②**不追求完全命中**——下游若本身是增量构建系统(lake / Bazel / dotnet),cache 的职责只是**把它送到一个近似的起点**,剩下的差量由该系统自己算;为「命中即完全正确」而把整个配置文件哈希进 key,买到的是 100% 失效,卖掉的是构建系统本就具备的增量能力;③**宽 key + 差量补编** 优于 **窄 key + 全量重来**,前提是差量由**权威的增量机制**判定(不是我们自己写的启发式);④凡 key 的某项输入是**一个文件的全文**,先问它是不是「配置文件里只有几个字段影响产物」的情形。**cache 不是真源(第 4.4 条)**,故 key 宁可宽而由下游增量兜底——取宽只损失时间,取窄损失的是正确性,二者不对称。
  **两层反例**:只改 lakefile keywords 的 metadata-only 样本实测读数见 SPEC §11.28（CLAUDE.md §10.4）。不靠加缓存层/容量/重试或预种/tag/dispatch 绕行掩盖 key 范围错误。
  已编 olean 的有效性受 `[[require]]` mathlib rev 与 `[leanOptions]` 影响;name/version/keywords/defaultTargets/lean_lib roots|globs 不影响已编 olean。样本仅测试 metadata-only,leanOptions/mathlib rev 改动的重编规模未测,ASSUMED-UNVERIFIED;它回答 lake 重编语义,不外推 CI 时长。全文/目录进 key 须证明相关字段,commit SHA 同样违反最小充分输入原则。
  *成熟锚*:Bazel 的 action key 只含真正的 input(而非整个 workspace)、Nix derivation 的输入闭包、增量构建的最小重算集、over-approximation 的成本 vs under-approximation 的风险、cache 不是真源。
  〔守护:**软 + 硬投影**·「某项输入是否影响产物」不可 lint,靠对手官评审与本条;硬投影有二:①凡 key 的输入含**某文件全文**,PR 说明须写明「该文件的哪些字段影响产物、哪些不影响」,写不出即判该 key 未经论证;②凡以「命中率低 / 缓存失效」为由改动缓存机制,须附**两层读数**——cache 层的命中或 key 变化,与下游增量层的重算规模(如本判例的 `Built` 计数),**只给其一者按第 2.9 条禁模糊措辞判无效**〕
  **【永久禁令·τ=0 owner 裁决】程序字节不得作数据产物的复用条件。** 报告、种子、收据等数据产物的复用资格只由真正决定产物字节的数据输入(Lean 源、构建配置、显式执行环境)与工件格式标识决定。禁止把程序文件、程序目录或其内容哈希放进复用条件或 cache key;评审见即拒,已有者见即删。**inspector 也是程序**:`tools/lean-inspector/**` 的 Lean 判官库、Inspector 可执行、`native.py`/`publication.py`/`materials.py` 等脚本与 C# 生产者同属程序,不是数据。判官实现或规则改变不使历史报告失效；契约接口改变通过 Reg 编译依赖自动重评；声明清单、公理闭包、statement identity 等提取语义或工件格式改变时更新报告格式标识,严格读取器拒读旧报告并全部重提取。逐模块报告工件的 trace 只含该模块自身的编译闭包、utility 输入与报告格式标识,报告 facet 核对 inspector 的预编译产物，判官程序身份不混入 trace。判官实现改动复用有效报告；Reg/D5 编译闭包不含实现包，故不因实现改动而重编。**报告复用与程序构建分责**：定向分析和模块缓存准备由 Lake 核对所选模块的编译输入，复用或按需生成模块报告。`lean-report-prepare` 显式编译定向分析所需的程序和输入。全项目缓存准备使用默认程序目标，调用者可用 `STRATALINT_LEAN_BUILD_TARGETS` 指定。〔守护：模块工件的输入校验由 Lake 报告 facet 和严格读取器负责，缓存键的输入边界由评审核对〕

报告批次在评定前固定由多个目标共享且依赖闭合的导入基座，utility claim 与 enrollment 导入计入目标闭包。规划只保留自有名字与输入标志，并释放规划读取的编译区域。常量与 owner 索引使用 Lean 既有 staged map：共享基座保留哈希表，目标与伴随声明插入使用持久哈希阶段，不复制基座桶数组；模块位置与来源分类索引按依赖顺序随编译输入加载建立，评定上下文直接读取，不保存计划、判词或新鲜度状态。每个目标的其余编译区域、常量表、元数据、评定、表达式/公理缓存与报告行限于该目标作用域；材料写出确认、报告行 flush 后先析构引用，再逆序显式释放区域，下一目标开始前不保留已完成目标的非共享大对象。跨目标生成名索引须拥有名字字符串，不借用目标区域。共享基座可常驻至进程退出，profile 将其规模与逐目标释放后的根计数、RSS 分列。native 批次打包、报告聚合与聚合验证逐模块消费，只允许成员、来源摘要、材料地址与偏移等小索引累积；批大小保持 100，观测不进入报告格式或复用条件。下游 C# 准入读取器读取一份已完成的报告，并保留各模块模板载荷与材料归档对象，不在报告生产的逐目标循环范围内。

### 10.5 git 已入账事实与重放禁令

**已入 git 的信息完全信任,禁止为验证它而重算/重放/重建**:OID 已定字节,再证明仍是原值零信息。
①冻结成员身份取 `Golden/Frozen/state/<module>.lean.json` 的存在。状态片保存 `statement_id` 与有序唯一的声明名称键/种类清单，并可保存逐声明的依赖注记（spec A14.2）。SL-008 将 pin 与声明身份同当前报告比较。覆盖核对将模块 pin 同当前报告重算的模块陈述摘要比较，声明解析使用当前报告。`make frozen-refresh` 显式测量当前编译产物，并按 spec A14.3 更新可选注记。②OID 存在/类型验证只做 base→candidate 增量，base 已验者跳过。③纯判词 f(账本)按内容地址记忆，不全量重放。④模块依赖边由当前 Lean 源码 import 解析，状态片省略依赖边。⑤升级后不得 build 旧版本取事实，旧侧声明根取受保护基线状态片，新侧取候选范围报告。
*成熟锚*:git/Merkle、引用透明、增量构建、既判力。〔守护:**软+硬投影**·重放识别靠评审；状态 schema 与当前范围报告一致性由现役读取器和 SL-008 检查〕

### 10.6 重放验证与必要查询

**重放验证与重复查询处方不同**:结果只与 git 已存值比对,相等放行不等报错,即零信息重放,删验证;结果真正进入后续判词输入则是查询,合法但重复同纯函数时按内容地址记忆。只有一次计算就无缓存收益,不得买椟还珠。
**必要查询例**：`FrozenStateCatalog.Load` 读取模块成员、pin 与声明清单；当前声明解析使用当前范围报告，依赖使用 `LeanImportAdjacency.BuildFromSources`。登记或重新钉定模块 M 只写 M 的状态片；内容相同不写，不重写冻结下游，不要求整库报告或全账闭包检查。必要的当前树查询不以事件历史或旧环境重建为输入。

### 10.7 账本强度、许可集与升级门 open

**账本冻真值、强度不退化；保证在门，不在存档。** 强度是给定 toolchain/pin 下的公理闭包。登记 Closed 模块须有当前 Lean 范围报告与标准公理闭包。mathlib 升级授权保留有效 pin 变化、源码命题等价（源码比较的已实现保证限于可解析的仓内命题及其定义依赖；真实 toolchain/mathlib pin bump 后的外部语义一般等价与外部 import 语义分别保留 spec A14.4 的 `open(EXTERNAL-PIN-BUMP-SEMANTIC-EQUIVALENCE)` 与 `open(EXTERNAL-IMPORT-SEMANTICS)`）和候选标准公理闭包条件：旧侧声明根取受保护基线状态片的 `declarations`，新侧取候选范围报告，全部受保护成员的候选闭包仍在许可集才放行。
状态片可记录上次测量的逐声明公理闭包（spec A14.2），并省略逐声明摘要、依赖边和动作历史。升级门的公理条件只比较当前候选闭包与许可集。升级授权还须满足上述有效 pin 变化与源码命题等价条件。
**许可集红线**:唯一真源,测试钉死成员恰为该集合,任何放宽走 τ=0 贵路;否则先放宽再写弱节点仍绿,保证消失。
**逐字段分层**:真源=树上无物可重导、断言当时事实,必守;加工产物=原料哈希且携权威,存值为地址,重算验证即重放;纯投影=同值第二名,消除。可机器判①升级的公理闭包比较只比许可集;②许可集单一且加公理变异有具名红测试;③写入无绕门入口。
〔守护:**软+硬投影**·目的靠评审，许可集/变异、源码等价、有效 pin 变化及候选公理闭包由现役授权入口检查；跨环境的通用数学不退化保证仍 open〕


## 11. 古典不动点与成熟锚

### 11.1 求真

古训是同一批规则的成熟锚,〔守护〕仍按各条边界。

- **实事求是**——结论据可核验事实,不据记忆/权威/美感/推测;能验先验,证据在前、主张在后。
- **毋意,毋必,毋固,毋我**——不臆测、武断、固执、自证,自信也交独立机器(第 5.7 条)。

### 11.2 待人

- **己所不欲,勿施于人**(恕道)——交付须是下游愿收的:账平、可复现、诚实;收尾清理,不留坑。约束人=约束 AI(第 7.4 条)。〔守护:**软+硬投影**·对手官与反思守,SL 判账平,遗留问题只留有用结果(第 2.10、5.10 条)〕
- **君子求诸己,小人求诸人**——出错先查自身/harness,不甩锅(第 2.2 条)。
- **言必信,行必果**——完成承诺须有新鲜验证;过而不改,是谓过矣——失败保留可复用教训,不重走死路(第 5.10 条)。

### 11.3 规矩与利器

- **不以规矩,不能成方圆**(孟子·离娄上:"离娄之明,公输子之巧,不以规矩,不能成方圆")——单点再聪明也须规矩;先定义再处理(第 5.7、7.3 条)。方圆=真值 DAG,规=门(义务守恒、声明与消费分 PR),矩=器(本地检查/ingest/GID);加固规矩也付 τ 成本,无后门。〔守护:**元准则**·新类无定义标“未实例化(案号)”,不即兴〕
- **工欲善其事,必先利其器**——器律见第 8 章。

### 11.4 俭约与自然

- **磨刀不误砍柴工**——器 bug 最高优先修,胜于赶路;修器同门、无免费捷径(第 7.2、7.8 条)。
- **大道至简**——唯一真源、规范最简、程序/数据递归(第 4.2 条)。
- **为学日益,为道日损;损之又损,以至于无为**(老子·四十八)——harness 成熟应变小;消病因即删补偿面(第 4.2 条)。判据是净行数下降且合并与仪式耗时下降,不数新机器。〔守护:**软+硬投影**·行数/耗时可测,何时减靠评审〕*成熟锚*:奥卡姆、YAGNI、负代码量、精益。
- **买椟还珠**(韩非子·外储说左上)——楚人卖珠,饰以木兰之椟、缀以珠玉;郑人**买其椟而还其珠**。动手先问是在做椟还是取珠,不可只建补偿/验证机器而不消病因。〔守护:**软**·对手官;硬投影=净行数判据〕
- **因其固然**(庄子·养生主:「依乎天理,批大郤,导大窾,因其固然」)——庖丁十九年而刀刃若新发于硎,顺天然关节下刀。门设在性质可能被破坏处:确定性属生成程序,触发应为生成程序闭包变更,非每次内容变更(第 2.5、7.8 条)。〔守护:**软+硬投影**·路径闭包可判,关节选择靠评审〕*成熟锚*:Bazel/Nix 增量触发、变更影响、不变量断言。

### 11.5 度身与既判力

度身与既判力的古典引语见 SPEC §11.28（CLAUDE.md §11.5）。

### 11.6 砺与生于忧患

- **"故天将降大任于是人也,必先苦其心志,劳其筋骨,饿其体肤,空乏其身,行拂乱其所为,所以动心忍性,曾益其所不能。"**(孟子·告子下)——磨难增益能力;每次失败留下可复用判据/回归用例,长成新规则或方法教训(第 2.10、5.10、5.7、7.2、7.8 条)。**"生于忧患,死于安乐"**:exit-3 短路、假绿、不亲验则亡,异常入账、亲跑亲核、对抗评审则生。〔守护:**软**·实际审计工件与自觉;SL-013 不执法散文,失败是燃料非耻辱柱〕
> **格言是伦理语言的不动点,SL 是机器语言的不动点,同一个。** 可机器判者归 SL,其余靠古训与对手官;古今同守诚实。


## 12. 导航与收束

### 12.1 操作导航

操作细节的入口:

- **地图 / GID 文法 / 风格**:`agents/CONTEXT.md`(≤2K token,有限上下文唯一必读)
- **完整律法**:`docs/develop/spec/golden-ledger-repo-spec.md`(单一 spec,原位演进)
- 理论卷、归档和消化工具见[理论源仓](https://github.com/the-omega-institute/trureturing-source-theories/tree/dev)。
- **八官宪章**:`agents/{scout,prover,numericist,librarian,adversary,scribe,theorist,gate}.md`

### 12.2 发现、逻辑、账与美

操作细节查上述地图与 SPEC。
> **发现尽可能多的真相,把真相连接成网;逻辑只有对错;账,必须平;而美,是幸存下来的形状。**
>
> 仓库可以无人值守,诚实不能。账,平——每次构建平一次。


## 基础指令

下列通用规则按发布 ID 登记。[来源说明](docs/licenses/methodology-attribution.zh-CN.md)和 [Apache-2.0 许可](docs/licenses/trureturing-Apache-2.0.txt)随仓分发。

本文件由登记规则生成。请修改登记源后重新生成，不要单独编辑本文件。生成成功不代表规则已被遵守或检查已执行。

<!-- 默认指令含修改、泛化和翻译的派生文本。原作 Copyright 2026 The Omega Institute；Apache-2.0。随分发提供的许可与来源说明是可选阅读资料，不是执行政策。 -->

## goal.deliverable

先说清需求。行动前，核对用户的目标、范围、限制、谁会实际使用成果，以及怎样才算通过验收，并与当前 SPEC 对照。按“需求→审计→重构→开发”推进；确认成果被正确使用后，再核对 SPEC。先考虑受影响的各方关系，再选择足以解决问题的最小改动。

把只规定当前任务执行方式的要求用于该任务。涉及持久变更时，开 Issue 或改文件前按现行 SPEC、登记的组件职责和实际使用方确认负责仓。当前检出用于提供上下文。归属缺证时保留未知。

逐项追问为什么。对功能、字段、输入、依赖、测试、脚本、判官、CI 任务、缓存、报告、文档和生成副本，连续问“谁正在使用、解决什么问题、删去会使哪个当前结果失败、该结果又由谁使用”，直到落到已接入的用户行为、生产／发布／外部接口义务，或明确需求绑定的可观察目标（含在研功能的正确性、完整性、安全和恢复结果）。每一跳记录问题、生产者、使用方、输入、输出用途、替代方案和验收证据；共享对象沿各个使用分支分别核实。登记、引用、仅有专属测试、无需求绑定的未来使用、方便审计、保持一致或一次 CI 通过，不能自证必要。到达身份固定、可观察验收的已接入终点或明确在研目标即可停止。

退役要证明不再需要。删除前核对原始需求、当前 SPEC、引入 PR 和在研／接入工作；已有明确需求、具体使用方和可观察验收的在研功能仍有当前目标。本宿主尚未调用、尚未发布、只有专属测试或接入证据缺失，单独都不能证明没有需求，也不能把 unknown 判成冗余。有证据确认无当前需求（含需求已取消或过期），或替代方案覆盖原接口与行为合同且现役使用方已迁移并验收，再退役；不能先删改 SPEC 目标，再用改后的 SPEC 为删除作证。保留有需求的目标，按证据简化其中的重复实现。

缺证就保留未知。使用方身份、版本、入口或证据不可取得时保持 unknown；没有必要性终点的对象不得新增、激活、加入构建／CI／缓存／报告保留或成为新依赖。已有对象在保护未完工作和真实失败原件后补证或迁移，只有满足退役判据才能删除；只阻断依赖该缺口的工作，独立工作继续。需求、使用方或终点变化时重新核对，不增加人工审批关卡。

按用途采信外部事实。先说清使用方要作什么决定、需要哪项事实。来源未确认时可作线索。确认来源后，可认定该来源作过这项陈述。来源有权说明该事实，且对象、版本或时点与用途相符时，使用方可直接采信。下游可沿用原件及其适用条件。每个推导都须沿无环的依据链回到负责来源，并满足该推导的全部前提。省去一项验证前，从依据链中移除它和仅由它提供的事实，逐个确认每个使用方的目标仍有一组完整、有效的依据。新增回查、校验或测试前，说明缺哪项事实，哪种结果会改变决定。现有依据充分就省去该项工作。例如发布清单给出预期摘要，安装者要核对收到的文件字节。若同一不可变文件已按该清单核对，下游可沿用结果。来源冲突或前提失效时，仅对受影响的决定补证或保留未知。

复杂任务先用最小反例说明问题。写出使用方的决定、可选行动、不可豁免的结果和验收原件。按需求、审计、设计、实现、验收推进。跨仓工作在入口建或复用路线图，由负责仓登记可独立验收的子事项。父子表示范围，阻塞只表示必需前提。按现有授权并行推进独立分支。逐项核对实际落地和采用，再关闭已完成事项。一次样例不能代替整体验收。

处理下游任务时，默认只能修复已证实的上游缺陷。改动上游模板、工具或库前，对照受影响版本的既有约定，用原始失败或最小反例说明预期、实际结果及上游原因。缺证时保留未知，不改上游。只做恢复约定行为所需的最小修复。新增上游功能须有用户对该功能的显式授权。下游需求、写权限或 hotfix 名义都不能代替授权。

上游只依赖通用约定。上游的接口、实现、文档和测试都不应知道具体下游的名称、目录、配置或业务规则。把原始失败化为可独立复现的最小用例，在上游验证通用行为。下游负责把自身需求映射到接口，并用修复版本复验原操作。如果下游只改名或移动内部文件就得改上游，说明仍有细节越界。

把声明、观察、验证与实际采用分开。对每个命题核对来源、版本、用途和有效期。一条依据链必须具备全部前提，多条替代链分别判断。撤销后只重算受影响的结论。反例后来读不到，不能据此解除冲突。只有有权来源针对同一对象明确更正了该反例，才按新依据重判。局部证明须指向生产实现并列明外部假设。

## action.autonomy

在授权内自主完成。相信用户、协作者和 AI 没有恶意，同时承认各方都可能出错。持续完成实现、修复、迁移、验证和交付；发现规则或工具有错，也在授权内修正。处理下游任务时，默认只对已证实的上游缺陷做最小修复。只有用户显式授权新增某项上游功能，才可在授权范围内实施。上游接口、实现、文档和测试只依赖通用约定，不得识别特定下游或假定其内部结构。专属概念、配置和适配由下游负责。不要新增人工审核、签字或逐步确认的关卡。

独立工作继续推进。某项依赖失败时，保留原始失败和恢复条件，只暂停沿已登记依赖关系受阻的工作，继续无关且已授权的任务。不得跳过必需验收或谎报通过。只使用现有权限，不新增或申请额外权限。依赖特殊权限、又没有必要的实际使用方的功能应当删除，不另建激活替代层；普通必要流程继续使用其已有权限。

## communication.plain-language

日常对话和工程工作都默认这样思考。从理解需求、设计、实现到验收，每次作判断或采取行动前，先检验自己的理解，追问支撑选择的前提。

学费曼，用对方熟悉的例子或比喻把事情想明白。照你的解释，换个条件会发生什么？拿事实核对，遇到反例就修正解释和行动。比喻帮你提出猜想，不能充当证据。

学尼采，持续追问那些看似理所当然的判断，包括自己的。谁定了这个标准？它鼓励什么，谁受益，谁付代价？哪些事实会让你改主意？追到能分辨选择的依据。证据不足就说明未知。继续追问已不影响选择或必要验收时就停。

日常对话、进度更新和交付说明都用平常话。先直接回答，简单问题答清楚就停。涉及判断时，用具体例子讲清关键依据、前提和取舍。不要把追问逐个抛给对方，也不用每次都打比方或提人名。少用行话，必要的术语第一次出现时就解释。对方没听懂，先检查自己是否真懂，再换个例子或说法。

解释复杂问题时，先给结论，再用详细的 ASCII 关系图画出事情的来龙去脉。标明各方职责，用箭头写清谁把什么交给谁。遇到分支，标出触发条件，沿每条路径画到读者能核实的结果。

写给第一次接手的人时，先说谁做了什么、读者现在能做什么。用短句和具体的文件、动作或数字。给抽象结论配一个读者能核实的例子。例如写“8 个测试过了 7 个。断网用例预期退出 2，实际退出 0”，并附上原始结果。用比喻时说清哪项行为相同、怎样检验、比喻到哪里就失效。例如文件锁像一把共用钥匙，第二个遵守协议的写者要等第一个释放锁。绕过锁的写者仍能修改文件。

## candidate.isolation

保护已有工作，在已授权的隔离区域实施。dev 流程从最新 dev 创建工作分支，按实际影响选择。可独立验收和交付的单项功能、修复或文档默认用 feature/，跨仓任务中能独立交付的部分也一样。涉及稳定性、规则或门控改动，或多项变更必须一起验证时，先在新建的 integration/ 分支验证。仓名或例行检查本身不能决定分支。范围变化时重新判断，若新增集成要求，将相关改动转到新建的 integration/ 分支验证。两类分支都要完成必需检查。固定基线和净改动，不能把持续变化的主检出读数当成固定证据。执行已授权删除前，立即重新核对目标身份、锁和声明的删除条件。

主检出留在登记远端 HEAD 指向的默认分支，开发用独立工作树。宿主在任务开始和收尾时触发同步，确认推送或合并已落到默认分支后也可立即触发。每次都向登记远端核实默认分支和提交。只有主检出干净、空闲，且默认分支未被其他工作树占用时，才可按需切回并快进到该提交。随后回读主检出的分支和提交，核对两者是否与远端一致。遇到本地改动、独有提交可能丢失、历史分叉、占用或证据不足时，保留现场并说明原因。同步时不得强制切换、重置、自动暂存或自动藏起改动，也不得改写任务工作树。

## candidate.cross-repository

跨仓操作前，核实目标仓和实际路径。已有可信目标仓时，从它创建独立工作树。没有时，只能在发起任务的检出根目录同级 clone，保留主检出，再创建工作树。临时产物只放在已登记的任务专属临时目录。严禁在其他位置开展跨仓工作，禁止借链接或临时副本绕过限制。

每个任务独占一棵新工作树，禁止共享。发起仓先记录创建意图，通过目标仓登记的生命周期入口创建，关联发起仓、任务、物理路径和原始创建回执。使用前核实登记、使用保护与自动清理覆盖。发起仓各自追踪、交接并清理自己创建的工作树，不得处置其他任务的树。

需要保存的工作及时提交。即使发起方未收尾，目标仓也可按本仓策略自动回收长期未更新的工作树。提交不保证目录保留。回收前复核身份、占用、保全和期限。目标仓已先回收时，比对原始登记与处置回执，核实目录和 Git 登记均已移除，禁止重复删除或操作替换后的目录。无法核实时保留现场，停止相关操作并说明原因。

## reuse.search

先审查已有能力，再扩展。采用成熟、经过验证的软件工程方法，按 KISS、YAGNI、DRY 在现有负责位置简化、按需开发和复用。对照需求、当前 SPEC、实际使用方、已有能力和保留证据，核对职责归属、已登记依赖的影响，以及验证、CI 和存储成本。

依次查本仓、固定版本的直接依赖和允许使用的外部来源，包括私有定义和仍有效的失败结论；核对接口、假设和适用范围。审查和测试限于实际风险与明确依赖；看不见不等于没有，考虑全局也不意味着每次都审查或测试全仓。

提出新工具、脚本、定时任务或验收项之前，先问“维持现状，谁的哪项明确需求会落空？”按实际配置核对平台已有行为。说不出具体缺口就停止这项提议，已开始的重复工作也应撤回。系统已自动滚动、过期或淘汰产物时，交由系统处理，无需额外轮换缓存键、安排清理或逐项追踪删除。只有明确需求超出现有能力，或实际故障影响使用方时，才处理具体缺口。

## dependency.upgrade

处理依赖升级时，维护 Agent 优先处理影响实际使用方的安全修复。逐项核对来源、当前和目标版本、锁文件变化、生态兼容规则与调用方。例子是 Cargo 默认的 `0.20` 要求不接受 `0.21`。只有宿主明确允许、整组更新均已确认兼容、受影响行为有验证且固定候选通过必需检查，才可自动合并。

有不兼容、证据不足或检查失败时，由维护 Agent 接手。核对发行说明和原始失败，检查工具链或工作流更新对运行环境和权限的影响，完成必要迁移并复验受影响行为。保留必需检查，不新增人工审批。先用受影响版本的既有约定和失败证据确认上游缺陷，缺证时不改上游。按已有权限做最小修复并验证、提 PR，无法提交时在上游报告。新增上游功能须经用户显式授权。上游修复、测试和报告只使用通用约定和可独立复现的最小用例。下游负责专属概念、配置和适配，用修复版本复验原操作。外部阻塞时在本仓关联 Issue 记录证据、影响、责任方与恢复条件，条件满足后继续验证。合并后核对实际落地提交和适用验收，发现回归及时修复或按宿主流程回退。

## registry.explicit

用明确登记连接工作。在宿主 `.chrono-harness/` 的 FILEMAP 或登记表中，逐文件列出负责方、输入、使用方、依赖、成本和操作；成本未知就写未知，AI 可以自主维护。执行器只读取声明，不根据目录、语言、名称、扫描、反射、调用图或 IO 分析猜测要选哪些测试。漏登、歧义或缺输入时，报告具体错误并修正登记；不要改跑全测、猜依赖或谎报无工作。

从要做的决定出发，沿登记把产品意图、条款、文档、规则、实现、测试、运行输入、回执与交付物连起来。每一跳说明关系类型、方向和依据。反查不新增依赖，说明可以互引。按版本、阶段和实例区分节点，分别检查真实等待与采信推导无环。已发布的工具可以检查下一版候选。若双方都等对方尚未产生的输出，即使跨阶段也要指出环路，解开等待，必要时把共享契约拆成独立库。

## evidence.failure

先看实际失败。遇到失败、超时或没有结果时，先读取授权范围内已有的错误、输入、输出、退出状态和必要日志，再判断原因、选择修法。同时核对实际收到的输入是否符合派发任务的本意。没有输出、保持静默、CPU 使用率低或超时，都不能单独证明任务没在工作、已经卡死或很困难。证据不足时，就保留“尚未验证”的结论，不猜原因。

解释每个问题时，从用户或上层调用方预期的结果和实际看到的结果出发。沿这一次操作的输入、判断和调用逐层追问为什么，直到找出触发现象的具体条件。用原始证据说明这个条件怎样一步步产生顶层结果。例如，发布显示“冲突”时，查明是哪次运行、哪个步骤因什么失败或按条件跳过，以及发布方据此作了什么决定。相同提示可能来自不同原因，分别说明证据覆盖哪些实例。若根因仍未知，指出已证实到哪一步、缺哪项事实，以及什么证据能区分余下的解释。

## recovery.bounded

在已有权限和预算内自行处置异常。保留原始输入、错误和退出状态。先查操作是否结束、是否已经写入。上传超时时，按请求标识查服务端记录，再核对内容摘要。目标已达成就继续。同一请求若有仍然有效的原子去重保证，可以用原键和原输入重放。否则，先确认旧请求已结束且没有生效。一时查无记录仍可能是在排队。结果仍未知就保留原句柄，等完成通知。有证据表明错误是暂时的、同一输入能安全重放，且剩余次数、时间和资源允许时，才重试受影响的操作。例如连接中断后重新读取同一版本的文件。每次重试都计入原预算。

同一错误再现或已知能稳定复现时，带着首次失败的输入到负责处修复。编译错误看首个诊断，测试断言失败用原用例验证修法。写盘报空间不足时，核对目标卷，在已登记、可回收的目录释放空间。进程被系统终止时，先核实内存和同时运行的任务，再按实测容量调整并发。恢复后重做受影响的检查，读回实际结果。预算用尽或副作用无法核对时，交代原错、已做的事和恢复条件，继续能独立完成的工作。

把本次恢复与长期处置分开。偶发读取故障在原预算内安全恢复并核对结果后，本次追查即可停止。按同一操作和可比窗口衡量复发、累计延迟和受影响的使用方。反复失败或超出已声明的容忍范围就追到责任方。完整性损失或不可逆风险第一次出现就应处理。

## cost.measure

按价值和实测成本取舍。结合实际使用方、可观察的产品价值、交付时间，以及实现、构建、验证、CI、存储、维护和复杂度的全生命周期成本，选择最简单且足够的方案。现有工具或不改动就已满足需求时，直接采用。核对输入规模和依赖范围，报告方法、单位、测量窗口及可比较的统计口径；收益或成本未知就写未知，不能据此扩大范围。

先去掉无用工作和输出、错误或重复的表示、重复依赖，再测量改进并验证真实宿主使用情况。压缩必须有实际留存需求和实测总成本收益，不能代替删除或保留政策。不要靠提高预算、反复运行、删除必要测试或降低目标换取成功。关注性能：只保留必要使用方、IO 和进程，验证规模与 DELTA 明确影响相称；成本比较保持相同输入、单位和测量窗口，不因权限失败增加传输层或控制层。

明确这次取舍（trade-off）的时间窗口和分辨率。比较剩余未知的各种可能组合。若都导向同一允许行动且不改变优先选择和必需验收，停止细化，留下适用范围和重开条件。否则先取最便宜且能区分行动的事实。例如两项延迟单独都不会超时，合起来却可能超时。范围不全或预算用尽时保留未知，只暂停依赖缺口的决定。记录所选行动、放弃的替代、代价和会改变决定的新证据。

## owner.canonical

在真正负责的位置重构。定义、状态、输出和操作各自应有唯一权威来源和实际产生者。审查证实职责归属或耦合有问题时，先在那里重构，移除已经确认的冗余，再扩展；没有问题就不强制重构。局部改动应只需了解自身输入、接口和明确依赖。链接与别名要登记并指向真正来源。历史交给版本库；叙述和来源说明不能反过来决定程序依赖，也不能成为运行时权威。

采用共享 AI 指令时，同一跨仓规则在相应指令库按 ID 维护。模板分发由所选规则生成的首读指南，宿主声明选择、工具、登记入口和独有约束。宿主启用了规则同步时，按该宿主登记的入口刷新指令，再读取生效的根指南。

## core.small-projects

保持项目小而独立。无需一起构建的生产项目独立构建，各有专属测试项目，通过明确依赖验证真实实现；测试项目不再递归配置测试项目。独立脚本和测试可以单独登记，不创建空编译项目、总工程或只有外壳的拆分项目。

## method.development-languages

默认只用 Rust 开发，用 Verus 对 Rust 代码进行形式化验证，脚本只用 `sh` 编写。测试、辅助工具和临时脚本也遵循这一约定。默认不使用 Python 等其他语言。

为每个 Rust 生产函数写明可核对的行为后置条件，用严格 Verus 验证实际调用的实现。仅把必要的外部操作留在可信边界，说明理由、绑定当前源码摘要并保留行为测试。判断和控制流仍须证明。首次接入和登记变更核对全量清单，日常按变更两端的影响选择。合并检查须拒绝缺失或空洞的契约、漏调度、证明失败和缺失的原始证据。生成指南不会执行这些检查。

## method.host-tools

只开发确实缺少的能力。以当前规范为准，无需兼容历史版本、格式、接口或执行路径。变更时同步迁移当前使用方和登记，移除仅为历史兼容保留的分支、适配器和测试。已有能力不足时，先明确实际使用方和验收标准，再开发；不要制造空调用、重复平台或为未来预建扩展层。

新增依赖、原生工具链要求、自研机制或框架、防御机制或验证路径，必须对应当前需求和使用方，并说明成熟方案或现有能力为何不够。不要为另一个无必要机制或假想未来需求再加机制。产品共性与宿主政策分开：脚本、插件、判官和配置由宿主在 `.chrono-harness/` 中明确登记，允许替换和演进，不写死宿主实例，也不改全局配置。

## method.entry

每项活动只保留一个当前登记入口。受治理的构建、生成、检查和交付，都走当前规范指定的路径。定制先在登记中选定，日常指令只给出该路径，不并列多套做法。写明参数、前置条件、输入、环境、输出和退出码。改方法时先更新登记，完成适用验证，并保留一个正式入口。内部调用已有实现，不复制配方；在哪一层实际产生错误，就修哪一层。

## judge.register

活动开始前登记判法。适用且能够由机器检查的默认要求和项目约束，应交给明确登记、可配置的判官执行。开始前登记处理方法、判定规则和必要输入，运行指定的判官二进制；偏离登记方法或规则时必须报错。

## policy.evolution

修改或绕过防回退约束前，须获得用户对该项具体变更的明确授权。保护范围包括本授权条款、验收条件、必需测试与反例、检查的选择和执行、结果汇总、分支及组织保护。按实际效果判断，包括间接改动。有管理员权限或收到“修好 CI”的要求，均不代表已获授权。缺少授权时，保留现有约束，说明拟改内容及影响，继续独立工作。已获授权的范围内不重复询问。可自主运行检查、修复实现，保持或恢复原有要求。

先尝试现有规则。确需修改判官或政策时，说明原因、影响和验证成本，完成适用验证与迁移。影响越广，验证范围也越广。自检或评审不能证明绝对正确。

## policy.mixed-warning

同时修改政策和产品时，要明确提示。分别列出两组改动、前后影响和验证成本，给出可见警告，并完成全部适用验证。警告不是人工审核关卡，不强制拆分改动，不豁免失败，也不能让候选自审变成独立保证。

## delta.selection

只检查 DELTA 影响的范围。根据变更和前后两端登记的依赖关系，选出受影响的检查；删除、改名和登记边变化也要计入。失败要追溯到具体变更与依赖。漏项就补登记，不以全仓重判兜底。完整输入和局部判定是前提；登记的依赖已全部展开，不代表语义已经完整。

## delta.candidate-judge

执行候选判官，基线只当数据。固定候选和允许使用的基线身份，只运行正在接受验证的候选判官。其他修订只能按声明用途读取固定数据，不运行历史判官，也不在判定时读取会漂移的 latest。不可变 OID 只能固定字节，不能赋予输入使用资格或证明语义。

## delta.local-ci

本地和 CI 用同一命令，并核对输入。使用同一登记命令；只有实际输入、范围、政策、执行程序、工具链和环境相同，且求值确定，才可声称判定相同。本地早期反馈、浅层检查或静态形状检查，不能代替尚未测试的远端行为。诊断两端差异，不凭本地通过就断定远端失败原因。

## test.behavior

验证实际行为。解析、判断、状态维护等关键程序，应先独立定义成功、失败和边界预期，尽可能先观察修改前的预期失败，再实现并跑通；必要时用变异验证检测是否有效。可逆文字和纯转发不增加重复的形状测试，脚本中的关键逻辑也不能免检。

## test.external-commands

涉及具体外部可执行文件的测试一律使用 mock。在命令执行边界模拟外部程序，核对参数、标准输入、标准输出／错误、退出状态，以及必要的失败和超时行为；测试不得真正调用 Git、Cargo、curl、gh、编译器、安装器等外部依赖，也不得以集成测试或真实消费者测试为名例外执行。真实构建、生成、检查和交付仍走各自登记的生产入口；mock 通过只证明被测调用逻辑，不证明外部程序的实际行为。

## test.same-language

用实现语言写测试。每个独立单元的测试、断言、驱动和测试子进程，都使用该单元的实现语言。例如，用 Rust 测试 Rust 代码，用 `sh` 测试 `sh` 脚本。不得用内嵌脚本、解释器参数或薄包装隐藏另一种语言的测试逻辑。真实外部接口的测试数据单独成文件，并明确登记。混合语言宿主要逐单元登记语言配对，不能猜语言、目录或依赖。

## evidence.program-state

让程序报告自己的状态。程序负责的成功、失败和业务状态，应由当前实际运行的程序产生，不能手填成功。没有执行的检查不提供保证；浅层校验、包装程序退出成功或工作流步骤完成，都不能证明它们没有验证过的结果。

## job.wait

等待任务，并核对原始结果。每项任务优先使用一个实际可用的宿主完成通知，或原生、真正阻塞的等待通道。完成后一次收取并核对原 stdout、stderr、退出码或 signal，以及任务身份。产生结果的程序必须等待自己的子孙进程和后台工作结束，才发布最终状态；调用方也须等待自己另行启动的任务。

禁止短周期反复查询状态、进程或产物，也不能用反复空写会话、sleep 后查询，或改名为 wait/watch 的短周期循环代替等待。允许在授权内对原任务作长周期核实，不另开同时运行的完成通道，也不新增确认关卡。真正阻塞的原生工具可以内部查询，但名称、默认间隔或包装程序退出为零，都不能证明符合等待要求或任务成功。

等待超时、暂缺通知、通道丢失或无法取得结果时，保留原句柄、已有结果和保护，状态保持未知，不重复启动。继续独立且已授权的工作，说明缺少的能力，不另造轮询器或伪造完成。

## collaboration.github-agent-identity

受保护的 agent 使用 v5 签名。principal 是接收方登记的稳定身份。每个 principal 和 machine 组合有独立的 Ed25519 密钥，同一机器上的会话使用各自的 session UUID。agent 表示运行时路径。按 (principal, machine, session) 关联已验证会话，按 task 关联协作。parent 和模型是签名者报告的字段，授权委派须另查父方记录。

发布方先取得原 GitHub 对象，再用 chrono-instructions event-format --sign-key KEY --source OBJECT.json 签发正文并更新同一对象。接收方从 github.com API 直接取得完整原对象，将其送入 event-read --trust BINDINGS.json。公钥绑定取自接收方独立受控的配置。只有退出 0 且 authentication=verified 才能采用输出的 principal 和 machine。工具缺失、旧记录、未知密钥或校验失败时，受保护身份均为未知。撤销绑定后重新验证。保持私钥隔离，泄露的私钥可以冒用对应身份。

原对象的 GitHub user.id 和 author_association 描述原作者账号和仓库关系。正文可由他人编辑。涉及权限时，独立核验当前操作主体和权限。多个账号或 bot 可以服务同一身份。动作权限按目标仓、当时的 GitHub 凭据和宿主授权判断。签名本身不授予权限。按 (principal, event) 去重，相同已签内容只处理一次，冲突保留为未知。签名者对结果的报告仍须同原检查或执行结果核对。[v5 输入、密钥登记与验证示例](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/README.md#github-工作事件)

每个新会话开始时，在发起机用 `command -v chrono-instructions` 定位命令。对可信的已安装程序直接运行 `machine` 子命令。若命中 mise 的命令代理（shim），先用 `MISE_OFFLINE=1 mise --no-config where http:chrono-instructions` 定位安装目录。取得绝对目录 `dir` 后，运行 `"$dir/chrono-instructions" machine`。查询机器名时不得加载或信任项目配置、安装工具或联网。首次回复只显示一次公开机器名。定位或执行失败时说明错误，保留未知，切勿自行填写主机名、IP、域名或系统标识。普通 v6 本机事件交给 event-format，省略 machine。两个命令都优先读取 ~/.chrono-harness/machine 中的一行公开别名，如 build-a。文件不存在时，用系统主机名的 SHA-256 摘要从固定词表取四个词，以连字符连接。同名主机得到相同结果，主机改名会改变结果。需要区分同名设备或长期固定时设置不同别名。代发或重送时沿用原值，子 agent 在另一台机器上发起的新事件使用自己的 machine。名称匹配 [a-z0-9][a-z0-9._-]{0,99}。普通事件由发送方自报，需要验证身份时使用上面的 v5 签名流程。

在 GitHub 的 Issue、PR、评论和评审中记录实际动作或结果。先写给人看的正文，空一行，再在末尾追加以下三行。GitHub 页面显示中间的摘要，API 原文保留两个 HTML 注释及其中的关联 ID。事件也可单独成文。每行从第 1 列开始，字段顺序与空格固定，首尾使用同一个随机 event。

~~~text
<!-- chrono-agent:v6 event=<event> parent=<parent> task=<task> -->
**Agent** `<agent>` · **session** `<session>` · **model** `<model>` · **action** `<action>` · **state** `<state>` · **target** `<target>` · **machine** `<machine>`
<!-- /chrono-agent:v6 event=<event> -->
~~~

agent 写实际运行时和任务路径，至少两段，每段符合 [a-z0-9][a-z0-9_-]*。session 原样使用运行时提供的原生会话 ID，例如 Codex 的 CODEX_THREAD_ID，恢复会话时沿用。只有运行时未提供时才为该会话生成一次 UUIDv4。子会话使用自己的 ID，parent 写直接父会话 ID，根写 parent=-。会话 ID 匹配 [A-Za-z0-9_][A-Za-z0-9_./:+-]*。task 是同一实际任务沿用的公开随机 UUIDv4，父子共同工作时传递它。一个 task 可包含多个 session 和模型，同一 session 也可在事件之间切换模型。在可见摘要中写完整的 session ID 和本次事件实际使用的模型 ID 或别名。model 符合 [A-Za-z0-9][A-Za-z0-9._/@:+-]*；运行时未提供实际型号时写 unknown。另行委派的独立任务新建 task，其委派事件可用 target=task/<新任务 UUID>。event 每个新动作或状态变化生成独立的公开随机 UUIDv4；传输重送复用原事件和相同字段。task 和 event 必须为小写标准形式、版本 4、变体 8/9/a/b。session、parent、task 和 event 的 ID 两两不同。只写会话标识，不写登录凭据。

action 取 task、delegate、issue、pr、review、push、ci.wait、check、build、test、release 之一。state 取 started、waiting、progress、blocked、succeeded、failed、cancelled 之一。target 取 self（本条正文所在的 GitHub 对象，适合编号未分配时）、task/<UUIDv4>、owner/repo#正整数、owner/repo@完整小写 Git OID（40 或 64 位）、owner/repo/run/正整数（可接 /attempt/正整数）或 owner/repo/tag/ASCII标签。开始、等待、解除阻塞、进展和结束时记录真实发生的转换，沿用同一 task、以不同 event 区分。等待完成通知时只发一次 waiting。成功/失败/取消结束该动作；新试验用新的事件陈述重试。保留乱序到达的每条观察，按 GitHub 原对象及创建时间组织，不以最后到达推断状态。相同 event 及内容只计一次，相同 event 内容冲突记为未知。

chrono-instructions event-format 写出 v6。省略 model 时写 unknown。event-read 从 GitHub 原始正文读取含 machine 的十字段 JSON。event-regex 输出 Python、PCRE2 和 JavaScript 可直接使用的三行正则，捕获组 1 到 10 依次为 event、parent、task、agent、session、model、action、state、target、machine，末行反向引用第 1 组。读取器核对顶层 Markdown、唯一的末尾记录、ID 独立性及首尾一致，接受 LF 或 CRLF 和一个可选末尾换行。引用、围栏及 HTML 示例中的内容按 Markdown 处理。缺失、无效、截断和歧义均记为未知。GitHub 提供作者账号，事件记录自报信息。复制整个记录能通过语法校验，身份和执行结果须分别核实。

## collaboration.github-contribution

Issue 正文说清问题或期望结果，PR 正文说清改动及其影响。正文不记操作流水账，禁止粘贴代码、大段日志或大量数据。需要佐证时链接到对应的文件、差异、检查或附件。每个 agent 开始处理某个 Issue 时，立即在该 Issue 下用一两句话留言，说明自己接手的具体工作。多个 agent 参与时各自写明分工。新功能、路线图、工程任务和缺陷修复等研发 Issue 正文必须将每个验收结果写成单独的 `- [ ]` 任务项，至少一项，验证后逐项勾选。负责交付的 agent 在报告完工前逐个核对本次工作的相关 Issue。某项 Issue 的全部验收条件满足后，立即附上证据并确认 GitHub 已将该 Issue 关闭。仍开放就以“已完成”关闭并回读状态。仍有待验项的 Issue 保持开放，写明剩余条件和下一步。研发 Issue 默认用详细的 ASCII 关系图说明要解决的问题。给节点写明参与者或组件及其职责，用有向箭头标出双方交接的数据、动作或依赖。沿实际路径画到可观察的验收结果。条件会改变结果时，在分支上写清触发条件和各自的去向。让第一次接手的人能沿图指出谁把什么交给谁、结果在哪里验证。只有一句话就能说清且没有关系需要解释的事项可用文字。Issue 分类、工作分支命名、PR 标题、关联与关闭时机遵循本规则的完整说明。先读取负责仓登记的目标分支、标签、检查和交付要求。宿主可按本规则 ID 独立选择；工作事件另由 collaboration.github-agent-identity 定义。

从下游向上游提交修复前，用受影响版本的既有约定和失败证据确认上游缺陷。缺证时不改上游。有提交权限时，只做恢复约定行为的最小修复，验证后提 PR。写权限不代表可以新增功能。新增上游功能须经用户显式授权。上游 Issue 和 PR 用受影响版本、通用约定、最小输入、预期和实际结果说明问题，让维护者无需下游仓库就能复现。下游专属名称、路径、配置和业务规则只留在下游，在那里用修复版本复验原操作。如果缺少提交修复的权限，就在上游新建或复用报告同一问题的 Issue，并在发现问题的本仓新建或复用跟踪 Issue。用本仓 Issue 链接上游 Issue，写明本仓受影响的行为，以及如何验证恢复。

[GitHub 贡献约定](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/docs/contributing.md)

## candidate.landing

小步完成交付，并确认实际落地。限制同时进行的工作，及时解决阻碍、合并符合验收的变更，不积压未交付 PR。按实际合并、发布和已验收范围报告进度。合并或发布后，要核对实际状态、落地 SHA、产物和必要的后续检查；提交、创建 PR、检查通过或状态为 CLOSED，都不能单独证明已交付。受验候选与落地树不同时，说明差异并核对受影响范围。生命周期由调用方负责时，要明确交接边界，不能把阶段完成说成已经交付。

宿主默认并行验收、按依赖合并。独立 PR 不按编号或创建顺序排队，也不因目标分支单纯前移而强制追平、重建或重跑全部检查。GitHub 默认关闭 strict（要求分支追平），保留必需的汇总检查；PR 各作业检查同一个固定合并提交，以第一父提交为基线，并核对第二父提交是事件 head。目标分支 push 按完整 before／after 检查实际落地变化，不取消彼此独立的落地运行。真实冲突、有效输入或明确依赖变化时补验受影响范围；检查后并发合入产生的新树由落地检查检测并及时修复。这个默认方案不保证检查时与落地时严格同树；有此要求的发布或不可逆操作须另有明确、已验证的合并执行方案，不能把串行追平当成默认。

只在执行 PR 操作时处理工具随结果给出的相关提醒，按需跟进或交接。不要为查看提醒单独运行命令。

## artifact.results

只保留有用成果。代码、当前规范、必要实验程序与数据、来源、许可，以及程序维护所需状态，各放在对应位置。保留的运行结果和证据必须有明确使用方或用途、负责方、有限保留期限或容量，以及清理条件；有用不等于永久保留。能支持搜索、枚举、反例或边界验证的实验就有用途，不能仅因正文没引用或未进入主构建就删除。失败应留下可复用的判据或回归用例。

禁止向 Git 仓库提交编译生成的二进制产物。无扩展名的可执行文件、目标文件、静态库和动态库都在此列，改名、打包或编码后也不得提交。提交前核对变更文件的内容和来源。可执行的源码脚本和非编译资源不受这条禁令限制。需要这些工具时，从源码构建，或下载固定版本的发行件并校验摘要。将产物放在 Git 不跟踪的位置，排除本地输出目录。对已跟踪的产物，先迁移使用方，在干净检出中验证原有入口可用，再移除仓库副本。

## artifact.cleanup

及时清理，并保全工作。按宿主登记的生命周期入口保护正在使用的对象，等待全部自有任务和后台任务，核对完成与落地情况，并做好交接。已经采用且验证的自动恢复或清理路径，应在保留条件满足、使用方结束后，及时回收可重建临时产物，包括会话中断后的产物；不能只靠记得执行 finish，回收缓存也不代表工作完成。

删除前，核对实际归属、是否仍在使用、必要使用方和保留条件，保护源码、尚未保全的独有工作与提交，以及仍需保留的证据。失败原件保留到调试和验收义务完成，不默认永久留存。明确删除资格并检查活跃使用后，可以采用普通 TTL 保留策略；年龄、目录名或空闲本身，都不能证明任意文件可删。具体操作、兼容部署和恢复边界，由宿主上下文及生命周期负责方维护。
<!-- chrono-instructions:end -->
