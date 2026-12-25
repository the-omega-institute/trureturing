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
