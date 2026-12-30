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

文档、指令、技能无需 Lean 构建或预热。需要时用 `make formalization-setup` 和 `make lean LEAN_TARGETS=…`，目标为非空点分模块列表，按需冷构建。报告先 `make lean-report-prepare LEAN_TARGETS=…` 再同目标 `make lean-report-scoped LEAN_TARGETS=…`。只有明确整库要求或定向无法覆盖的集成义务才可全量，先说明理由，每条入口显式传 `FULL_BUILD=1`。Lake 按目标复用产物，缺失时在当前工作树编译。不得因缓存失效自动扩大。

### 8.4–8.6 宿主作业

异常核原始日志和首个诊断，长任务用宿主后台作业，保存句柄。禁无等待的后台进程、按命令模式批量终止或处理归属不明的作业。每次反思运行 `mise --quiet exec http:trureturing-transcript-selfaudit -- trureturing-transcript-selfaudit`，核长任务、裸后台和重复等待。仅在授权转录上自审，不保存副本，不作为 CI 证明。

### 8.7 等待与交接

交接缺记录用 `Meta/operator-completion`。push 用 `gh run list --event push --branch dev --commit <SHA>` 定位，单次 `gh run watch <id> --interval 300 --exit-status` 收取对应运行。

### 8.11 PR

`make pr HEAD=… MESSAGE=…` 默认自动合并，未完成评审时显式 `AUTO_MERGE=0` 或 `DRAFT=1`。非草稿已等待必需检查。有同头作业就续接，否则仅用一个 `make pr-watch PR=… HEAD_SHA=…`。禁止并发查询或另启 watcher 等这组检查。核实 PR_WATCH_RESULT、事件、head、检查 ID、run 和 attempt。Make 失败可折叠为 2，缺终态不得报绿。

### 8.12 CI 分类与实证

已验证的外部交互契约未经明确授权不得直接或间接改变。CI 最小修复仅恢复既有行为，可直提 dev，仍验必需检查、回归与真实触发。在同等保护的 integration 分支上，新增功能须连续稳定通过至少 3 个真实 PR，重构须连续稳定通过至少 4 个真实 PR。每个 PR 均须正常合入且首次 push 通过。实际覆盖过滤、路由、成功、失败、权限、工件、缓存和可比性能。无等待时长或追平要求。

保留源分支与集成跟踪 Draft。从固定 dev 基线逐层安装，再逐个镜像原 PR 净改动，首项合入分析 push 后再并行。记录候选、实际入口与复用工作流修订、运行及覆盖。行为变化或证据失效仅补受影响部分，整组失效才重计。达标后只把已验证净变更经单一交付 PR 合入 dev，核首推后收尾。

### 8.13–8.14 工作流与判官

禁止新增直接或间接断言 workflow 文本的测试。判官逻辑按层集成，每层用同基线专用触发 PR 实证应拦和应放，探针验后关闭不合。

### 8.15–8.16 内容交付与选工

核实 dev 因判官、工作流或准入面失败且本线自身未红，PR 引具名判词。Lean、SL-008 和覆盖失败自行修复。仅新增 D5、Blueprint 及冻结状态的纯内容线才可改投 `integration-theory-<date>`，不减检查，恢复即整体回流。

`Meta/ci-units.json` 管单元选工，detect 初选，source 核 Omega 影响后更新命中与绑定。required 核作业、收据和独立 Rust 验证。FILEMAP 管路径归属。缺登记就修登记。
