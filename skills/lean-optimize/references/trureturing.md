# trureturing 适配

仅在目标仓库确为 trureturing 时使用。从当前检出的 `CLAUDE.md`、`AGENTS.md`、`agents/CONTEXT.md`、规范及相关技能读取现行规则；这里给出优化工作的路由，不替代它们。

## 工作树与任务范围

只读诊断复用当前检出，不新建工作树、不为状态回答启动 Lean。修改或会写构建产物的验证先按 CLAUDE.md §6.1 复用兼容 linked worktree，必要时用 `make worktree` 隔离；主检出保持 `dev`。

证明优化属于内容面工作，不能夹带修改 `tools/**`、验证器 Interface/Impl、`.github/**` 或其他判官面。实际问题在判官时，按现行规则披露具体阻塞并交所有者线，继续可做的内容优化。仅为性能调整读取但不绕过现有缓存锁；不使用 `LEAN_SKIP_LOCK=1` 排除等待以冒称提速。

精简 imports 时，沿导入链区分只用 Mathlib 的模块和使用 Omega 数学的模块。纯 Mathlib 模块可移除只为选择后端而引入的 `OmegaBuild.Commands` 和 `compile_only_with_mathlib`。公开转出的 Omega 声明属于下游接口，优化时保留其可见性。[后端选择](../../../src/README.md#选择编译后端)

Python 使用 3.12 或更新版本。长命令使用宿主作业/会话句柄，保持原生结束状态；其他工作树里的同名进程不属于本任务。

## 构建与验证

从 `make help` 核对当前入口；局部迭代必须有非空显式目标。例如，把下面点分名称替换为实际被测模块：

```sh
make lean-report-prepare LEAN_TARGETS="D5.Subject.Module"
make lean-report-scoped LEAN_TARGETS="D5.Subject.Module"
```

实际交付包含 Reg 源码时，把对应真实 `Reg.*` 目标加入列表；不要虚构镜像目标或只跑根包的裸 Lake 命令。最终所需检查按累计改动与 required checks 决定。

清理局部 `set_option maxHeartbeats … in` 的告警时，先移除该覆盖，用同一钉版工具链和显式目标运行 `make lean`。默认限额通过后，用相同的 `LEAN_TARGETS` 运行 `make lean-report-prepare` 和 `make lean-report-scoped`，对比声明、公理闭包、冻结指纹和适用的 Reg 结果。默认限额失败时，定位失败声明并记录诊断，恢复原有的局部限额，用相同目标确认原设置仍可通过。要报告提速，另做可比较的真实重编测量。

`make lean` 不带目标会走全项目及后续包；不要用它做单个证明的性能探针。显式全量缓存准备使用 `make lean-cache-ensure FULL_BUILD=1`，读取 `LEAN_CACHE` 中的 project/mathlib 状态、恢复方式和原因。warm 不保证 trace 当前，报告种子不相符也不自动证明正在全量重编。不要删除共享 `.lake`、伪造缓存状态或启动另一个 `warm-donor` 来代替诊断。

冷构建缺少 Mathlib 产物时，沿显式目标的传递导入链确定依赖缓存范围。若闭包含 `import Mathlib`，在 linked worktree 使用仓库的缓存入口。

```sh
MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-cache-ensure exec http:trureturing-compiled-judge-runtime -- /usr/bin/env -C "$PWD" trureturing-compiled-judge-runtime --host-root "$PWD" fetch-mathlib-roots Mathlib
```

导入闭包只包含分立的 `Mathlib.*` 根时，把沿项目模块传递导入得到的 Mathlib 根交给同一个缓存入口。例如，目标依赖 `Mathlib.Tactic` 和 `Mathlib.Analysis.Fourier.Inversion` 时可运行下面命令。所选根包含各自的上游依赖。

```sh
MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-cache-ensure exec http:trureturing-compiled-judge-runtime -- /usr/bin/env -C "$PWD" trureturing-compiled-judge-runtime --host-root "$PWD" fetch-mathlib-roots \
  Mathlib.Tactic Mathlib.Analysis.Fourier.Inversion
```

核对下载和解包读数，再以相同的显式 `LEAN_TARGETS` 构建。

需要预热主检出 donor 时，先辨认已有作业。`make warm-donor FULL_BUILD=1` 会同步干净的主 `dev` 并触发完整 `make lean FULL_BUILD=1`，它是维护动作，不能当作免费的测量前置。缓存恢复与生产使用现有规范入口，不另造搬运器。

## 托管 Lean 检查超时

从当前 PR 的完整提交 SHA 定位对应的 Actions run、attempt 和失败 job。
在 [current 工作流](../../../.github/workflows/ci-current.yml) 的
`Check current and delta with affected Lean and Scribe inputs` 步骤中，
记录 `CI_PR_LEAN` 的 `report_targets` 和 `program_targets`，
以及同一步的 `CI_COMPUTE` 耗时、剩余额度和退出码。
`CI_CHECK` 给出 `pr-lean` 的检查结论。报告时附上该 job 的链接。

当该步耗尽额度并以 124 退出时，报告托管检查超时。
如果日志另有 Lean 诊断，按目标模块和位置记录。
本地定向编译和报告以各自的目标、提交和退出码结算。

日志缺少失败步骤时，通过 Actions job 和对应 check run 的元数据核对失败步骤、
提交和退出注释。将 `<job-id>` 换成所选 attempt 的实际 job ID。

```sh
gh api repos/the-omega-institute/trureturing/actions/jobs/<job-id>
gh api repos/the-omega-institute/trureturing/check-runs/<job-id>
gh api repos/the-omega-institute/trureturing/check-runs/<job-id>/annotations --paginate
```

核对 check run 的 `head_sha` 和 job 链接。只有退出码 124 的注释可归属到该 Lean
步骤时，才附上 job 链接报告超时。例如，该步骤是唯一失败的步骤，且唯一的失败注释
是 runner 报出的退出码 124。无法归属时，报告已知的步骤失败，将其退出原因标为未验证。
若可用日志缺少目标计数、最终子进程或耗尽额度的阶段，将相应读数标为未验证。
前置缓存失败只证实其自身的失败阶段。

评估重试时，核对新旧运行的基线、实际目标范围和缓存恢复结果，
说明哪项读数支持重试。缓存命中只说明对应的恢复步骤成功，
仍须核对耗时落在哪个阶段。

## 定位共享构建锁

以 `git rev-parse --path-format=absolute --git-common-dir` 定位 Git 公共目录下的
`stratalint-lean-build.lock`。构建报告等待时，检查实际持有者与等待者。macOS 可用
`lsof` 查看打开文件的进程。Linux 上可核对候选进程的
`/proc/<pid>/fd/<fd>` 和 `/proc/<pid>/fdinfo/<fd>`，用锁的 inode 和
`FLOCK` 记录确认写锁。Roslyn 的 `VBCSCompiler` 可以继承锁描述符，在启动它的
构建退出后仍持有写锁。

用本任务的宿主作业或进程组确认持锁进程的归属。确认是本任务已经脱离构建的
编译器服务时，只结束该进程，并核对等待中的原构建是否取得锁。保留锁文件和
共享缓存。活跃或归属未明的持有者交由原作业继续处理。

## 数学身份与冻结

复用既有声明时遵守先库后证；新增 helper 必须在活推导中有消费者。性能重写不是新数学成果的名义，也不免除新内容的准入规则。

记录优化前后的完整编译类型、定义变化与公理闭包。冻结成员、声明身份、Scribe、Reg 与消化状态由现役 writer 和相应检查处理；证明体变化也要检查冻结一致性。新的数学内容转入当前 `codex-formalize` 所拥有的流程，不因本技能而省掉准入、审查或冻结义务。

性能实验程序、必要数据和结果按 CLAUDE.md §2.10 归实验仓库；主仓库不新增 benchmark 日记、命令流水、重复快照或回执副本。规范与技能正文写当前通用规则，不复制某次构建的耗时、日期或事故叙述。

完成可恢复修改后按项目规则 checkpoint；提交、独立评审、PR、required checks 与交付范围仍由原任务和仓库规范决定。本技能不自动授权合并、发布缓存或改变远端配置。

仅在明确要求整库核验或具体集成义务无法由定向检查覆盖时调用全量入口，先说明原因，每条全量命令显式传入 `FULL_BUILD=1`；间接入口也适用。直接脚本调用使用该条命令的 `FULL_BUILD=1` 环境赋值。`make gate` / `ci-unit` 先读 `make gate-plan`，选中全量构建时同样显式确认。Make 全量入口及其直接脚本入口在缺少 `FULL_BUILD=1` 时拒绝执行；缓存失败、重试、最终检查和单纯文档修改均不构成全量理由。
