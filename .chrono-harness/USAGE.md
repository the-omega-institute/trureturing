# the-omega-institute/trureturing 工具入口

[English](USAGE.en.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

开发分支为 `dev`，正式分支为 `main`。本仓选装 `cache`、`ci`、`diagnostics`、`distribution`、`harness`、`host-bootstrap`、`host-release`、`inputs`、`instructions`、`judge-ci`、`judge-cost`、`judge-filemap`、`judge-mixed`、`judge-projects`、`registration`、`judge-routes`、`judge-workflow`、`pr`、`test-git`、`worktree`、`verus`。

[组织协作规范](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/docs/contributing.md)


首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓默认安装策略为 `pinned`。固定配方读取 [.config/mise/conf.d/chrono-harness.toml](../.config/mise/conf.d/chrono-harness.toml)。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。CI 使用 `sh .chrono-harness/install-tools.sh`，支持相同设置。各分支、标签和 detached HEAD 使用相同规则。


安装器查询 GitHub 发行时沿用显式 CI 凭据或本机 `gh` 的 github.com 登录。可运行 `gh auth status --hostname github.com` 核对。没有凭据时，公开查询共用 GitHub 的匿名配额。请勿把令牌写入模板答案或版本文件。


根 `CLAUDE.md` 是唯一生成的指南，`AGENTS.md` 为相对链接。[根清单](instructions/manifest.json)按顺序选择[规则目录](instructions/catalog.json)中的完整 Chrono 默认指南和追加的 trureturing 项目规则。编辑项目条款时修改 `project.*` 对应的 Markdown 文件，链接以生成后的仓库根为准。运行 `mise exec -- chrono-instructions generate --host-root .` 并提交来源及指南。`mise run harness-setup` 安装工具后执行同一生成命令。

通用正文和章节顺序取自固定发行的中文默认指南。升级时用 `mise exec -- chrono-instructions publish-rules --locale zh-CN` 读取完整原文，并用 `mise exec -- chrono-instructions init --host-root <空目录> --locale zh-CN` 核对默认布局。审阅后同步更新目录和清单，保留许可和项目例外。使用本地清单时不运行 `sync-rules`，线上变化随版本升级纳入。模板更新后核对安装命令和检查入口。

`mise run harness-rust` 在编译时把根文件的实际字节交给 Verus 验证过的函数。生成标记须位于首尾，通用和项目部分均须非空。从首个 `# trureturing` 标题至结束标记前的换行最多 32 KiB。`test:host-installation` 计划中，`test.installation-commands` 用 sh 模拟命令，核对参数、输出和失败短路。安装器的生产检查 `verify.host-installation` 需要在 `PATH` 中提供 `jq`，运行 `sh .chrono-harness/check-installation.sh`，核对唯一输出、登记源、通用 ID、原文与顺序，比较默认章节，在隔离目录从空文件再生并逐字节比对。项目规则的语义和命令时效仍须复核。数学陈述按项目的 Lean 和冻结流程验证。


主检出的安装流程用已提交的 Worktree 配方安装用户定时服务，每 7200 秒维护一次。CI 和关联检出跳过安装。新生成的维护配置先提交，再运行安装。受管检出连续空闲满 21600 秒且满足处置条件后，先在本地 `retained/` 分支保全，再移除。活跃或不确定的工作留在原处。

安装时设置 `CHRONO_WORKTREE_TIMER=off` 可跳过定时安装。停用已有服务时，在主检出运行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`，以后安装时继续设置该变量。

跨库维护需要选用支持 `--scope` 的 Worktree 安装器和定时程序。在可信主检出运行 `CHRONO_WORKTREE_SCOPE=/absolute/scope.json mise run harness-setup`。范围文件由本机维护人员保管。首次安装未指定范围时只维护当前克隆。

先用 `{"schema":"chrono-worktree-scope/v1","roots":["/work/projects"],"owners":[]}` 替换示例路径做只读盘点。要授权维护，请[逐一登记可信主检出](https://github.com/chrono-harness/chrono-harness-worktree#readme)，并将关联树所在位置纳入范围。核对 `maintenance_scope`、错误和各仓原始回执。更改范围或退回单仓前先卸载已有服务。

如需同时移除受管策略和安装文件，先交接未完成工作，再用 `-d worktree_maintenance=false` 更新 Copier。

在已登记此清理策略的关联工作树根目录下，可将研究 CLI 可重建的临时简报、草稿、报告和日志写入 `build/research-tmp/`。主检出须让该路径保持不存在。主检出以 `main_cache_only` 登记时，可以选中已登记为可丢弃且当时不存在的路径。主检出的旧临时产物、用户原件、活跃草稿和仍需保留的证据均放在该路径之外。任务完成且读写进程全部退出后，现有 Worktree 生命周期按原有条件回收该目录。

策略合入 `dev` 后，从 `dev` 创建新任务。现有的关联工作树继续使用登记时绑定的已提交策略。迁移已登记的工作树时，先在该树提交匹配的清理策略和精确路径的未跟踪产物登记。等该树的使用者全部退出，并处理待完成的交接，再在目标工作树根目录运行 `mise exec -- chrono-worktree migrate --path <tree>`，采用该树自己提交的策略。即使目录尚不存在，原生迁移也要求目标 `HEAD` 已提交这项精确登记。旧 `HEAD` 缺少该登记时继续使用原策略。

Copier 更新时，核对两个平台的精确路径登记和清理条目仍在。





业务检查使用 `mise run harness-check`。


需要查询指定 PR 时，运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`。有相关本地提醒时，PR 命令会在标准错误流中附上一行提示。



## 按变更运行检查

安装后执行 `mise run harness-rust`。宿主 CI 覆盖的每次 PR 和推送都运行 `rust-verification`，缺少成功结果时 `required` 拒绝。该命令比对 Git 与登记表中的 Rust 路径、检查生产契约，并用 Verus 验证登记的证明根。

[全仓登记表](FILEMAP.json)读取[宿主路径](filemap.trureturing.json)和[工具路径](filemap.template.json)两个分片，并按固定 Git 树展开七条非 Rust 内容规则。Rust 源文件和测试逐一登记，同时按路径顺序维护[宿主登记表](../Meta/FILEMAP.toml)。

完整检查使用 `mise run harness-check`。先从含相同配置的基线通过 `chrono-worktree start` 创建工作树，再提交候选。既有检出没有来源记录时需保留现场，无法从该树执行完整本地检查。GitHub 端按分支发布历史核实来源，PR 正文省略本地来源记录。宿主交付分支前缀为 `lane/`，集成分支前缀为 `integration-`。

语义变更需要集成证据。从已配置的检出执行下列命令，`name` 是新任务名，`destination` 是检出外尚不存在的绝对路径。在新工作树安装工具、提交候选并运行 `mise run harness-check`，由检查生成集成证据。

```sh
mise exec -- chrono-worktree start --host-root . --config .chrono-harness/worktree.json \
  --kind integration --name "$name" --path "$destination"
```


要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```


## Verus 能启动，Z3 却无法运行

模板支持固定 Verus 发行包随附的 Z3 求解器。即使系统无法加载 Z3，`verus --version` 也可能成功。Linux x86_64 上，Verus `0.2026.12.06.d8ac11a` 随附的 Z3 需要 glibc 提供 `GLIBC_2.38`，libstdc++ 提供 `GLIBCXX_3.4.32`。本机和 CI 运行环境都要满足这些要求。

打开 `mise run harness-check` 输出的报告，找到失败的 Verus 操作（例如 `verify.host-adapters`），在 `.chrono-harness/state/` 下查看该次操作的原始 `stderr`。生成的检查不会透传终端的 `VERUS_Z3_PATH`。如果加载器报告 Z3 缺少运行库，请换用提供这些库的兼容系统镜像。模板不支持自定义求解器路径。保留环境隔离和固定的发行包。

用相同源码重跑同一检查，确认该项证明实际执行、通过且验证了预期项目。跳过操作或验证数为零都不能证明已经恢复。



<a id="rust-contracts"></a>

## Rust 生产函数契约

在应用实际调用的函数上用 `ensures` 写明业务要求及边界输入的结果。外部边界函数声明前紧邻一行 `// verus-boundary <sha256> <理由>`。摘要取自源码检查诊断，理由写明行为测试覆盖的外部操作。

在 FILEMAP 中为生产源码登记证明根与操作，在所属测试计划中调度同时带 `--no-cheating` 和 `--no-external-by-default` 的 Verus 操作。登记判官核对函数与计划，Verus 验证后置条件。

`reserved_files` 需要按候选提交的固定 Git 树展开。首次接入和登记变更时，按 [projects.json](projects.json) 中的全仓参数调度 `validate.rust-contracts`。

```json
["rust-contracts", ".chrono-harness/config.json", "--candidate", "{candidate}"]
```

接入 Rust 单元时，在 `--candidate` 前插入生产项目或脚本 ID。所属测试计划使用 `chrono-judge-registration`，生产源码以 `test-execution` 边连到该计划。运行器会替换 `{candidate}`。直接在本地调用判官时，用 `git rev-parse HEAD` 输出的完整提交 ID。
