# the-omega-institute/trureturing 工具入口

[English](USAGE.en.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

开发分支为 `dev`，正式分支为 `main`。本仓选装 `cache`、`ci`、`diagnostics`、`distribution`、`harness`、`host-bootstrap`、`host-release`、`inputs`、`instructions`、`judge-ci`、`judge-cost`、`judge-filemap`、`judge-mixed`、`judge-projects`、`registration`、`judge-routes`、`judge-workflow`、`pr`、`test-git`、`worktree`、`verus`。

[组织协作规范](https://github.com/chrono-harness/chrono-harness-instructions/blob/dev/docs/contributing.md)


首次检出运行 `mise trust` 和 `mise run harness-setup`。本仓默认安装策略为 `pinned`。固定配方读取 [.config/mise/conf.d/chrono-harness.toml](../.config/mise/conf.d/chrono-harness.toml)。模板答案 `tool_versions` 可以为每个工具选择 stable、preview 或精确标签。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 会为已选组织工具安装各自最新测试版，也可以把 `preview` 换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。CI 使用 `sh .chrono-harness/install-tools.sh`，支持相同设置。各分支、标签和 detached HEAD 使用相同规则。


安装器查询 GitHub 发行时沿用显式 CI 凭据或本机 `gh` 的 github.com 登录。可运行 `gh auth status --hostname github.com` 核对。没有凭据时，公开查询共用 GitHub 的匿名配额。请勿把令牌写入模板答案或版本文件。


刷新根指南使用 `mise run harness-setup`。`.chrono-harness/rules.json` 可用 `all` 配合 `exclude`，或 `only` 配合 `include` 逐项选择规则 ID，`off` 关闭继承。


主检出的安装流程用已提交的 Worktree 配方安装用户定时服务，每 7200 秒维护一次。CI 和关联检出跳过安装。新生成的维护配置先提交，再运行安装。受管检出连续空闲满 21600 秒且满足处置条件后，先在本地 `retained/` 分支保全，再移除。活跃或不确定的工作留在原处。

安装时设置 `CHRONO_WORKTREE_TIMER=off` 可跳过定时安装。停用已有服务时，在主检出运行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`，以后安装时继续设置该变量。

如需同时移除受管策略和安装文件，先交接未完成工作，再用 `-d worktree_maintenance=false` 更新 Copier。





业务检查使用 `mise run harness-check`。


需要查询指定 PR 时，运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA`。有相关本地提醒时，PR 命令会在标准错误流中附上一行提示。



## 按变更运行检查

首次设置后提交同步的指南和宿主文件。在没有父提交的首个提交上运行 `mise run harness-check`，按宿主登记盘点实际跟踪的文件。后续使用 `chrono-worktree start` 创建工作树，在其中提交变更并运行同一检查。报告包含 registration、filemap、projects、routes、cost、mixed 和 workflow。安装脚本、选版配置和对应证明的变更会选择 `test:host-installation`。结果和操作回执在 `.chrono-harness/state/`。

[worktree.json](worktree.json) 的 `check_inputs.roles` 将 `feature/` 映射为 `delivery`，将 `integration/` 映射为 `integration`。变更需要集成验证时，交付检查仍要求有效的集成证据。

若旧 feature 工作树的 `.chrono-harness/state/origins/current.json` 记录了 `run_kind: integration`，请保留旧树、未提交和未跟踪的文件以及原始报告，不要改写来源记录。等开发分支采用新配置后，用新名称和新路径运行 `chrono-worktree start`。只迁入自己的改动，提交后重跑 `mise run harness-check`。核对改动和检查结果后再回收旧树。

生成的 `.chrono-harness/ci/github.json` 默认使用本地工作树记录。本地检查通过后，运行 `mise exec -- chrono-ci worktree-origin --context .chrono-harness/state/local/context.json`，将输出置于 PR 正文首行。宿主若将 `full_contexts.worktree_origin.source` 设为 `github-branch-publication`，请在 PR 正文写明改动与验证结果。检测器从 GitHub 分支活动核对来源，此模式下正文含本地工作树记录会使检测失败。

添加项目文件时，在 `.chrono-harness/FILEMAP.json` 登记文件、负责方和测试依赖，在 `.chrono-harness/projects.json` 声明实际命令。未登记的新文件会让检查失败，并在结果中给出路径。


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

生成的计划在登记变更时运行 `validate.rust-contracts`。接入 Rust 单元时，在所属测试计划加入操作，工具为 `chrono-judge-registration`，参数为 `["rust-contracts", ".chrono-harness/config.json", "UNIT"]`。将 `UNIT` 换成生产项目或脚本 ID，并以 test-execution 边把生产源码连到该计划。首次采用和变更项目或源码登记时，调度参数为 `["rust-contracts", ".chrono-harness/config.json"]` 的全仓操作。使用自定义检查的宿主在自己的登记中完成接入。本地和 CI 使用本仓正式检查入口。
