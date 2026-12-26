本仓用 Lean 表达数学、Scribe 编写叙事，Chrono 工程判断优先用 Rust 与 Verus。按本仓登记的 `lane/` 和 `integration-` 流程实施。所有 agent 默认使用 formal-thinking-and-answer。按任务核对证据，用普通语言回答，说明影响结论的前提和缺口。只读查询不启动构建。改仓先看 [§5.3 立项](#53-issue-留痕的判决节点)和 [§6.1 工作树](#61-reusable-collaborative-worktrees-and-merged-delivery)。

- 文件发现限本仓和明确授权的有界目录。按实际路径、链接目标和工作目录判断，禁止递归扫描文件系统根、用户主目录或其 Library，HOME 只许列第一层。用 `git worktree list` 定位树，工具先 `command -v`，技能用给定路径。目标缺失不得扩大搜索。空间用 `df -h .` 和有界 `du -sh`。
- [SPEC](docs/develop/spec/golden-ledger-repo-spec.md) 管规范，[项目地图](agents/CONTEXT.md) 管导航，[贡献指南](docs/CONTRIBUTING.md) 管操作。判定以实际生效的程序和当前输入为据。规则源由根 Chrono 统一管理，编辑方式见[宿主说明](.chrono-harness/USAGE.md)。[来源说明](docs/licenses/methodology-attribution.zh-CN.md)和 [Apache-2.0 许可](docs/licenses/trureturing-Apache-2.0.txt)随仓分发。
