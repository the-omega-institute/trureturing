# 维护项目指令

从仓库根运行命令。安装与固定版本见[宿主说明](../../../../.chrono-harness/USAGE.md)。两个宿主各自维护一个受管块，`AGENTS.md` 均为指向同级 `CLAUDE.md` 的相对链接。

- 通用规则在[仓库根](../../../../CLAUDE.md)。上游按 ID 维护，根目录的 [rules.json](../../../../.chrono-harness/rules.json) 选择订阅。用 `mise run harness-setup` 刷新。根指南块外只维护首读约束、任务入口和已有链接使用的锚点。
- 项目规则在[本地目录](catalog.json)。每个主题由一条 `project.*` 文件规则和一条 `index.*` 导航组成。编辑文件规则指向的 Markdown，保留项目条件及原节号。通用部分引用根指南规则 ID。增删主题时同时修改[输出计划](manifest.json)、根入口、[宿主登记](../../../../Meta/FILEMAP.toml)和 [Chrono 登记](../../../../.chrono-harness/filemap.trureturing.json)。
- 在无并发写入的工作树运行 `mise exec -- chrono-instructions generate --host-root docs/instructions`。提交来源及[分章索引](../../CLAUDE.md)。生成的本地合读稿 `docs/instructions/.chrono-harness/handbook.md` 供跨章检索，用完可删。读取某一章直接打开索引中的原文，无需联网、生成或编译。
- 输入或别名冲突应以非零退出。核对错误所指的文件和 Git 差异，保全独立修改及回滚原件，修正来源后再生成。确认第二次运行改动为零，核对根入口、两处别名和相关章节的实际内容。生成成功只说明完成写入。

本地清单和在线订阅不能同时管理同一个块。模板升级时保留项目宿主及根指南的块外路由。恢复时一并还原同一提交中的入口、来源、配置和登记。
