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
