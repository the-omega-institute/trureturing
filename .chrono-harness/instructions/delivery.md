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
