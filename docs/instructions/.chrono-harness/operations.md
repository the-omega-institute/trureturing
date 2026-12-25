## 8. 工具、宿主作业、等待与 CI 真跑

### 8.1 分层 make 入口与器谱

**一器一门,门随层设**:构建/发射/校验/开工走所属层唯一 make 入口。根 `Makefile` 管内容(`make test` 增量数学门,`make help` 活器谱);固定源码包的 `tools/Makefile` 管工具([完整解决方案测试](../../../docs/CONTRIBUTING.md#test-the-full-managed-solution)及 build/selftest 目标,在主仓用 `make tools-help` 查看固定命令参考)。层内只委托 canonical 实现,跨层零配方复制,哪层坏修哪层。
**有 make 目标就走目标,不现搓配方**:`make lean LEAN_TARGETS=…`/`make lean-report-scoped LEAN_TARGETS=…`、`make check-fast`(快速结构测试)、`gate`、`test`、`worktree KIND=x NAME=y DEST=<主检出父目录>/trureturing-<session-id>`、`worktree-clean`、`pr HEAD=branch MESSAGE=file [AUTO_MERGE=0] [DRAFT=1]`、`lean-cache-ensure`、`lean-cache-{to,from}-github-without-mathlib`、`emit/ingest/deposit/cover`。pr 与 pr-open 同义,以消息首行为标题,建 PR、隔离 App token、默认 arm auto-merge 并同步等 required CI;`AUTO_MERGE=0` 关闭自动合并,`DRAFT=1` 创建草稿后直接返回、不 arm、不等 CI;不外套轮询。canonical 器的前置/失败/收据契约受测试约束;需重复三遍先铸器并接 make,不留 scratchpad。〔守护:**软+硬投影**·sleep 可搜而原语可用性不可 lint;完成依赖等待须给原语名或哨兵退出码,不认等了多久〕

### 8.2 本地早反馈与远端 CI 并行

**本地 Lean 核验默认定向，全量须显式确认。** 需要 Lean 核验时，用非空 `LEAN_TARGETS` 的 `make lean` 或 `make lean-report-scoped`，覆盖受影响的目标及其必要依赖。全量编译及其间接入口仅用于用户明确要求的整库核验或定向检查无法覆盖的具体集成义务。确需全量时，先说明所需范围及原因，再在每条入口命令中显式传入 `FULL_BUILD=1`：`make lean FULL_BUILD=1`、`make lean-cache-prepare FULL_BUILD=1`、`make warm-donor FULL_BUILD=1`；`build`、缓存生产及其他间接入口同样适用。`make gate` / `ci-unit` 先用 `make gate-plan` 判断范围，若选择会触发全量编译的检查，调用时也须显式传入 `FULL_BUILD=1`。直接脚本调用将 `FULL_BUILD=1` 写在该条命令的环境赋值中，不能用空目标、裸 `lake build` 或默认导出变量规避确认。缓存缺失、报告失败、重试和“最终检查”均不自动构成全量理由。Make 全量入口及其直接脚本入口在缺少 `FULL_BUILD=1` 时拒绝执行；CI required checks 保持原有范围，全量 CI 作业须在调用处明确确认，不要求再跑一遍本地全量。〔守护：**硬+软**·入口强制确认参数，必要性由指令与评审核对〕

本地检查使用与 CI 相同的独立程序。器代码迭代用 `make check-fast` 与定向项目测试;数学迭代用非空显式目标的 `make lean LEAN_TARGETS=…`；需机器可读声明、公理与材料时，先用 `make lean-report-prepare LEAN_TARGETS=…` 编译缺少或过期的输入和工具，再用相同目标运行 `make lean-report-scoped LEAN_TARGETS=…` 提取报告。`make deposit GID=…` 按所选 GID 构建报告并执行冻结。`emit` 从所选 Scribe 的类型化声明引用取 Lean 输入；这些本地入口只构建目标、其准入检查点名的 utility 输入及各自 import 闭包。定向报告绑定其输入范围，空范围、解析失败、缺失或陈旧输入非零退出。`make test [BASE=<commit>]` 按变更路径准备定向输入、生成所需局部报告并执行 check-current。`make gate BASE=<commit> [PURPOSE=pull-request|push]` 调用钉版的 `trureturing-ci-check local-gate` 运行与 CI 相同的适用单元、子检查、测试过滤器及 TRX 校验,只把固定 base 当数据；本地包含 staged/unstaged/untracked 与 rename 两端,不删除 remotes；`make gate-plan` 仅输出选择。定向测试 `StrataLint.TestEvidence.Tests`、`StrataLint.Engineering.Tests`、`StrataLint.Configuration.Tests`、`StrataLint.Runtime.Tests`、`StrataLint.FileMap.Tests`、`StrataLint.RepositoryFileMap.Tests`、`StrataLint.RepositoryConfiguration.Tests`、`StrataLint.Rules.Tests`、`StrataLint.Engine.Tests`、`StrataLint.RepositoryContract.Tests`、`StrataLint.ResourceObservation.Tests`、`StrataLint.RepositoryTopology.Tests`、`StrataLint.ReportSupervisor.Tests`、`StrataLint.InstructionContract.Tests`、`StrataLint.Cache.Tests`、`StrataLint.Cache.Native.Tests`、`StrataLint.Cache.Release.Tests`、`StrataLint.PlaybookScript.Tests`、`StrataLint.DeclaredTemplate.Tests`、`StrataLint.CliIntegration.Tests`、`StrataLint.LeanReportScript.Tests`、`StrataLint.WorktreeContract.Tests`、`Trureturing.Truth.Tests`、`StrataLint.LeanCacheScript.Tests`、`StrataLint.ArchitectureTests`、`StrataLint.WorkflowScript.Tests`、`StrataLint.Scribe.Tests`、`StrataLint.ScriptTests`、`StrataLint.Tests` 或 `StrataLint.Lean.Tests` 时，用 `make test-project TEST_PROJECT=tools/tests/<项目>/<项目>.csproj`，可附 `TEST_FILTER=…`。在主仓根目录使用完整的仓库相对项目路径。定向测试不接受绝对路径或解决方案路径，失败时不回退到 Tools 整包。无参数的完整解决方案从主仓根目录按[全量测试步骤](../../../docs/CONTRIBUTING.md#test-the-full-managed-solution)运行。

按 `delta.local-ci` 核对本地与远端结果。Local WIP checkpoints may remain unpublished; publication requires a complete, currently checked source/projection unit. 本地保存遵守 §6.1 的时点；发布边界完成后及时推送，必要的其余本地核验与 CI 并行，不以完整本地验证作为推送前置。源文件或投影输入变更后，发布前重跑受影响的生产者及检查；连续 WIP checkpoint 以明确的 publication base、publication tip 与两者间的累计 diff 标识同一完整评审单元，不要求压成一个提交，不重写已发布历史。改 CI 自身仍按 §8.12 核验真实事件。

### 8.3 worktree 与 Lean 缓存入口

**普通 CI 与受保护分支缓存。** PR 和 push 按候选的实际变更编译选定 Lean 目标与依赖，执行对应 Scribe 和测试检查，并只读恢复缓存。受保护的 `dev` 非删除 push 触发独立整库缓存刷新作业，与手动 build 共用仓库级串行队列。用 `make pr-watch PR=<编号> HEAD_SHA=<完整提交 SHA>` 等待固定提交的 required 检查，同一 PR 的同一提交只启动一个等待任务。失败时读取对应 job 的诊断。见 [spec A22](../../../docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)。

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
本树 cwd 只用于列出遗留进程候选,不单独构成终止依据;终止须凭本任务自己创建并持有的 pid/进程组句柄或宿主作业句柄确认归属,无法证明就不动,只报告。操作要求见 [`docs/implementation-brief.md`](../../../docs/implementation-brief.md)。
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

`make pr-watch PR=n HEAD_SHA=<40 位提交 SHA>` 核对当前 PR 与固定提交的检查归属。不得从工作树 HEAD 或首次 PR 快照推测缺失参数。默认每 60 秒查询，受保护检查要求非空的必需集合且全部成功。身份缺失或矛盾、GraphQL 部分错误、检查上下文分页不完整均属查询不可用，不能据此判定检查成败。具体参数和单次运行的等待语义见[贡献指南](../../../docs/CONTRIBUTING.md#open-a-pull-request)。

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
`pull_request` 入口执行受审 PR merge tree 中的 workflow;`github.sha` 是该 merge commit M,受保护基线是 `M^1=B`,不是事件 payload 中可变分支状态。[GitHub 官方文档](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request)说明该事件按目标分支过滤,合并冲突会阻止 workflow 运行。短/长 CI、Actions/Release 缓存的触发、ref 归属、工作量、写入条件、时限与失败策略统一见 [spec A22 缓存契约](../../../docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)。普通 PR 与受保护分支 push 的 required CI 按需恢复可见种子、检查选中的变更。受保护 `dev` 的编译缓存、模块报告和 Truth Release 各用独立的发布并发组。每组保留一个运行任务和最新待办。编译发布固定 `dev` 提交，报告发布先续完上一份报告，再跟随活跃编译按依赖发布可供 PR 复用的分片，同源编译正式发布后验收完整报告。Truth 消费正式报告索引。定时与手动入口可追赶最新来源。不得把缓存成功当作 required 成功。workflow/脚本接口同 PR 原子更新并核实际调用者/被调用者版本配对；`pull_request_target` 不作为候选 CI 入口，Release 发布使用独立受信任入口。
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
