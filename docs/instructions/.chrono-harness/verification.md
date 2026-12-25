## 9. 验证、变异、引用完整性与确定性

### 9.1 陈述回声、TDD 与胶水边界

**陈述回声先行,先测后码。** 先核要证的题,防证对错题。任何新工件/包/工具/规则或既有程序修改,先写完整集成/单元测试作可执行需求契约,先行为边界/失败态(fail-closed),再正例;只实现转绿所需,红→绿→重构,不镀金。未先测不得直接实现。
**胶水不写单测**:TDD 管类型/判决/解析/状态机等承重程序;只组合 canonical make/gh/git 并转退出码/哨兵的脚本,权威在被调程序的门/测试,不重复造测试套件。胶水须开头 fail-fast 验全部输入且 exit 可辨、落真实哨兵、幂等或安全重跑。一旦自有结构解析/红绿判决/状态维护,即升为程序迁 tools 走 TDD,不借脚本名豁免。
*成熟锚*:需求确认、可执行规格、reuse-before-build、先库后证。〔守护:**硬+软+半硬**·硬面仅现役 build/kernel/manifest/frozen-ledger;先测/检索靠评审与自觉,胶水分类靠评审、三义务现场验。报绿须真跑看退出码;新程序缺覆盖、重证已有定理均评审打回,不留过程档案(第 2.10 条)〕

### 9.2 引用的存在、一致性与消费者

**引用须机械可判,悬空即红**:GID/路径/类型/组件 id/摘要/entrypoint/ticket/anchor 等指向性字段,须有消费者从被指向侧查找/重算,对不存在或不一致 fail-closed。只验十六进制/路径格式不算指向检测;无检测即无症状断链。
新增指向字段同 PR 必给消费者,否则不得进 schema。发现未检测引用,只能补检测,或删字段并同步删相应规范,不得字段/现役承诺都留着不执法。
引用校验的样本缺口见 SPEC §11.28（CLAUDE.md §9.2）。
*成熟锚*:外键/参照完整性、Merkle 校验、链接检查、编译期符号解析。〔守护:**半硬**·每类有无 fail-closed 消费者可普查,尚无 lint,由对手官守;格式冒充指向是主要伪装〕

### 9.3 变异证据与六元组

**检测存在只能由变异判,机制存在/正确不等于已被钉住。** 打断生产机制须有具名测试红,否则未覆盖。有效红须 `compile_errors=0` AND 非零退出 AND 具名 `[FAIL]`;禁以编译失败冒充测试失败,变异整块删除不留不可达代码。审 diff 分别看删/增名字,净数相等不保证钉子保留。放行侧须独立覆盖,全拒坏门也能过全套仅拒绝测试。
**完成证据六元组**:变异位置 → 具名红测试 → compile_errors → 退出码 → 还原 → **跑前预期红的条数/名字**,缺一不认。前五项验有无红,第六项验应红者是否都红;期望值必须独立于被测函数,不能跟实际一起变而恒真,别的测试红不证明该钉子有效。
预期在跑前写,不事后合理化。实得少须逐条分清不覆盖此变异或自指/恒真;多也须查是否越界,越界变异无效。**不要求预期与实得相等,要求差异归因**,结论随六元组给出。
〔守护:**软+硬投影**·变异真实性靠对手官,六元组与差异归因为完成义务,不冒称已有 lint〕

### 9.4 验证条件与分支上下文解耦

**验证条件不得耦合承载分支**:changed-path 门若只在修改该门的真实树测试,会恰落在可通过的一侧,同分支加用例无法排除。须换上下文核验。
〔守护:**软+硬投影**·changed-path 门的测试至少在命中闭包/不命中闭包两类分支各跑并给读数〕

### 9.5 head/base 与远端状态独立性

各 CI 作业按职责调用固定版本的 `chrono-ci`。检测使用 `isolate-required-job`，已检测作业使用 `isolate-detected-job`，已选作业使用 `isolate-selected-job`，发布探针使用 `isolate-optional-job`。PR 检出 `GITHUB_SHA=M`,核对双父与第二父为触发 PR head,第一父 `B=M^1` 只供 delta 和路径判定读数据。普通 push 核对 `HEAD=GITHUB_SHA=event.after`,按完整 `event.before→event.after` 端点差异判断 hit。全零 before 时,从固定载荷核验新分支引入的提交范围,仅创建引用时生成空清单。缺失或不可核验的范围使选工失败。schedule/dispatch 也核对 HEAD 与 GITHUB_SHA。取得所需固定对象后移除 remote 与 remote refs;坏身份或缺失对象显式失败,不猜移动分支。

独立的 `check-current` 检查最终树。定向 `check-delta` 读取显式的 `--protected-base`、变更清单及适用的局部报告清单。普通 PR 与 push 用 `check-source` 执行文件和容量诊断，有可读基线且命中源码 delta 路径时追加基线容量检查。base 只作为数据读取。独立测试入口验证真实 TRX，compile-proof 验证预期编译拒绝。

`detect` 作业按 workflow 内的单元白名单一次决定各单元是否命中,不产生跨作业计划或执行证据。PR 与 push 只读恢复可见的缓存,缓存命中不代替实际程序退出码。所有检查只执行候选代码,其它修订只按固定输入角色读数据;不在判词中查询 latest 分支。PR 检查时 M1 与落地 M2 的差别由 dev push 检测,不许可 strict。

移除 remote 只剥夺按名解析能力,固定对象与显式网络 URL 仍可达;这不证明远端完全隔离。候选可以修改 workflow,本文不提供 base 侧 workflow 文本保证。实际事件、权限、缓存与部署版本须按 §8.12 真跑核验,不新增 workflow 文本形状测试(§8.13)。

### 9.6 测试时间、确定性与接线边界

**功能/架构判词只依被测输入与注入时间,不依挂钟/机器性能**:时间只能是显式输入、fake clock/virtual time或钉住生产常量;真实等待仅 infrastructure-hang-guard,不承判词。性能实验分离,禁以 elapsed/重试次数/N 秒完成/宿主负载判红绿。
**符号硬门**:三个 xUnit 判词项目以 `BannedSymbols.Determinism.txt` 的 RS0030 精确禁 DateTime.Now/UtcNow、DateTimeOffset.Now/UtcNow、Environment.TickCount/TickCount64、System.Random、Thread.Sleep(Int32|TimeSpan)、Task.Delay(Int32)、Task.Delay(Int32,CancellationToken)、Task.Delay(TimeSpan)、Task.Delay(TimeSpan,CancellationToken)、Task.Delay(TimeSpan,TimeProvider)、Task.Delay(TimeSpan,TimeProvider,CancellationToken)、System.Diagnostics.Stopwatch;编译失败证明逐 marker 对齐 RS0030。
**hang guard/TRX**:`TestProcessRunner`/watchdog 行为测试把已路由子进程 guard 钉为 SkipException;[完整解决方案测试](../../../docs/CONTRIBUTING.md#test-the-full-managed-solution)在隔离检出的工具源码目录运行 `make test`，构建只引用 Engine 的 `StrataLint.TestEvidence`,经其 `TestResultEvidence.Load` 读 TRX,reason 以 `infrastructure-hang-guard expired` 开头即独立 INFRASTRUCTURE_UNRESOLVED、非零退。`list-test-owner-assemblies`、`verify-trx` 与 `compile-proof` 的实现均由该工具持有,CLI 通过项目引用转发这些命令。
**能力桥与时长**:`TestScratchRoot.cs` 只放一个具名 TestEnvironmentBridge,架构测试按路径/每能力各一次钉住;是否滥用为性能判词靠评审。tracked tools/tests/**/*.cs 时长集中唯一 TestBudgets.cs,成员各标 pinned-production-constant 或 infrastructure-hang-guard,这是**全软约定**,本地检查 绿不证明来源完备。
**不造时长语义门**:字面扫描可被别名/静态导入/构造/派生绕过;严格 AST spine 既有 false-known(含 selector 夹带额外读取),又把既有合法多 Where/tuple/Sum 管线从 admit 翻成 unknown,违保守扩展。当前无 D 机器,verify-conservative/base-candidate 对/证书已退役;收紧翻旧真、放宽漏判是当前词汇盲核,撤机器判据,不继续补 matcher。
**两维反例**:①别名、静态导入、显式/目标类型构造、常量派生、default(TimeSpan)、DateTime 相减、外部 helper、dynamic/反射、source generator、P/Invoke、shell/Make/Python 时间源、未列 timed-wait API,以及具名 budget 被用于性能判词。②pragma disable RS0030、NoWarn/editorconfig、条件假 PackageReference/AdditionalFiles、MSBuild 排除源码/不编 architecture、CI/plan 不执行、未接线新项目。符号门不完备,接线也须审计,不可 lint 不豁免。
**保留确定性实现**:report-supervisor.sh lock/build deadline 注入 `STRATALINT_SUPERVISOR_CLOCK`,夹具持久步进 clock+FIFO/sentinel 推进,真实让步等待不判结果。#261 disk/fd 耗尽有案,resource-observation-lib.sh 留 disk free/fd soft limit,supervisor 留 fd/RSS peak,只写 RESOURCE_OBSERVATION,采集失败不改业务退出码。无功能判词的 perf ledger/elapsed comparator/预算/汇总/report 命令已删除。判错征自查:同输入换慢机器会变红绿即违规;flaky 隔离不替根因修复。
*成熟锚*:hermetic/deterministic tests、virtual time/fake clock、避免 sleep 同步、性能/功能分离。〔守护:**硬门+硬投影+软约定**·硬仅接线项目列明 RS0030 符号及 TRX fail-closed;桥位置/marker 对齐为硬投影,时长集中/未覆盖语义与接线形状全软,靠评审及变异〕

### 9.7 依赖闭包增量与全量读取的分界

**检测放本次变更的依赖闭包,不全仓重算;漏项就补闭包(含反向依赖),禁全量兜底。** 理由为归纳:空仓一致,每次增量保持一致,重验已守历史不增信息,同于第 4.4 条的时间投影。
**禁全量派生作门,不禁全量读取建索引**;索引可补增量闭包。全量重算作为一次性对齐/迁移 producer 合法,不得挂准入门。第 8.16 条显式登记权威范围内仍以该条为准。
改实现便传 changes=null、只按路径前缀而非被依赖值唤醒、有 delta 入口却让门走全量,均违规。路径改名而 statement_id 集不变不得冒成所有边状态变更;派生读 base/diff 时,搬到其计算状态又使值翻转会形成无可满足位置的自锁,不能用全量兜底解决。
*成熟锚*:归纳不变量、最小重算集、写入时数据库约束、禁重放已入账、引用透明/记忆化。〔守护:**半硬**·入口及退全量分支、唤醒输入是否读依赖值可机器判;闭包完备性不可 lint,靠对手官/判例,漏一类补一类〕
