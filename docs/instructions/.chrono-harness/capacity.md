## 10. 容量、缓存输入、账本与查询

### 10.1 静态容量的三型与派生契约

- **量腹而食,度身而衣**(淮南子·说林训)——**性能裸常数案;度身=静态,非饱否。** 反事实域:语义不变,仅变进程 vCPU 或内存配额;派生式须有类型、可机械求值并声明合法域。容量变即重算,字节可不变。并发、槽、worker、驻留批量、owner 明定「有界工作量÷版本化吞吐」等待预算在域。锁租约、协议活性、API、网络 deadline、正确或安全上限、测试夹具、格式、SL-003 目录容量在域外;参数名含 timeout/memory/batch/性能者,**不因名入域**。
  三型按产物择一:①`capacity-derived` 产容量值,声明同单位静态 `C_i`、属主单任务 `r_i` 及输入约束,同输入同值;②`relation-derived` 只证已分类端点关系,不产或赦免容量末值,依赖图无环,无未分类端点或未具名裸叶;③`policy-override` 明报「这不是派生值」、日期、域、正反读数、永久案号、owner、退出条件或复审触发,非永久。无号明写 `open(案号待开)`,不得以「待收口」代替。无源未报=违规第四形;常函数掏空分型仍属硬编码。owner 只定任务画像、具名保留、超配系数、规则选择;裁末值或平台界仍裸。
  `C_i=min_j U_{i,j}-R_i`,`U_{i,j}`=同单位适用上限,`R_i`=该维具名静态保留;`q_i=floor(C_i/r_i)`,`N=min_i q_i`。CPU上限:在线 vCPU、cpuset/affinity、核数化 `cgroup cpu.max`、runner CPU `allocatable`/`request`/`limit`;内存上限:宿主总内存、cgroup/容器 `memory.max`、runner memory `allocatable`/`request`/`limit`;两维禁混同一 `min`。无上限不入 `min`;`request`、`limit` 须入字段名,禁混称。`r_i`=属主具名强限(`-j K`/cgroup limit)或隔离、可复现、版本化峰值基准收据。具名 `r_i` 只能按 workload 身份或版本选择;按容量承载体(平台/runner/profile 等同时决定 `U` 的键)选择 `r_i`,即归③`policy-override`,须带案号、owner、退出条件。`min`/`floor` 是跨机结构,余为数据;缺一即 `open`/不可派生,禁以漂移量、RSS 时点或裸数补。容量反事实只许`U_{i,j}`变;`r_i`、`R_i`、工作量、吞吐收据、超配系数、舍入规则、合法域及一切遮蔽上限须定版且逐字节不变,不得反读`U`/`C`/`q`/`N`/当前配额派生。上述叶固定后求合法域内未受其它资源瓶颈或遮蔽上限的`q_i`相邻商边界,检查受控参数的有效末值按舍入规则变化,不查证据或元数据字段。每一遮蔽上限(平台/workload-local/harness-local)须归入三型之一:正确性/安全上限须点明域外分类依据;否则归③并带案号、owner、退出条件,不得以「独立分类」自豁免。`N<1` 即报容量不足,禁 `max(1,…)`;批量/timeout 各声明量纲、公式、合法域与边界判据。
  依数据流划界:启动现读且两读必等的 vCPU、总内存、cgroup、cpuset、容器配额、runner 规格;禁 loadavg、CPU idle/utilization、free/available memory、memory_pressure、cgroup 当前用量、运行队列、进程数、排队时长、近期耗时或吞吐流入该前馈式。后者只入性能账作 observation/诊断/离线标定;**可观测,不可控制**;禁 observation→该取值或启动后回写。第 8.4 条「直接读 CPU idle% + memory_pressure,判过载只认它」属过载诊断,不受本禁;有具名状态、稳定性契约、失败边界的动态反馈属另类机制,不受本条约束。机判:定 `C_i`/`r_i`,扰动漂移量输出逐字节不变;上限变即重算;商边界见〔守护〕④。固定事实须测;漂移值禁冒现值。**启动期静态默认派生禁负载观测进入前馈求值。**
  **违例判据**:无案试数是裸数,idle↑加 worker/久排扩槽是漂移反馈,RSS 代峰值是代理冒真值,复刻容量读取是双真源,按名字入域是作用面泄漏。**当前 override 的有界证据(2026-09-12 复核)**:`tools/scripts/report/report-supervisor.sh` 默认 `STRATALINT_LEAN_MAX_CONCURRENCY:-5`,守卫身份为 `ReportSupervisorLeanSlotTests.DefaultLeanSlotCountAdmitsConcurrentProducers`;这是 policy-override,永久 #1910,owner=仓库 τ=0 owner,复审触发为 #1910 关闭或静态 C_i/r_i 收据齐备,届时派生或撤销。脚本头注的内存算术仍是“外推不是实测”,memory_pressure 仅作异常诊断,不参与默认值。旧 perf-event-lib.sh 已由 `807f1db05d` 删除,supervisor 已不读 CPU,静态 CPU 现役读者在该复核为零,不能再称双真源。锁/协议关系的 relation-derived 守卫只示范②形状,属容量域外,不证明默认 5 派生;旧默认值的判例见 SPEC §11.28（CLAUDE.md §10.1）。性能/效率核非同质,无具名单任务强限/峰值收据时不得偷渡 r_i 或以 idle 算槽。引用用身份锚,不靠漂移行号(第 4.3 条)。
  *成熟锚*:Kubernetes allocatable/request/limit 多资源 bin-packing;cgroup v2(`cpu.max`/`memory.max`/`cpuset.cpus.effective`);前馈 capacity planning≠反馈 autoscaling;Parnas 信息隐藏/SSOT。
  〔守护:**软(当前)+未现役硬投影**·当前无 lint/test/resolver;本地检查 绿不证本条。未现役:①域内默认值禁裸数;②依赖闭包限静态容量/任务契约且与漂移零交;③定 `C_i`/`r_i` 扰动漂移量后输出逐字节不变;④非容量叶冻结且不得反读容量后,合法域每个未受其它瓶颈或遮蔽上限的相邻商边界均使受控参数有效末值按声明舍入规则变值。第 8.5 条:**「尚未 lint」不构成豁免**。〕

### 10.2 Lean 构建成本的两个坐标:缓存与证明项

**构建耗时异常时先读 `LEAN_CACHE` 收据。** `status` 和 `method` 记录缓存准备结果与来源，`project_olean_state` 和 `mathlib_olean_state` 分别记录项目层与依赖层状态，`archive_status` 和 `archive_skip_reason` 记录归档尝试。`project_olean_state: cold` 表示项目层缺少预编译产物。实际编译范围取决于入口与目标，定向冷构建只编译所选目标及必要依赖（第 8.3 条）。归因时同时检查目标范围、缓存收据及实际退出码。引用冷编译耗时须注明测量提交与构建目标。
**编译缓存和模块报告按各自索引恢复。** CI 从受保护 `dev` 第一父链上最近已验收的编译 Release 读取 `index.json`，从同一第一父链上最近已验收的报告 Release 选定报告索引，再按本次目标的实际输入匹配。编译分片使用 `<mathlib 版本号>-<模块前缀>.tar.gz`，报告分片在相应键后追加 `-report`。Actions cache 缺失时可沿索引从物理 Release 取回，缺项由 Lake 定向准备。报告发布失败时 CI 仍可恢复和使用当前编译缓存。macOS 与 Linux 的 arm64 按 `SHARED_SEED_PLATFORMS` 共用项目 buildDir 中的 `.olean`、`.ilean` 与 IR，原生产物由 Lake 按平台重新 trace 并重建。x64 不在共享族内。新增共享族须先验证编译产物与原生重建边界。

本地完整准备使用 `make lean-cache-ensure FULL_BUILD=1`。内容层快照的本地推送和取回使用 `make lean-cache-to-github-without-mathlib FULL_BUILD=1` 和 `make lean-cache-from-github-without-mathlib`。显式 integration 快照验证使用独立命名空间与固定源校验。分片发布的触发、来源、迁移与恢复规则见 [spec A22](../../../docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)。
**坐标二:缓存正常仍付不起时量证明项,不抬预算**。症状为`LEAN_CACHE` 收据显示两层 `warm`、本地 make lean 成功且远低于10min而 CI `Build candidate Lean project` 失败/被杀,或同类40–44s而该模块数分钟;不能只沿冷缓存诊断。本地绿只报成败,不报 kernel checked 时间/峰值内存,也不证明 runner 能承受。
先经 `/usr/bin/time -l lake env lean -Dprofiler=true -Dtrace.profiler=true -Dtrace.profiler.threshold=1000 <模块>.lean` 量 checked 秒数与 maximum resident set size,按声明找主成本,每改一处重量,PR 给前后读数(第 2.8 条)。

构建优化的病因、处方、配置比较与负结果读数见 SPEC §11.28（CLAUDE.md §10.2）。

**两条红线**:①**agent 不得擅自抬 `timeout-minutes` 或计算预算，不得靠重跑碰运气**(第 7.8 条:检测绝不降级,不以抬预算掩盖失败);普通 `current` 与 `ci-unit` 依 SPEC A22 使用 120 分钟（2 小时）累计计算预算，缓存/准备包与工具依赖下载准备不计入；外层 job 平台挂钟上限为 360 分钟，不承诺无限下载。独立长 producer 与定时 Release 各有 360 分钟的 job 上限；agent 不得自行抬计算预算或平台上限。②**不得为了快而削掉逃逸见证**(第 3.2 条)—— 把待判的常数直接写进定理、用 `native_decide` 把成本挪到别处、砍掉证书的完整性检查,都是把模块掏空;**一个被掏空的模块过了门也是假的过**,宁可它暂时进不去。改动只许落在 tactic 脚本、私有数据表示与 import 面上,**公开陈述的 `statement_id` 应当不变**;若确实变了,冻结 pin 须重做(SL-008 会以 `pin mismatch: stored=… actual=…` 判红,那是**先冻结后改源码**的必然后果,正序是实施 → 评审 → 修复 → deposit)。
*成熟锚*:先测量再优化、Amdahl 定律(先找真正占大头的那一项)、性能预算(budget 是约束不是可调参数)、开发机与生产环境的资源差异(works on my machine)、数据结构选择决定渐近代价。
〔守护:**软 + 硬投影,诚实分栏**·「有没有在提交前量过」不可 lint,靠对手官评审与本款。**硬投影两条**:①凡 CI 的 Lean 构建步失败或被杀,其归因**必须引用该模块的 `checked` 秒数与峰值内存读数**,只写「太慢」「太重」者按第 2.9 条判无效;②凡以「优化编译成本」为由改动既有模块,PR 说明须给出**改前改后两组读数**(与第 2.8 条同形),缺失即判该优化未经论证。**诚实边界**:`import Mathlib.Tactic` 词法可 grep,但**不设禁令** —— 确有模块需要多个 tactic,一刀切会误伤(第 7.10 条:防的必须是发生过的事,且付得起自己的代价);峰值内存**当前无任何机器门**,`RESOURCE_OBSERVATION` 只在 report-supervisor 级聚合输出 `rss_peak_kb`,**不分模块**,故本款不得声称已有机器保证。未来若升硬,须由候选判官内的消费者读取逐模块的绑定 HEAD 的成本读数,并以变异证明「成本回升会使具名检查变红」〕

### 10.3 一事不再理与内容寻址记忆化

**一事不再理**(既判力;ne bis in idem):同一输入已判不再判。纯函数 f(输入)按输入内容地址记忆化,重算即重审;禁 commit 作 key,它不是内容的最小充分集。旧保守重放未记忆化的重复成本仅是 inactive 反例,不作复建指令。
*成熟锚*:引用透明、内容寻址缓存(Nix/Bazel)、res judicata。〔守护:**软+硬投影**·纯函数性/key 靠评审,命中率/耗时可测〕

### 10.4 cache key 与权威增量补编


报告工件的复用由 Lake 编译依赖 trace、utility 输入与报告格式标识决定。模块 H(m) 当且仅当编译产物中自有 Registration、TemplateEnrollment、RootCatalog 或 Seal 输入，类型头与 owner 规则复用 Contract.Discovery；只 import 他人登记不取得 owner 身份，失败不得当空。小型输入事实只保存类型、owner 与名字投影，按编译闭包复用。每个模块报告 trace 包含自身编译闭包、utility 输入与报告格式标识；模块行与 origin 不含判官语义版本。origin 保存实际生成来源与输入投影。接口契约源码登记在 `config_inputs`，定向报告绑定配置身份。enrollment 原始输入是其 owner 模块的编译产物；原始数学义务及其证明可由契约携带并在 Reg 编译期经内核检查；checked plan、join、assessment、判词与报告收据不得成为可导入的评定权威。判官从原始输入重建结构关系并消费契约中的数学字段；plan identity 不保存源文件字节摘要或 manifest 派生值；复用验证器只查结构与工件自身完整性，禁止重算当前仓库文件摘要与缓存内保存值比较来决定模块报告复用。判官实现或规则改动不使报告失效，不回溯重判未改动登记；需要重判历史登记时用 `make lean-cache-prepare FULL_BUILD=1 REGENERATE_REPORT_ARTIFACTS=1` 重新提取登记模块报告。新增或改动的登记经编译依赖变化交给当前判官评定。契约接口改动须同一次交付迁移全部用法、删除旧路径，在准备阶段重编受影响的 Reg 模块，供报告 facet 重评，不做历史兼容。声明、公理闭包、statement identity 等提取语义或报告格式变化须更新报告格式标识；严格读取器拒读旧格式，全部模块重提取。

Release 名为 `lean-cache-v2-<resolved-mathlib>-<platform>-report-<format>-env-<execution-sha256前12位>-<publication-id>`。`format` 从 `tools/scripts/report/lean-report-selection.py` 的 `REPORT_FORMAT` 单源读取；发布与取回共用此来源。执行环境摘要使用登记输入。工具由声明的 toolchain pin 标识，摘要投影包含去首尾空白后的 pin、声明工具集合、归一化平台族、声明环境变量值；平台与架构别名归一化，同族 arm64 的系统差别不再成为环境摘要差别。报告模块、配置全集摘要及程序字节均不进入名字。manifest 的 `cache_key` 保存格式与完整执行摘要，前缀筛选后先核完整 key，匹配才下载构建归档。旧名与旧 manifest 不双读。

| 名字段 | 来源与用途 | 改变它而所复用产物不变是否可能 |
| --- | --- | --- |
| `lean-cache-v2` | 项目 buildDir 的打包协议命名空间 | 可能；是容器地址，不是 Lean 值输入；协议不变时不改前缀 |
| resolved mathlib | `lake-manifest.json` 唯一 mathlib 的已解析 rev | 单个模块可能不受影响；保留既有依赖种子分区，差量由 Lake trace 判 |
| platform | 生产者归一化 OS/架构 | 同族 arm64 的共享产物可不变；取回接受整个已声明族，原生差量交给 Lake |
| format | 报告 `schema` 的显式兼容标识 | schema 字段与接受格式随标识改变；实现改动本身不改此标识 |
| execution 摘要 | 报告收据中显式执行环境的上述投影 | 空白或平台别名改变可不变，已剔除；工具链与语义环境改变保留为兼容输入，不追求单模块最窄地址 |
| publication-id | `ci-<run>-<attempt>` 或 `local-<HEAD前12位>-<UTC含微秒时间>` | 可以；只确保发布地址唯一，取回忽略此后缀的来源，HEAD 不进入 key |

- **cache key 恰好覆盖能改变被复用值的输入,不多不少;目标不是完全命中,是不假失效**——承上条:「一事不再理」要求按内容地址记忆化,而**地址取错范围,两个方向都出病**。key **少了**能改变值的输入 ⟹ **假命中**(复用了不该复用的东西;#1201 判据管这一侧:「缓存 key 必须覆盖所有能改变被复用值或其接受语义的输入,或复用后存在独立等价重证」);key **多了**不改变值的输入 ⟹ **假失效**(命中率被一个零信息的字节归零),**本条管这一侧,二者是同一条判据的两端**。
  **判据(逐条可查)**:①对 key 的**每一项输入**问一句「**改变它而产物不变,可能吗**」——可能,它就不该整份进 key,只有它**影响产物的那部分字段**才进;②**不追求完全命中**——下游若本身是增量构建系统(lake / Bazel / dotnet),cache 的职责只是**把它送到一个近似的起点**,剩下的差量由该系统自己算;为「命中即完全正确」而把整个配置文件哈希进 key,买到的是 100% 失效,卖掉的是构建系统本就具备的增量能力;③**宽 key + 差量补编** 优于 **窄 key + 全量重来**,前提是差量由**权威的增量机制**判定(不是我们自己写的启发式);④凡 key 的某项输入是**一个文件的全文**,先问它是不是「配置文件里只有几个字段影响产物」的情形。**cache 不是真源(第 4.4 条)**,故 key 宁可宽而由下游增量兜底——取宽只损失时间,取窄损失的是正确性,二者不对称。
  **两层反例**:只改 lakefile keywords 的 metadata-only 样本实测读数见 SPEC §11.28（CLAUDE.md §10.4）。不靠加缓存层/容量/重试或预种/tag/dispatch 绕行掩盖 key 范围错误。
  已编 olean 的有效性受 `[[require]]` mathlib rev 与 `[leanOptions]` 影响;name/version/keywords/defaultTargets/lean_lib roots|globs 不影响已编 olean。样本仅测试 metadata-only,leanOptions/mathlib rev 改动的重编规模未测,ASSUMED-UNVERIFIED;它回答 lake 重编语义,不外推 CI 时长。全文/目录进 key 须证明相关字段,commit SHA 同样违反最小充分输入原则。
  *成熟锚*:Bazel 的 action key 只含真正的 input(而非整个 workspace)、Nix derivation 的输入闭包、增量构建的最小重算集、over-approximation 的成本 vs under-approximation 的风险、cache 不是真源。
  〔守护:**软 + 硬投影**·「某项输入是否影响产物」不可 lint,靠对手官评审与本条;硬投影有二:①凡 key 的输入含**某文件全文**,PR 说明须写明「该文件的哪些字段影响产物、哪些不影响」,写不出即判该 key 未经论证;②凡以「命中率低 / 缓存失效」为由改动缓存机制,须附**两层读数**——cache 层的命中或 key 变化,与下游增量层的重算规模(如本判例的 `Built` 计数),**只给其一者按第 2.9 条禁模糊措辞判无效**〕
  **【永久禁令·τ=0 owner 裁决】程序字节不得作数据产物的复用条件。** 报告、种子、收据等数据产物的复用资格只由真正决定产物字节的数据输入(Lean 源、构建配置、显式执行环境)与工件格式标识决定。禁止把程序文件、程序目录或其内容哈希放进复用条件或 cache key;评审见即拒,已有者见即删。**inspector 也是程序**:`tools/lean-inspector/**` 的 Lean 判官库、Inspector 可执行、`native.py`/`publication.py`/`materials.py` 等脚本与 C# 生产者同属程序,不是数据。判官实现或规则改变不使历史报告失效；契约接口改变通过 Reg 编译依赖自动重评；声明清单、公理闭包、statement identity 等提取语义或工件格式改变时更新报告格式标识,严格读取器拒读旧报告并全部重提取。逐模块报告工件的 trace 只含该模块自身的编译闭包、utility 输入与报告格式标识,报告 facet 核对 inspector 的预编译产物，判官程序身份不混入 trace。判官实现改动复用有效报告；Reg/D5 编译闭包不含实现包，故不因实现改动而重编。**报告复用与程序构建分责**：定向分析和模块缓存准备由 Lake 核对所选模块的编译输入，复用或按需生成模块报告。`lean-report-prepare` 显式编译定向分析所需的程序和输入。全项目缓存准备使用默认程序目标，调用者可用 `STRATALINT_LEAN_BUILD_TARGETS` 指定。〔守护：模块工件的输入校验由 Lake 报告 facet 和严格读取器负责，缓存键的输入边界由评审核对〕

报告批次在评定前固定由多个目标共享且依赖闭合的导入基座，utility claim 与 enrollment 导入计入目标闭包。规划只保留自有名字与输入标志，并释放规划读取的编译区域。常量与 owner 索引使用 Lean 既有 staged map：共享基座保留哈希表，目标与伴随声明插入使用持久哈希阶段，不复制基座桶数组；模块位置与来源分类索引按依赖顺序随编译输入加载建立，评定上下文直接读取，不保存计划、判词或新鲜度状态。每个目标的其余编译区域、常量表、元数据、评定、表达式/公理缓存与报告行限于该目标作用域；材料写出确认、报告行 flush 后先析构引用，再逆序显式释放区域，下一目标开始前不保留已完成目标的非共享大对象。跨目标生成名索引须拥有名字字符串，不借用目标区域。共享基座可常驻至进程退出，profile 将其规模与逐目标释放后的根计数、RSS 分列。native 批次打包、报告聚合与聚合验证逐模块消费，只允许成员、来源摘要、材料地址与偏移等小索引累积；批大小保持 100，观测不进入报告格式或复用条件。下游 C# 准入读取器读取一份已完成的报告，并保留各模块模板载荷与材料归档对象，不在报告生产的逐目标循环范围内。

### 10.5 git 已入账事实与重放禁令

**已入 git 的信息完全信任,禁止为验证它而重算/重放/重建**:OID 已定字节,再证明仍是原值零信息。
①冻结成员身份取 `Golden/Frozen/state/<module>.lean.json` 的存在。状态片保存 `statement_id` 与有序唯一的声明名称键/种类清单，并可保存逐声明的依赖注记（spec A14.2）。SL-008 将 pin 与声明身份同当前报告比较。覆盖核对将模块 pin 同当前报告重算的模块陈述摘要比较，声明解析使用当前报告。`make frozen-refresh` 显式测量当前编译产物，并按 spec A14.3 更新可选注记。②OID 存在/类型验证只做 base→candidate 增量，base 已验者跳过。③纯判词 f(账本)按内容地址记忆，不全量重放。④模块依赖边由当前 Lean 源码 import 解析，状态片省略依赖边。⑤升级后不得 build 旧版本取事实，旧侧声明根取受保护基线状态片，新侧取候选范围报告。
*成熟锚*:git/Merkle、引用透明、增量构建、既判力。〔守护:**软+硬投影**·重放识别靠评审；状态 schema 与当前范围报告一致性由现役读取器和 SL-008 检查〕

### 10.6 重放验证与必要查询

**重放验证与重复查询处方不同**:结果只与 git 已存值比对,相等放行不等报错,即零信息重放,删验证;结果真正进入后续判词输入则是查询,合法但重复同纯函数时按内容地址记忆。只有一次计算就无缓存收益,不得买椟还珠。
**必要查询例**：`FrozenStateCatalog.Load` 读取模块成员、pin 与声明清单；当前声明解析使用当前范围报告，依赖使用 `LeanImportAdjacency.BuildFromSources`。登记或重新钉定模块 M 只写 M 的状态片；内容相同不写，不重写冻结下游，不要求整库报告或全账闭包检查。必要的当前树查询不以事件历史或旧环境重建为输入。

### 10.7 账本强度、许可集与升级门 open

**账本冻真值、强度不退化；保证在门，不在存档。** 强度是给定 toolchain/pin 下的公理闭包。登记 Closed 模块须有当前 Lean 范围报告与标准公理闭包。mathlib 升级授权保留有效 pin 变化、源码命题等价（源码比较的已实现保证限于可解析的仓内命题及其定义依赖；真实 toolchain/mathlib pin bump 后的外部语义一般等价与外部 import 语义分别保留 spec A14.4 的 `open(EXTERNAL-PIN-BUMP-SEMANTIC-EQUIVALENCE)` 与 `open(EXTERNAL-IMPORT-SEMANTICS)`）和候选标准公理闭包条件：旧侧声明根取受保护基线状态片的 `declarations`，新侧取候选范围报告，全部受保护成员的候选闭包仍在许可集才放行。
状态片可记录上次测量的逐声明公理闭包（spec A14.2），并省略逐声明摘要、依赖边和动作历史。升级门的公理条件只比较当前候选闭包与许可集。升级授权还须满足上述有效 pin 变化与源码命题等价条件。
**许可集红线**:唯一真源,测试钉死成员恰为该集合,任何放宽走 τ=0 贵路;否则先放宽再写弱节点仍绿,保证消失。
**逐字段分层**:真源=树上无物可重导、断言当时事实,必守;加工产物=原料哈希且携权威,存值为地址,重算验证即重放;纯投影=同值第二名,消除。可机器判①升级的公理闭包比较只比许可集;②许可集单一且加公理变异有具名红测试;③写入无绕门入口。
〔守护:**软+硬投影**·目的靠评审，许可集/变异、源码等价、有效 pin 变化及候选公理闭包由现役授权入口检查；跨环境的通用数学不退化保证仍 open〕
