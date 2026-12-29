# 在 D5 中使用 OmegaMath

D5 和 Reg 从本仓钉定的 OmegaMath release 导入数学模块。Lake 解析的源码版本记录在根 `lake-manifest.json` 的 `omegamath` 条目，依赖源码位于 `.lake/packages/omegamath/`。trureturing 在根 Lake 配置中直接钉定 Mathlib，Reg 继承这个版本。引用 Mathlib 的证明放在 D5。可用独立基础编译的通用数学和严格移植提交到 [OmegaMath 仓库](https://github.com/the-omega-institute/omegamath)。

升级时，把所选 Release 的 `omegamath-release.json` 保存到 `Meta/omegamath-release.json`，添加 `tag` 字段并写入完整标签。把根 `lakefile.toml` 中的 OmegaMath 修订更新为清单的 `source`，同步更新根与 Reg 的 Lake 锁文件。

在宿主根目录运行 `make verify-omegamath-release`。从 `v0.2.1` 起，Linux arm64 和 macOS arm64 共用 `omegamath-aarch64-unknown-linux-gnu.tar.gz`。命令核对公开清单、源码提交、Lean 工具链和归档的 SHA-256，再解包并用 Lake 的 `--no-cache --no-build` 检查四个公共库。Linux 同时检查包内的 `omegaBackendPlan`，macOS 用包内的 C 产物在本机编译并链接该程序。

## 选择编译后端

按具体符号导入最小模块。普通消费模块可用两端共有的接口，例如 `OmegaMath.Data.Nat` 的 `Omega.Nat.square_mul`。纯 Mathlib 模块直接导入所需的 Mathlib 模块，省略 Omega 导入和后端指令。使用 Omega 数学接口的模块还需要官方 Mathlib 专有接口时，导入 `OmegaBuild.Commands`，在全部 `import` 之后、首个数学声明之前写 `compile_only_with_mathlib`。直接和间接导入这个模块的消费者继承后端选择。两个完整的 Lean 示例和它们的编译要求见钉版依赖的 `src/README.md`。

CI 读取 Lean 导入图，拒绝只为选择后端而引入 Omega 的模块。对于仅私下导入 Omega 数学库、其余依赖均不经过 Omega 的声明模块，CI 用官方依赖试编译，核对本地声明、证明项、公开注册和匿名算例。公开转出的 Omega 导入属于下游接口。

在本仓编译实际使用的 D5 或 Reg 目标，使用 `make lean LEAN_TARGETS="D5.S0.Computability.GuardedWall"`。针对某个 D5 声明核对公理和库来源时，使用 `make lean-report-scoped LEAN_TARGETS="D5.S0.Computability.GuardedWall"`，按所选后端解读报告。[冻结状态与发布口径](../docs/develop/spec/golden-ledger-repo-spec.md#omega-claim-fidelity)

OmegaMath owns the Omega sources. This repository consumes the pinned release.
