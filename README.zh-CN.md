# Turing Universality in Hypergraph Turán Theory

本项目把论文 **Theorems 1.1、1.2、1.3** 整理为一个独立的 Palomar 提交项目。
形式化作者及维护者为 **Xizhi Liu**；数学原论文作者为 **Heng Li、Xizhi Liu**。
公开仓库：[xliu2022/turan-universality-lean](https://github.com/xliu2022/turan-universality-lean)。
原论文题目为 *Turing universality, computability, and incompleteness in
hypergraph Turán theory*，采用所提供的 2026 年 11 月 8 日 V4 稿件。

## V5 继续形式化的进度

本分支已完成 V5 Theorem 9.1 的四项结论，见[升阶定理报告](docs/v5-structural-suspension-2026-12-09.md)。新的三均匀部分已证明实际物理模块边权、包含模糊顶点和真实缺边损失的分数公式、根权平均化及具有明确常数的精细局部化，见[实际分数报告](docs/v5-physical-score-2026-12-09.md)和[精细局部化报告](docs/v5-fine-localization-2026-12-09.md)。此前进一步完成了宏观最优点唯一性、真正的二阶导数曲率界、相对开凸邻域、最大值误差估计，以及平方权重距离不超过 8 倍分数损失的宏观稳定性，见[唯一性与曲率报告](docs/v5-macro-uniqueness-2026-12-09.md)。

现已进一步证明实际宏观最优权重的全部坐标、最大值及归一化数值在有理数域上代数，参数阈值沿用上一轮。证明使用实际有理多项式、无冗余的仿射坐标、真实驻点与曲率结论，以及新证明的非退化多项式解代数性定理；同时提供给定有理权重的精确分数求值器。见[代数性报告](docs/v5-macro-algebraicity-2026-12-09.md)。

现已进一步实现有明确误差保证的有理近似程序。输入有限宏观数据、显式坐标枚举和自然数精度 `k`，程序通过有限有理网格搜索及根块平均，在已有参数阈值下输出每个坐标误差不超过 `2⁻ᵏ` 的宏观最优权重近似；同时输出包含真实最大值 `B` 和归一化数值 `6B`、宽度均不超过 `2⁻ᵏ` 的有理区间。最大值的区间保证只要求根块平均假设。网格分母直接由实际多项式系数计算。见[有效近似报告](docs/v5-macro-effective-2026-12-09.md)。这提供了带证明的数值近似算法，尚未提供编码后的 `Primrec` 定理、最小多项式或代数根隔离算法，也未声称计算效率。

现已进一步证明模糊质量的删除增益、全局质量亏损界及实际图的等号结构。对满足兼容性、明确数值阈值及内层 Lagrangian 间隙的实际图，将模糊质量 `w` 归零、其余权重除以 `1-w`，高分时实际分数至少增加 `-d_q log(1-w) ≥ d_q w`；两个端点保留同一原图的全部缺边。内层边全部支撑在声明侧或模糊侧的两个分支均有接口，声明侧完整归一化内层权重保持不变。模糊内层分支另有 `实际分数 + 实际缺陷 + min(d_q,q⁻³)w ≤ B`，达到 `B` 时模糊权重、模块缺陷及缺边损失全为零，根与类型总权重等于已证唯一宏观最优点。见[模糊质量消除与实际等号结构报告](docs/v5-ambiguity-removal-2026-12-09.md)。这些物理删除接口采用全局内层 Lagrangian 界；稿件仅约束当前归一化内层系数的更弱删除接口仍需另外接合。

现已进一步完成有限随机归约的构造与期望传递。先按原质量选择一个端点，保持外层实际边多项式的期望，同时保留完整原内层图及其归一化权重；随后合并未共边的正权重数据点，合并次数至多为初始正权重数据点数减一。根等外部坐标逐个保持，每个固定类别的质量保持期望，装饰总得分的期望不下降。两阶段已经组合成一个有限概率树，其起点得分就是原外层与内层边集并图的实际多项式；终点线性／三次处罚、坏事件概率及近极值序列的类别界也已接回起点。优先合并活动点另有精确三次增益。见[有限随机归约报告](docs/v5-random-reduction-2026-12-09.md)。新的归约只使用当前实际内层系数，不要求全局 Lagrangian 界；此前模糊质量删除定理的假设没有因此变弱。具体守卫语法下的合法性、终点粗表示的合法展开，以及向极限对象的抽样传递仍待完成。

加强后的 V5 Theorem 1.3 尚未全部完成，仍需构造具体根码族和计算语法、提取合法图、从目标禁图性质导出统一内层间隙，并证明正增益迫使实际计算核心、完成轮廓唯一性、最终两相分类与原顶点编辑稳定性。宏观与模糊质量删除结果以实际有限码数据、兼容性和明确参数阈值为输入；其中物理删除接口仍要求内层 Lagrangian 间隙。Theorem 1.4 保持排除。下面的正式提交陈述、419 个模块清单和 Comparator 记录仍对应 V4；本分支另含已经验证的 V5 新模块。

## 包含什么

| 文件或目录 | 用途 |
| --- | --- |
| `Challenge.lean` | 三个完整数学陈述及所需定义；只依赖 Mathlib |
| `Solution.lean` | 三个对应的证明入口 |
| `comparator.json` | 唯一提交配置，同时比较三个主定理 |
| `TuranUniversality/` | 三个证明共同需要的全部 419 个项目源码模块 |
| `TuranUniversality.lean` | 汇总三个证明根模块 |
| `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` | 固定 Lean、Mathlib 及传递依赖版本 |
| `formalization.yaml` | 标题、摘要、作者、来源、AI 辅助及审阅状态 |
| `verification/combined/` | 此次合并后的实际构建、比较、公理与内核验证记录 |
| `verification/merge/` | 源码依赖闭包、合并来源及数学忠实性审查 |
| `proof-exports/` | 此次实际核验的两份完整证明导出，使用 gzip 压缩保存 |
| `scripts/`、`.github/workflows/` | 检查脚本和 GitHub 验证工作流 |
| `source/` | 所提供 V4 原论文的 TeX 源文件 |
| `LICENSE`、`NOTICE` | 代码许可证及复用来源说明 |

这是完整的项目源码包。Lean 工具链、Mathlib 和构建缓存按锁定版本获取，
不作为压缩包内的预编译依赖分发。
随包提供的导出证书可供直接内核重放；它们不是编译所需依赖。
该目录已加入 `.gitignore`，上传源码仓库时可以不提交这些生成数据。

## 如何编译

安装 Elan 后，在解压所得项目目录执行：

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
```

正常的沙箱比较与内核预检命令为：

```sh
bash scripts/verify-comparator.sh
```

Lean 固定为 `v4.35.0-rc2`，Mathlib 固定为
`065356127b1dc0016f66b7283ce0ce2c4055aa55`。

2026 年 11 月 25 日，Palomar 对提交 `971e68d2122c3901a73a6187ce96ffc97d0f0729`
完成了正式机械验证。`comparator.json` 选定的三个定理均通过陈述比较和公理检查，
Lean、NanoDa 和 con-ron 均接受了导出的证明。[官方验证记录](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/45563382429)

此前准备发布包时，本地 `bubblewrap` 因无法打开 `NETLINK_ROUTE` 套接字而启动失败。
同次准备中的本地构建、公理检查以及 Lean 和 NanoDa 的独立重放成功。
详情见[验证历史](docs/VERIFICATION.md)和[本地检查记录](verification/combined/RESULTS.json)。

## 本次整理的准确范围

1. **1.1**：单个禁用三一致超图、固定有理阈值、停机与密度二分，以及真正的原始递归编译器。
2. **1.2**：对每个一致度 `r ≥ 3` 给出有限禁图族及精确密度缩放；族编译器关于 `r` 与输入字串联合原始递归，模板编译器关于 `r` 原始递归。固定模板与输入无关，其均匀权重全局最优，且所有 blowup 都避开对应禁图族。
3. **1.3**：对一个固定阈值以上的所有一致度，给出关于一致度与字串联合原始递归的结构编译器。非停机时有唯一极值轮廓及原顶点集上的编辑稳定性；停机时有两个非空、不交的紧相，每相均与整个内层极值空间同胚，整个外层空间与 `Bool` 和内层空间的乘积同胚。

三个公开定理保留各自的存在量词，没有因合并而增加“见证必须相同”的新断言。
形式化采用已验证的机器、编码和常数实现；并未声称逐步等同论文机器、
给出所有常数的具体数值，或已经提取可执行编译器。详细对应关系见
`verification/merge/statement-fidelity.md`。

**Theorem 1.4、ZFC 内部化、后续独立项目和超越密度部分不在本次提交范围。**
被证明依赖的辅助结果保留在源码中；本项目不宣称整篇论文已经完成形式化。

`Challenge.lean` 中三处 `sorry` 是陈述比较所需的预期占位。
完成的 `Solution` 及其证明依赖不使用这些占位；没有未完成证明。

## 上传时使用什么

使用公开仓库 **`xliu2022/turan-universality-lean`** 和待审查提交的完整 40 位 SHA。
Lean 项目位于仓库根目录，提交表单中的可选项目路径和元数据路径可以留空。
Palomar 选择 **`comparator.json`**，即可同时指定三个定理；无需分别提交三份。
提交时需要公开仓库及完整 40 位 commit SHA。提供的官方预检工作流需手动运行。

可在 [GitHub Actions](https://github.com/xliu2022/turan-universality-lean/actions/workflows/palomar-full.yml)
运行完整预检，并选择通过预检的准确提交。预检不会自动提交或注册；
后续由维护者在 [Palomar 提交网站](https://submit.palomar-registry.org/)办理。
发布包和验证记录保留原始整理时的发布状态。
