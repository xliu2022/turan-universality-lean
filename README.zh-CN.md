# 加强版 V5 Theorem 1.3 已完成（2026-12-10）

独立声明的完整目标 `TuranUniversality.Registry.structuralV5Statement` 已由无额外前提的定理
`TuranUniversality.Registry.structural_v5_main_theorem` 证明。

公开入口为 [RegistryStructuralV5.lean](TuranUniversality/RegistryStructuralV5.lean)。范围包括所有 `r ≥ 3`、输入之前固定的代数阈值/测试图/模板比例/平衡取整、非停机分支的原顶点修改稳定性，以及停机分支整个普通极值空间恰好分成两个不交紧相位，每个相位同胚于整个内层普通极值空间，两个测试坐标分别为 `(c, 0)` 与 `(0, c)`。

最终总构建通过 **4532 jobs**；新增 **368 个公开声明**的公理审计全部通过，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。最终定理没有留下结构正确性、覆盖性、逆向包含或模板逼近假设，也不依赖独立声明文件中的占位。

完整说明见[完成报告](docs/verification/v5-complete-theorem-1-3-2026-12-10/report.zh.md)、[验证记录](docs/verification/v5-complete-theorem-1-3-2026-12-10/verification.json)与[语义复核](docs/new-final-audit-2026-12-10.md)。Theorem 1.4（独立性定理）不在本轮范围。原有 V4 证明源码与注册配置均保留。

```sh
lake exe cache get
lake build TuranUniversality.RegistryStructuralV5 TuranUniversality.StructuralThree
lake env lean docs/verification/v5-complete-theorem-1-3-2026-12-10/axioms.lean
```

## V5 定理 1.3 的 Palomar 入口

[独立陈述](ChallengeV5.lean)涵盖所有 `r ≥ 3)，[证明模块](TuranUniversality/RegistryStructuralV5.lean)给出同名定理。
新条目沿用 V4 的内层三均匀构造，并关联[已登记的 V4 结果](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000033&version=1)。
两份配置都以仓库根目录为 Lake 项目。

| 结果 | Comparator 配置 | 元数据 |
| --- | --- | --- |
| V5 定理 1.3 | [palomar/v5-structural/comparator.json](palomar/v5-structural/comparator.json) | [palomar/v5-structural/formalization.yaml](palomar/v5-structural/formalization.yaml) |
| V4 定理 1.1–1.3 | [comparator.json](comparator.json) | [formalization.yaml](formalization.yaml) |

本地可运行 `lake build ChallengeV5 TuranUniversality.RegistryStructuralV5` 编译陈述和证明。
仓库的 Palomar 完整机械预检工作流中，选择 **V5 structural theorem** 即可检查指定提交中的加强版定理。

## 保留的旧版说明

下文逐字保留此前说明，记录历史版本和检查点。其中“V5 尚未完成”是当时的状态；当前完成状态以上述入口及新验证目录为准。

---

# Turing Universality in Hypergraph Turán Theory


## 最新接续：实际评分与合法计算圆柱（2026-12-10）

验证结果：三个 V5 入口构建通过（3,700 jobs），全部 3,654 项公开声明通过标准公理审计；741 个 Lean 源文件扫描通过，新模块无警告、无新增证明空洞；700 个受保护旧 Lean 文件逐字节保留。构建范围与未重跑的项目见详细报告。


**加强版 Theorem 1.3 仍未完整形式化。** 现已把原图真实分数、七项实际缺陷、完整有效网络、嵌入原图的等宽初始到终端圆柱以及有限窗口表的合法性接成一条经过 Lean 编译的推导链。实际竖直六倍估计、总八倍估计、真实端口存在与质量下界都已证明。最高入口是 `StructuralScoreCylinder.phase_and_legal_cylinder_of_positive_score`；它继续明确保留全声明、宏观上界、内层立方上界和根块质量等条件。

交换方块、水平边界标志、一般有限转移窗口及所有截断输入前缀都已经实际编译。新 `StructuralInputCylinder` 从真实初始行读取输入，并证明行宽严格大于输入长度加二。指定通用机器与同步器的正确性、规范历史及停机等价尚缺。

独立 V5 目标现准确涵盖所有 `r ≥ 3`、内层有理阈值、外层代数阈值、两个测试的精确坐标及原顶点编辑稳定性；完整三均匀语义结论向所有更高秩的转移也已接通。三均匀完整数值/极值分类、稳定性及编码原始递归性质仍需完成。

详见[本轮详细报告](docs/v5-causal-cylinder-2026-12-10.md)、[独立范围审查](docs/v5-causal-cylinder-scope-2026-12-10.md)和[统一验证记录](docs/verification/v5-causal-cylinder-2026-12-10/)。以下旧进展属于各历史检查点，不代表本轮仍有相同缺口。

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

现已进一步完成有限随机归约的构造与期望传递。先按原质量选择一个端点，保持外层实际边多项式的期望，同时保留完整原内层图及其归一化权重；随后合并未共边的正权重数据点，合并次数至多为初始正权重数据点数减一。根等外部坐标逐个保持，每个固定类别的质量保持期望，装饰总得分的期望不下降。两阶段已经组合成一个有限概率树，其起点得分就是原外层与内层边集并图的实际多项式；终点线性／三次处罚、坏事件概率及近极值序列的类别界也已接回起点。优先合并活动点另有精确三次增益。见[有限随机归约报告](docs/v5-random-reduction-2026-12-09.md)。新的归约只使用当前实际内层系数，不要求全局 Lagrangian 界；此前模糊质量删除定理的假设没有因此变弱。下述新进展已接通参数化端点语法下的实际终点展开；论文完整具体语法的实例化及向极限对象的抽样传递仍待完成。

**2026-12-10 已验证更新：** 前几轮的 22 个未编译模块现已全部通过 Lean。本轮新增 6 个模块和 42 个定理，将有限随机归约的粗化终态展开成实际合法超图，并覆盖零内层质量和空内层图。新的禁模式定义只取决于边是否存在，不要求见证顶点有正权；因此主路线保留整个原内层图，不需要先清理零乘积内边。统一入口 `EndpointProtectedReduction.exists_reduction_all_masses` 保留根权重及存活内层的归一化权重，证明实际外图在汇总内层后已归约，并选出一个实际得分不低于原图的结果。统一构建 3,560 jobs 通过，三均匀 1,377 项和升阶 447 项公开声明的公理审计全部通过。见[本轮完整报告](docs/v5-guarded-reduction-verified-2026-12-10.md)。V5 原稿也已逐字节收入 `source/turan_universality_V5.tex`。

**上轮已验证更新（2026-12-10，`1d5f5d3`）：** 在已完成的实际根图编译、内层禁图并入和普通根消去之上，本轮新增 12 个模块、167 个定理，完成给定有限规则目录的 canonical 同态闭包、保留每个数据顶点的真实根类分割、可计算有限普通输出族及密度转移。`RootedCompleteDensity.density_eq` 证明实际输出族的普通 Turán 密度恰好是全部实际完整合法模型得分上确界的六倍，且覆盖无边退化输入。每个 pair-covered 自由图都实际合法，每个对称化自由图都 canonical；一般自由图则通过真实权重压缩获得合法正支持。见[本轮密度转移报告](docs/v5-canonical-density-2026-12-10.md)和[原稿范围审查](docs/v5-canonical-density-scope-2026-12-10.md)。

`RootedFreeReduction.exists_normalized_reduced` 进一步将任意普通输出族自由的概率加权图接到真实规范终态，得分不下降。由此，终态统一上界能够控制所有普通自由图和普通密度；密度严格超过非负阈值，也等价于一个真实有限规范终态严格超值。部分根重表示还精确保留所有有限测试图的加权同态密度；后续规范归约仅声称得分不下降。

该检查点统一构建 3,617 jobs 通过；三均匀部分 2,229 项、升阶部分 447 项公开声明的公理审计全部通过，新增模块无警告。上轮 179 个三均匀模块和 53 个升阶模块逐字节不变。此前几个阶段的完整报告分别见[实际根图编译](docs/v5-rooted-compiler-2026-12-10.md)及[内层禁图与普通根消去](docs/v5-complete-rooted-2026-12-10.md)。

**上轮已验证更新（2026-12-10，`1cb677a`）：** 当轮新增 27 个模块、356 条 theorem 声明和 519 项公开声明，将具体物理局部规则接到真实 H/V 箭头、相位匹配和四点结构。相位实际缺陷小于 `a³/(8v)` 时，从真实禁图避免推出四点组件及严格半质量界；零相位缺陷时，整个相位域的非零权重集中在这四点。两个真实 `Fin 4` 模板、带根块权重的实际缺陷公式及交换对称也已构造和证明。见[本轮物理规则、相位与终止路径报告](docs/v5-physical-grammar-phase-2026-12-10.md)和[独立范围审查](docs/v5-physical-grammar-phase-scope-2026-12-10.md)。

实际有效网络的 forward gate 已完成：能量小于 `a³/(8v)` 时，全部可达点权重超过 `a/2`，必需关联不缺失，也没有含向前时间边的可达有向圈。`StructuralCausalTermination.phase_and_terminal_of_small_defect` 将真实根图避免、相位阈值和有效能量阈值接到一条从实际 seed 到真正 terminal master 的简单时间路径，每一步都有原图完整四边时间证书。`StructuralHorizontalEnergy.horizontal_defect_le` 从实际编译图提取准确类型域的 Jc/Rc，证明完整水平能量界；派生 attachment 的完整缺陷估计也已证明。

当前统一构建 3,664 jobs 通过；三均匀部分 2,748 项、升阶部分 447 项，共 3,195 项公开声明全部通过标准公理审计。新增模块无警告；191 个旧三均匀模块和 53 个升阶模块逐字节保持。源码扫描覆盖 704 个 Lean 文件，仅保留原有三个 Challenge 陈述占位。新增 theorem 数包含以窄 imports 复用的路径能量基础证明，不等于独立新数学结果数。

有效能量阈值仍是明确前提。全局时间组件能量账尚需完成；本轮只已证明其局部标量估计以及保留时间比较前提的八倍总缺陷推论。完整机器转换／前缀／交换规则、刚性根码、完整计算圆柱与停机识别、尖锐数值上确界、最终极值／极限分类和原顶点编辑稳定性仍需继续。加强版 Theorem 1.3 未全部完成，Theorem 1.4 继续排除。

加强后的 V5 Theorem 1.3 尚未全部完成，仍需构造论文具体根码族和完整机器规则，核对它们与原稿模型的相等，从目标禁图性质导出统一内层间隙，并证明正增益迫使计算核心、具体尖锐上确界公式、最终两相分类与原顶点编辑稳定性。给定有限规则后的 canonical／密度转移已完成，不再作为这一层的剩余缺口；完整机器编译的 `Primrec` 编码仍需连接。宏观与模糊质量删除结果仍保留其明确参数假设。Theorem 1.4 保持排除。下面的正式提交陈述、419 个模块清单和 Comparator 记录仍对应 V4；本分支另含已经验证的 V5 新模块。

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
| `source/` | 所提供 V4 与 V5 原论文的 TeX 源文件 |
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

### V5 内层端点私人证书续作的历史记录

新增了清理零权重内层边、保留真实边权多项式、具有正权私人伙伴的端点证书、
守卫核心中最多一个内层端点、行复制时混合正向禁形的条件性保持，以及清理后端点的
两根候选类型和根影独立性。还将清理后的真实图接到此前的有限随机归约和纤维权重公式。
详见 [阶段报告](docs/v5-private-partners-positive-cleaning-2026-12-09.md)。
该阶段在 2026-12-09 交付时尚未编译；随后已纳入 2026-12-10 的统一 Lean 构建和公理审计。当前验证状态以上方最新进展及相应验证记录为准。
加强版 V5 Theorem 1.3 仍未完成，Theorem 1.4 按要求排除。

### V5 行复制的概率得分桥接与四端口相位（2026-12-10，尚未编译）

已新增真实行复制图的纤维权重恒等式、内层清理后的整体期望分数恒等式、同态禁图自由性，以及四端口完成匹配只有 J/F 两种相位和公共锚边决定相位的有限引理。详见 [阶段报告](docs/v5-fiber-clone-phase-2026-12-10.md)。**新增 19 条 Lean 定理仍需在固定 Lean/Mathlib 环境中编译与公理审计**；有限有理数测试不能代替内核验证。Theorem 1.3 尚未完成，Theorem 1.4 继续排除。
