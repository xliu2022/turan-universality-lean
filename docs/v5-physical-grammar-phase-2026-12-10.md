# V5 加强版 Theorem 1.3：具体物理规则、相位完成与终止路径

日期：2026-12-10（北京时间）。阶段基线：`1d5f5d31f9af46b53dc4c25e45113b12b1b27065`。工作分支：`v5-physical-grammar-phase`。

## 本轮推进了什么

**本轮把具体局部禁图规则接到了实际结构提取和定量能量论证。** 现在，从满足这套根标记禁图避免条件的真实三图出发，已经可以提取实际水平关系、时间关系和相位匹配；相位缺陷足够小时，证明四点结构必然出现；有效能量足够小时，从实际种子出发的时间关系必然到达一个真正的终止状态。

这个结论已经比“给定一个合法计算模型，再证明模型里的性质”向前推进了：局部合法性由实际生成的有限禁图目录给出，四点性、关系容量和有限时间终止都由证明推出。

**整个加强版 Theorem 1.3 仍未完成。** 这里的终止状态属于给定有限状态表，尚未与论文具体机器的停机等价连接；完整因果窗口、输入前缀、交换方块和计算圆柱仍未加入。物理总缺陷到有效总能量的全局时间部分、论文数值上确界、最终极值／极限分类与原顶点编辑稳定性也仍有工作。Theorem 1.4 继续按要求排除，已完成的 Theorem 9.1 四项结论保持不变。

详细逐项原稿对应和范围限制见 [数学范围审查](v5-physical-grammar-phase-scope-2026-12-10.md)。本报告中的源码路径均相对项目根目录。

## 1. 规则已经具体生成，并能读回原图

`StructuralPhysicalTypes` 给出实际不相交类型：每个状态一个 master、一个水平 port；每个非终止状态一个输出 port；另有 payload、phase port 和 neutral。七个物理模块分别为 $J_c,R_c,K_c,\mathrm{time},J,F,G$。类型数为

\[
2|\mathrm{State}|+|\{s:\mathrm{terminal}(s)=\mathrm{false}\}|+3.
\]

`ComputationalGrammar` 实际枚举容量、复制错误、正反 coherence 和同星叶对错误。`ComputationalSemantics.free_catalogue_iff` 证明目录避免与相应语义的双向等价。`ElementaryTypeRules` 加上真实 root-block 类型权限；`StructuralPhaseRules` 加上三个 phase matching、相反类型和单 anchor。

这些模式都由正的现有边见证构成，不靠缺边测试。单个模式最多五个数据位置、十个原子。完整目录中的关系只在各自规定类型域内解码，保留其他不同类型之间的 baseline 边。

交叉审查发现并修正了一项真实域问题：$K_c$ 的源必须是非终止 master。修复不仅调整了复制规则，还同步调整两个方向的容量、`UnitK`、正向 coherence 的源和反向 coherence 的第二个源。新增 `terminal_not_unitK` 直接由类型域证明终止 master 不会被读成 $K_c$ 源，避免误禁原本合法的 baseline 边。

`RootedStrictComplete` 还补上了编译时的语义适配。已有严格模式再次经过角色识别时，若不保留位置互异性，会改变 matching fork 的含义。本轮证明

\[
\mathrm{Free}(\mathrm{expand}(\mathrm{separated}(L)))
\iff\mathrm{Free}(L),
\]

使整个编译过程精确保留原目录的严格语义。`StructuralLocalCompiler.model_iff` 随后将实际根图避免性与完整局部模型等同，包含代码合法性、内层 hom-free 和端点条件。

这套局部规则已接到实际普通有限禁图族。设根数为 $q$，内层输入图阶数为 $n$，根标记源的阶数界为 $q+\max\{n,75\}$。`density_eq` 给出普通输出族的 Turán 密度等于实际合法模型边多项式上确界的六倍。**常数 75 只覆盖本轮局部目录；完整机器窗口加入后须重新给界。上确界也尚未识别为原稿的数值 $F_\beta(\ell_\beta)$。**

## 2. H/V 是从真实图中提取的完整关系

`ComputationalArrows` 的水平关系使用真实 $J_c;R_c$ 两边证书；时间关系使用四条全部存在的关联

\[
J_c(c,h),\quad K_c(c,b),\quad
\mathrm{time}(d,h),\quad\mathrm{time}(d,b).
\]

在所选 covered 支撑上，容量规则证明这些关系都是左右唯一的 partial matchings。正反 coherence 保证两条分别存在的时间路线能拼成同一个完整时间箭头。`PhysicalComputationalArrows` 进一步证明源状态在两个 port 上复制正确，时间箭头的源非终止、目标非初始。

这里的 covered 条件指不同支撑位置都有所需 root-shadow guard；它由真实 reduced 正支撑自动提供。一般未经归约的图仍须明确满足这个前提。

## 3. 小相位缺陷迫使四点结构出现

`DecodedPhaseSystem` 从局部禁图避免提取三个实际匹配 $J,F,G$。它不假设四点组件或闭合性。相反类型规则包括两端合并的见证，因此实际排除了共同 $J/F$ 边；匹配容量与 anchor 共同处理所有可能的位置重合。

令 payload 权重为 $a>0$，非负数据权重总和至多 $v$。`PhaseEnergy.completion_of_small_defect` 证明

\[
D_{\mathrm{phase}}=D_J+D_F+D_G<\frac{a^3}{8v}
\]

时，该 payload 所在的相位组件必然恰为四个互异位置 $p,c,b_0,b_1$，而且

\[
J=\{pb_0,cb_1\},\qquad F=\{pb_1,cb_0\},
\]

组件内 $G$ 只能采用这两种配对之一，四点权重都严格大于 $a/2$。缺失关联会产生真实 ground 能量；路径估计证明这么小的缺陷不允许出现缺失，所以“闭合”已经是结论。

`StructuralPhaseCompletion.of_small_defect` 将上述结果读回原三图，输出实际 singleton 类型声明、真正的初始 seed 状态以及实际 root-block 边。组件指所选支撑上的 typed phase 组件；取整个正支撑时才相应覆盖整个正相位支撑。

零缺陷方面，`PhaseZeroEnergy` 进一步证明全部相位域 $X\cup Y$ 的非零权重集中在同一个四点组件，每个点权重相同，故

\[
\sum_{z\in X\cup Y}x_z=4x_p.
\]

这组零能证明不要求 ambient type 有限，也不要求权重非负；但 $X,Y$ 和实际匹配仍为有限集合，尚未构造无限匹配与可数能量和。

`PhaseTemplates` 给出两个真实 `Fin 4` 系统，分别具有严格正的零缺陷概率权重。它从实际平方和算出两种带根块权重的 phase defect：

\[
\frac{(Z_J+Z_G)d_J+Z_Fd_F}{2},\qquad
\frac{Z_Jd_J+(Z_F+Z_G)d_F}{2}.
\]

交换两个 port 权重并交换 $Z_J,Z_F$ 后，两式严格相等；总质量、两侧质量及非负性也保持。这是实际相位缺陷的对称，完整目标函数与最终两相最优值还需要后续连接。

## 4. 低有效能量已经推出真实终止路径

`EffectiveEnergy` 保留不同关联的独立边编号，避免把端点相同的不同模块能量混为一项。unit 边可双向行走；doubling 边只允许向前。

`ForwardGate` 证明：若起点权重为 $a$，并且沿允许方向第一次降至 $ca$ 以下，其中 $0<c<1$，则

\[
c(1-c)^2a^3\le vE.
\]

所以 $E<a^3/(8v)$ 时，所有可达位置都保持权重大于 $a/2$，不能缺少必需关联，也不能形成包含向前时间边的可达有向圈。证明已经处理删圈、真实边编号去重、质量计数和 Cauchy，不是把这些能量结论作为假设。

`CausalTermination` 用有限性与无时间圈推出一条纯时间路径到终止位置。`StructuralCausalTermination` 再将它接到真实原图和实际状态：非 master 位置不要求时间后继，因此不会把 payload 或 phase port 误算为缺失时间边；从 master 出发的时间链终点仍是 master，所以最终得到的确实是 `terminal s = true` 的状态。

最终入口 `StructuralCausalTermination.phase_and_terminal_of_small_defect` 同时使用上面的相位阈值和有效能量阈值。它从 payload 提取 seed 及真实 attachment，然后给出从这个 seed 到真正终止 master 的简单时间路径；每一步都是原图中的完整时间证书，路径长度严格小于数据载体基数，每个路径位置的权重都大于原 payload 权重的一半。

**这两项能量阈值目前都是明确前提。该定理没有声称已经从完整模型的正增益无条件推出阈值，也没有声称这条路径已经是论文的合法完整停机计算圆柱。**

## 5. 物理能量连接的具体完成程度

`MatchingComposition` 对真实匹配的组合证明完整 defect 控制，present error 和两侧 missing-incidence 平方均计入。由此得到

\[
D_H\le2(D_{J_c}+D_{R_c}),\qquad
D_{A_0}\le2(D_J+D_F).
\]

后者的 attachment 正是“payload 和 seed 在 $J/F$ 上有共同 port”，没有额外输入 matching 证书。完成相位时，它的 pair set 恰是唯一的 $(p,c)$，权重恰为 $x_px_c$。

`StructuralHorizontalEnergy` 已将前一个估计接回实际编译图：从根标记禁图避免和 covered 支撑直接提取准确类型域上的 $J_c,R_c$，证明它们组合得到的 pair set 恰是此前的实际 H 关系，然后推出完整水平缺陷估计。调用者不需要另行提供匹配或水平能量条件。

`HorizontalEffectiveEnergy` 还证明实际带边编号网络的合并公式，重复的 ground 顶点只计一次。其 `assembled_energy_le_eight` 在给定时间部分估计

\[
E_V\le6(D_{J_c}+D_{K_c}+D_{\mathrm{time}})
\]

时，已经推出相应七项缺陷之和的八倍上界。**时间部分的全局估计仍是独立前提。** 这个合并接口中的 `Kc`、`time` 仍是等待绑定到实际模块缺陷的非负参数；它不是整个原图物理缺陷的无条件八倍定理。局部三项平方不等式已完成，尚需对真实时间组件逐项分配缺陷并证明全局求和没有重复计费。

实际 H/V pair sets 的一般打包使用 `PartialMatching S S`；不能直接把它的 defect 当作物理缺陷，否则会把非 master 算成未匹配位置。新水平连接已改用准确的 master／horizontal 域；终止路径网络已使用精确的非终止 master missing 条件。时间部分的全局连接同样须保留这些精确域。

## 6. 验证记录

统一源码冻结后的构建、公理依赖、源文件哈希、固定依赖版本和源码策略检查均已通过。结果由本轮 `check-phase-evidence.py` 从实际日志和源码重新核对。

| 检查项 | 实际结果 |
| --- | --- |
| 本轮新增 Lean 模块 | 27 个，5,856 行源码 |
| 本轮新增 theorem 声明 | 356 条 |
| 本轮新增全部公开声明 | 519 项 |
| 三均匀累计 | 218 个模块、2,155 条 theorem、2,748 项公开声明 |
| 升阶部分累计 | 53 个模块、370 条 theorem、447 项公开声明 |
| 统一构建 | 3,664 jobs，退出码 0 |
| 全部公共声明公理审计 | 2,748 + 447 = 3,195 项，逐项恰好覆盖一次，全部通过 |
| 新增模块警告 | 0；构建重放 85 条原有警告 |
| 源码策略扫描 | 704 个 Lean 源文件；仅原有 3 个 Challenge 陈述占位 |
| 原证明保存 | 191 个旧三均匀模块、53 个升阶模块逐字节不变 |
| 工具链和依赖 | 固定 Lean 与 9 个依赖版本全部一致，依赖受跟踪源码干净 |

这里的 356 是新增 Lean theorem 声明数，其中部分路径和 grounded-graph 基础证明由旧代码以窄 imports 复用；它不表示 356 项彼此独立的新数学结果。验证 JSON 保留了每项声明的名称、模块、源码哈希及完整保留性清单。

新增模块全部进入 `TuranUniversality.StructuralThree` 汇总入口；全部新增公开声明进入 `V5ThreeAxioms.lean` 的实际 `#print axioms` 审计。固定版本为 Lean `4.35.0-rc2` 和 Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`。构建 job 数包括固定版本缓存重放，不等同于本轮新编译文件数。

基线的 191 个 StructuralThree 模块、53 个 StructuralSuspension 模块、原 V4 入口与比较文件、工具链及依赖锁定文件均作逐字节核对。允许的基础公理仍只有 `propext`、`Classical.choice`、`Quot.sound`。`Challenge.lean` 原有三处陈述比较占位保留，证明源码不新增占位。

本轮检查是在当前源码上进行的 Lean 构建、公理依赖和源码策略核验；没有重新运行 Palomar 远端评审或完整 NanoDa 导出重放。正式 V4 注册记录仍对应原提交，不能把它当成本轮新 V5 结论的远端认证。

## 7. 下一步应该集中在哪里

1. **完成全局时间能量账。** 把真实时间组件分类、缺失关联和各平方项一一对上，补齐上面的 $6$ 倍控制，并把有效能量阈值接到实际正增益。这一项直接复用本轮已经完成的 forward gate 和终止路径。
2. **补齐完整机器规则与计算圆柱。** 接入具体机器状态、刚性根码、转换表、前缀和交换方块；从路径扩大到完整、正确、具有所需唯一性的计算结构，并建立停机等价。
3. **完成最后的极值与稳定性结论。** 识别真实模型上确界为原稿数值，完成两相极值空间、极限对象和原顶点集编辑稳定性，并连接完整编译的编码及有效性要求。

这些是相互连接的实质证明任务。当前已经有具体局部禁图、真实结构提取和定量有限终止；尚不能据此宣称加强版 Theorem 1.3 全部完成。

## 8. 复现与接续

本轮验证脚本和完整记录在 `docs/verification/v5-physical-grammar-phase-2026-12-10/`。在固定环境取得依赖后，可复现：

```sh
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
lake env lean V5ThreeAxioms.lean
lake env lean V5StructuralAxioms.lean
python3 scripts/check-lean-sources.py
```

交付包括完整源码 ZIP、保留历史的 Git bundle、从基线产生的 patch、本报告及机器核验和哈希清单。ZIP 不打包可重新获取的工具链、Mathlib 或构建缓存。Git 修改已在本地提交；未推送到远端仓库。
