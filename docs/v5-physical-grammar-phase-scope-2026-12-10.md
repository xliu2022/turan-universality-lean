# V5 物理局部语法、实际箭头及四点相位：数学范围审查

日期：2026-12-10（北京时间）。本轮基线为 `1d5f5d31f9af46b53dc4c25e45113b12b1b27065`。核对原稿为 [turan_universality_V5.tex](../source/turan_universality_V5.tex)，SHA-256 为 `9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。

**本轮把一大块先前仍作为输入的局部规则真正写成了有限目录，并从这个目录的避免性推出了计算箭头及相位结构。** 具体包括物理类型、单根权限、普通匹配和时间星容量、状态复制、正反 coherence、相位匹配、相反类型和单 anchor。完整 H/V 证书的单射性、四点相位补全，以及这些具体局部规则到普通有限禁图族的连接，都有相应实际定义和证明。

**这个局部目录尚未包含完整机器的因果、转换、交换方块和输入前缀规则。物理总缺陷到有效总能量的全局 $8D$ 估计、原稿数值 $F$ 的识别和完整加强版 Theorem 1.3 也尚未完成。** Theorem 1.4 继续排除。本文分别说明已经建立的结论和它们的实际前提，不用局部计算替代尚缺的全局步骤。

本报告的数学判断来自下列源码及原稿对应段落。正式统一构建、全部公共声明公理核验、固定基线保存情况，以本轮 [verification 目录](verification/v5-physical-grammar-phase-2026-12-10) 中的最终记录为准；本报告不自行生成或替代这些记录。

## 1. 与原稿对应的范围

| 原稿位置 | 本轮实际对应 | 当前边界 |
| --- | --- | --- |
| `sec:v8-gain-grammar-interface` 的物理类型及七模块 | `StructuralPhysicalTypes`、`StructuralLocalGrammar` | 给定有限 State、初始／终止／seed 谓词；尚未生成论文具体通用机状态表 |
| 匹配、复制、时间容量、两种 coherence、同星叶对排除 | `ComputationalGrammar`、`ComputationalSemantics` | 实际有限局部目录和精确语义；完整窗口规则仍待加入 |
| 完整 H/V 的提取与边界状态 | `ComputationalArrows`、`PhysicalComputationalArrows` | 一般图上的单射性使用完整 guarded support；reduced 正支持自动满足该条件 |
| `eq:v12-phase-template` 的两种四点相位 | `StructuralPhaseRules`、`DecodedPhaseSystem`、`PhaseCompletion` | 由实际局部目录和 marked 分量闭合性推出；不是假定四点模板 |
| `lem:phase-anchor-completion` 的有限版本 | `PhasePathEnergy`、`PhaseEnergy`、`StructuralPhaseCompletion` | 已接到实际根标记禁图避免和真实相位缺陷；未据此声称 countable 全局零缺陷分类完成 |
| `lem:v8-forward-gate-proof` | `EffectiveEnergy`、`ForwardGate` | 对实际有限带边编号网络证明 first-drop、ground 和 doubling-cycle 障碍 |
| 有限时间链到真实 terminal 状态 | `CausalTermination`、`StructuralCausalTermination` | 在有效能量小于阈值时，从真实有限箭头推出 terminal path；尚非论文特定机器的 halting 等价 |
| `lem:phase-derived-anchor` | `MatchingComposition`、`PhaseAttachment` | 实际 attachment matching、至多一条边及包括 missing-incidence 的完整缺陷比较已证 |
| `lem:component-effective-energy` | 完整水平缺陷比较、attachment 比较及条件性总组装；另有垂直局部标量估计 | 完整垂直组件缺陷比较仍是输入，尚无无条件的全局 $D_{\rm eff}+D_{A_0}\le8D$ |
| `prop:v8-finite-gain-grammar` | 具体局部子目录及实际普通图编译 | 尚非命题所含全部机器因果／前缀规则的完整实例化 |

## 2. 类型、模块和实际解码

[StructuralPhysicalTypes.lean](../TuranUniversality/StructuralThree/StructuralPhysicalTypes.lean) 使用不相交的实际类型：每个状态一个 master $C_s$ 和 horizontal port $H_s$，每个非终止状态一个 output $B_s$，以及 payload、phase port 和一个 neutral 类型。输出类型使用非终止状态的子类型，因此不存在终止状态的 $B_s$ 构造。

其类型数精确为

\[
2|\mathrm{State}|+|\{s:\mathrm{terminal}(s)=\mathrm{false}\}|+3.
\]

七个 indexed module 用 `Fin 7` 表示，另有 unindexed block `none`。`some 0,1,2,3` 分别是 $J_c,R_c,K_c,\mathrm{time}$，`some 4,5,6` 分别是相位 $J,F,G$。模块数已由具体有限类型固定。当前 State 及其谓词仍是输入；这里没有把这条公式当作论文具体自动机及全部中性类型已构造的证明。

所有 `declared` 都由原图的实际 candidate 集为单点集定义。所有关系都是指定 root block 内实际单根边的并。`ComputationalArrows.TypedRelation` 再附加实际声明类型的域条件；因此同侧 baseline 边、其他类型的边、以及 ambiguous 顶点均不会被当作计算箭头。

这里特别区分 $J_c$ 的全部 master 域与 $K_c$ 的非终止 master 域。`Schema.kSources` 在物理实例中精确等于 `nonterminalMasters`；K 的两个方向容量、copyK、`UnitK` 及 coherence 中承担 K-source 的角色都使用这个域。`unitK_state_eq` 的原始边接口明确要求源状态非终止，`terminal_not_unitK` 则无须自由性前提就排除终止 master 的 typed Kc 角色。这保证 Kc-block 中终止 master 与 B-port 之间允许存在的无关 baseline incidence 不会被误读为 Kc 或错误 coherence 见证。

[ElementaryTypeRules.lean](../TuranUniversality/StructuralThree/ElementaryTypeRules.lean) 枚举每个不允许的有序类型对和 block，把一个实际单根 incidence 本身作为两位置正见证。`StructuralLocalGrammar.Allowed` 保留不同类型之间的 baseline 权限，并只允许选定模块域内的同类型对；后续匹配和时间规则管理其各自解码域内的关系。这个权限条件已通过 `allowed_of_free` 接回实际图，而不是另行赋予一个未经验证的类型关系。

## 3. 计算局部目录已具体生成，识别条件没有遗漏

[ComputationalGrammar.lean](../TuranUniversality/StructuralThree/ComputationalGrammar.lean) 的 `catalogue` 包括以下真实有限见证。

- $J_c,R_c,K_c$ 各两个方向的 fork 容量，共六组。
- 时间星中心对非终止 H-port、B-port 各至多一个，以及两种 leaf 各至多一个中心，共四组。
- $J_c,K_c$ 各自域内所有不允许的复制类型对。
- 同一个 source 的两个 unit-attached leaves 具有不同中心的五位置正向 coherence 错误。
- 同一个中心的两个 leaves 具有不同 unit sources 的五位置反向 coherence 错误。
- 同一中心的一对 H/B leaves 之间出现 time incidence 的三位置错误。

fork 明确写出两个竞争 neighbors 的不等式；coherence 明确写出两个应相等却不同的 centers 或 sources 的不等式。除这些明确不等式、实际边和声明类型限制外，逻辑角色允许重合。`expand` 实际枚举全部兼容识别，因此 source master 与 target master 恰好相同等情形不会因为原模式的固定位置数而漏掉。

所有模式只用实际声明、关系和不等式原子，没有 candidate-membership 原子或缺边测试。已证明每个展开见证最多五个 data positions、十个 atoms；目录大小满足

\[
|\mathrm{catalogue}(S)|
\le18750\bigl(11|Kind|^3+2|Kind|^2+2|Kind|^5\bigr).
\]

[ComputationalSemantics.lean](../TuranUniversality/StructuralThree/ComputationalSemantics.lean) 的 `free_catalogue_iff` 给出该实际目录避免与六组明确语义 `Laws` 的双向等价。容量和 coherence 在任意原图上的陈述保留了完整 core 的 pair guards。复制错误只有一条实际关系，其两位置已被这条边 guarded；同星叶对错误具有三条实际关系，已经给足三对 guards，所以这两种语义不再需要额外 guard 前提。

## 4. H/V 单射性及具体状态正确性来自禁图避免

[ComputationalArrows.lean](../TuranUniversality/StructuralThree/ComputationalArrows.lean) 的 H 使用同一实际 port 上的 $J_c;R_c$ 两边证书。V 明确要求

\[
J_c(c,h),\quad K_c(c,b),\quad
\mathrm{time}(d,h),\quad\mathrm{time}(d,b)
\]

四边全部存在，且全部 masters 和 ports 都在选定 support 中。没有用缺失的另一个 leaf 补出一个时间箭头。

在 `Covered G A` 的有限 support 上，十组实际容量推出 H 和 V 各自的左、右唯一性。`horizontalMatching` 与 `verticalMatching` 的实际 pair sets 精确等价于上述完整证书；没有把“存在一个 partial matching”作为输入后再重命名为箭头。

正向 coherence 进一步证明：同一个 source 的 H-route 和 B-route 即使分别给出目标，它们的目标也相同；反向 coherence 给出同一中心两条 route 的源相同。因此“两条 route 分别存在”可推出“存在完整 V”，该拼接在两个方向都有明确证明。

`Covered` 不是对所有一般图的无条件断言。`complete_arrows_unique_of_reduced` 使用真实外层图的 `Reduced` 性质与 support 上的正权重，从 root-shadow 覆盖获得它。处于任意不被完整 guarded 的 ambient configuration 中的关系，不能直接套用这里的全域单射结论。

[PhysicalComputationalArrows.lean](../TuranUniversality/StructuralThree/PhysicalComputationalArrows.lean) 对具体 `schema` 证明 $J_c,K_c$ 的实际状态相等。`horizontal_iff_state_certificate`、`vertical_iff_state_certificate` 给出完整状态标记证书；后者中的 master、H-copy、B-copy 共用同一个非终止状态，目标 master 属于非初始状态。由此得到终止 master 无完整 V 后继、初始 master 无完整 V 前驱；终止 H-port 仍保留 $J_c,R_c$ 角色，不能成为 time leaf。

这些结果并不自动给出 H/V 的交换、局部更新表、整行同步、初始输入前缀或正确的 halting history。这些需要尚未加入的因果规则。

## 5. 相位相反类型、唯一 anchor 与四点结构均接到实际图

[StructuralPhaseRules.lean](../TuranUniversality/StructuralThree/StructuralPhaseRules.lean) 的相位目录由 $J,F,G$ 三个双向匹配目录、相反类型目录和单 anchor 组成。相反类型原始模式是 $pJbFc$ 的三逻辑位置路径；这里没有无意要求 $p\ne c$。兼容识别枚举因此包含两端相同的两位置见证，实际禁止 common $J,F$ edge。

单 anchor 使用原稿四位置的严格 guarded 见证。结合已经生成的 matching capacities，[DecodedPhaseSystem.lean](../TuranUniversality/StructuralThree/DecodedPhaseSystem.lean) 从实际目录避免提取 `PhaseRelations.System`，其 matchings、opposition 和 anchor 均由真实 block incidences 证明。`System` 的抽象定义本身并不含“四个顶点”或“已经闭合”。

[PhaseCompletion.lean](../TuranUniversality/StructuralThree/PhaseCompletion.lean) 对含 payload $p$ 的闭合分量证明存在四个互异实际位置 $p,c,b_0,b_1$，并且整个分量恰好是这四点。其 $J,F$ 配对为

\[
J=\{pb_0,cb_1\},\qquad F=\{pb_1,cb_0\}.
\]

第三个 matching 在**这个四点分量上**恰有两种选择：与 J 相同或与 F 相同。结论不要求整个 ambient graph 的所有 G-pairs 同时采取同一种选择，也不在这里分类其他分量。

## 6. 相位小缺陷确实迫使闭合，不再把闭合作为输入

[PhaseEnergy.lean](../TuranUniversality/StructuralThree/PhaseEnergy.lean) 把每个真实 $J,F,G$ matching 的 present error 和 missing-incidence ground 构成有限 grounded graph。实际平方和满足

\[
E_{\rm ground}\le D_J+D_F+D_G=D_{\rm phase}.
\]

同一 unordered pair 若在多个模块中出现，grounded simple graph 可以合并它，但原 matching defects 保留所有各自平方。因此该处使用的是不增加能量的不等式，而没有把多个模块误算成一个平方的等式。

`open_grounded_bound` 给出开分量的实际障碍

\[
x_p^3\le4\Bigl(\sum_d x_d\Bigr)D_{\rm phase}.
\]

于是对非负有限权重、$x_p=a>0$、总质量至多 $v$，若

\[
D_{\rm phase}<\frac{a^3}{8v},
\]

则 `closed_of_small_defect` 证明所有该分量需要的 $J,F,G$ incidence 都存在；`completion_of_small_defect` 再推出实际四点相位和每点权重严格大于 $a/2$。闭合、四点结构及半质量下界均不是该定理输入。

[StructuralPhaseCompletion.lean](../TuranUniversality/StructuralThree/StructuralPhaseCompletion.lean) 把这条结论接到完整根标记目录的避免性：`of_small_defect` 输出原三图中实际候选单点声明、实际 seed 状态、实际 root-block edges、完整分量集合及半质量下界。`of_zero_defect` 进一步证明四点权重全等于 payload 权重。正支持上的 guards 由 `covered_of_reduced` 从真实外层 reduced 性质获得。

这里的小缺陷是**实际抽取相位系统的** $D_{\rm phase}$。本轮没有把任意尚未识别的标量直接称作这个实际缺陷。上述定量接口及回读完整根标记图的零缺陷接口使用有限 Data；另有下一段的更一般相位系统零缺陷结论。

[PhaseZeroEnergy.lean](../TuranUniversality/StructuralThree/PhaseZeroEnergy.lean) 去掉 ambient Data 的 `Fintype` 和权重非负假设，从相位总缺陷为零证明每个非零相位分量必闭合并连接到 payload。单 anchor 进而保证整个相位域中的非零支持都落在同一个完成的四点集合上，四点等权，集合之外的相位域顶点全为零，且相位域总质量为 $4x_p$。它没有限制 ambient Data 必须有限，但 `System.X`、`System.Y` 仍是有限集。因此不能将其解释为已经构造了任意无限相位域的 countable presentation 或完成全部物理计算分量的分类。

[PhaseTemplates.lean](../TuranUniversality/StructuralThree/PhaseTemplates.lean) 还在 `Fin 4` 上真正构造了两套不同的 matching system，并给出每点权重 $1/4$ 的正概率零缺陷实例。两相的实际 root-weighted 缺陷分别为

\[
\frac{(Z_J+Z_G)d_J+Z_Fd_F}{2},\qquad
\frac{Z_Jd_J+(Z_F+Z_G)d_F}{2}.
\]

交换两个 phase-port 权重并同时交换 $Z_J,Z_F$，`weightedDefect_swap` 证明两相缺陷精确对应；payload、seed 及各部分总质量保持。该结果是实际四点系统及其多项式恒等式，不是论文全图最优权重、全局相位极值空间或完整数值公式 $F$ 的证明。

## 7. Forward gate、水平与 attachment 的完整能量比较已证

[EffectiveEnergy.lean](../TuranUniversality/StructuralThree/EffectiveEnergy.lean) 的网络保存独立 edge identifiers。不同 named incidences 即使端点相同，也可分别计入平方和。unit edge 允许双向遍历，doubling edge 仅允许正向遍历；grounded vertices 的质量平方直接计入能量。

[ForwardGate.lean](../TuranUniversality/StructuralThree/ForwardGate.lean) 内部提取真实简单路径、证明所选 edge IDs 不重复，并利用有限总质量控制路径长度。对起点质量 $a>0$、$0<c<1$，首次可达质量不超过 $ca$ 时证明

\[
c(1-c)^2a^3\le vE.
\]

因此 $E<a^3/(8v)$ 保证所有可达权重超过 $a/2$、没有可达 ground，以及没有可达且含 doubling edge 的有向圈。圈的证明也保留 edge IDs，明确不重复使用一项平方。这对应原稿 `lem:v8-forward-gate-proof` 的有限网络内容。

[MatchingComposition.lean](../TuranUniversality/StructuralThree/MatchingComposition.lean) 构造真实公共中间点上的 matching composition，并对任意实权重证明 `compose_defect_le`。其左侧不是只有 present-arrow errors，而是完整 matching defect，包括全部 unmatched source 和 target 平方。

[PhaseAttachment.lean](../TuranUniversality/StructuralThree/PhaseAttachment.lean) 据此定义实际 $A_0$：从 payload 的 J incidence 和 seed 的 F incidence 在共同 port 处复合。`activePorts` 与相反类型规则保证限制到这些域时不会凭空制造 missing incidence。已证明

\[
D_{A_0}\le2(D_J+D_F),\qquad |A_0|\le1,
\]

包括所有未匹配 payload 和 seed 的平方。若存在完成的相位四点分量，attachment 的整个 pair set 精确等于其 payload–seed 单边；它并未增添第八个物理 root block。

[HorizontalEffectiveEnergy.lean](../TuranUniversality/StructuralThree/HorizontalEffectiveEnergy.lean) 将实际 $J_c;R_c$ 复合作为水平 matching，对任意实权重证明完整比较

\[
D_H\le2(D_{J_c}+D_{R_c}).
\]

这里同样包含两个 missing-incidence sums。`horizontal_network_energy_le` 和 `attachment_network_energy_le` 再把完整 matching defects 控制的能量接到实际网络。网络合并时 edge IDs 继续分别标记；重复 grounded vertex 的平方只计一次，因此 `append_energy` 明确扣去 grounded-set 交集的平方和，进而得到不增于两能量之和的比较。

[StructuralHorizontalEnergy.lean](../TuranUniversality/StructuralThree/StructuralHorizontalEnergy.lean) 已进一步把该估计接回实际编译图：从真实目录避免及 covered support 提取 typed Jc、Rc，证明其复合的 pair set 与现有完整 H 证书的 pair set 精确相等，并直接得出 `horizontal_defect_le`。此处能量使用 `typedHorizontal` 的真实 master 域，保留每个未匹配 master 的平方；不会把同一 support 中的 ports 或 payload 当作缺少水平 incidence 的 master。相同 pair set 本身不足以保证不同 endpoint domains 的缺陷相同，因此这一步的域细化是实际证明的一部分。

垂直部分当前已证以下局部算术：

\[
(2c-d)^2\le3((c-h)^2+(c-b)^2+(h+b-d)^2),
\]

以及从 $c^2\le2U,(d-c)^2\le3W$ 推出 $c^2+d^2\le6(U+W)$。这些对任意实数的估计已验证，但尚不包含所有实际垂直物理组件的分区，也不证明每个相关物理 error square 在垂直全局求和时只被使用一次。

`assembled_energy_le_eight` 已把实际水平及 attachment 两部分和一个有效垂直网络组装起来，证明只要另有

\[
E_V\le6(D_{J_c}+D_{K_c}+D_{\rm time}),
\]

就有组装总能量不超过七个实际物理模块缺陷总和的八倍；共享 $J_c$ 的系数为 $2+6=8$，phase attachment 使用 disjoint 的 J/F 模块。**完整垂直比较仍是该定理的显式输入**，故本轮尚没有对任意真实局部合法物理图无条件推出整个 $D_{\rm eff}+D_{A_0}\le8D$ 链条。

组装接口中的 Kc 和 time 仍是非负实参数；将它们识别为真实物理模块的完整缺陷、并证明所需的垂直不等式，是尚缺的垂直步骤。它没有把一个任意非负参数默认为已经从三图提取的缺陷。

同样，`positive_gain_budget` 明确把 `hphysical : E ≤ 8 * D` 作为输入。它证明有了这个全局比较以后的数值推论，不能用它消去尚未证明的垂直估计。

## 8. 有限时间链的 terminal 路径与论文 halting 等价分开处理

[CausalTermination.lean](../TuranUniversality/StructuralThree/CausalTermination.lean) 从实际有限水平、垂直 pair sets 和 `terminal : V → Bool` 定义 `ArrowSystem`；H 与 V 的 edge IDs 即使端点相同也分开。`missingTime` 精确枚举非终止且缺少 outgoing V 的位置。

在实际网络能量低于 forward-gate 阈值时，`outgoing_of_reachable` 证明可达非终止位置必有 outgoing V。`exists_terminal_of_reachable` 用有限性和已证明的 doubling-cycle 排除，推出沿实际 V 可达一个 terminal；`exists_terminal_path` 给出长度小于载体基数的实际简单时间路径，并保留全部路径位置的半质量下界。没有把时间终止性预先放进假设。

[StructuralCausalTermination.lean](../TuranUniversality/StructuralThree/StructuralCausalTermination.lean) 进一步从当前真实编译三图抽取网络。水平边来自完整 H 证书及派生 payload–seed attachment；垂直边来自完整四边 V 证书。`timeExempt_declared`、`timeExempt_false_iff` 证明只对实际声明的非终止 master 要求 outgoing time incidence；payload、phase ports、其他类型及 ambiguous 顶点不会被错误地视为缺失时间后继的 master。

`terminal_path_of_reachable` 保证终点是一个**真实声明的 terminal master state**，不是仅仅被标成 exempt 的非 master；路径每一步都回读为原图的完整 V 证书。`phase_and_terminal_of_small_defect` 从实际 payload 出发，用小相位缺陷取得四点分量和真实 seed，再沿真实 attachment 使 seed 从 payload 可达，最后给出 seed 到真实终止状态的简单时间路径和半质量下界。

这里仍明确保留两个定量前提：相位系统的实际缺陷小于阈值，以及抽取有效网络的实际能量小于阈值。`exists_terminal_of_positive_gain` 也保留物理到有效总能量比较。该结果既未构造原稿特定通用机，也没有证明行长 $W=|\beta|+2+T$、R1/R2、初始到终止的完整 cylinder 或“存在此路径当且仅当输入 halts”。这些需要机器状态表、完整因果规则和全局垂直能量连接一起补齐。

## 9. 严格模式编译保证原目录的意义不被第二次识别改变

[RootedStrictComplete.lean](../TuranUniversality/StructuralThree/RootedStrictComplete.lean) 解决整合时实际需要的一点：局部目录已经用严格 `CoreGuarded` 解释，完整 compiler 又会枚举逻辑位置识别。直接再次识别一个没有显式 leaf inequality 的严格 matching fork，会改变原规则含义。

本轮先对每个现有严格模式加入全部不同位置的不等式，即 `separated L = L.image separateAll`，再送入完整 compiler。`free_expanded_separated_iff` 证明

\[
\operatorname{Free}(\operatorname{expand}(\operatorname{separated}L))
\iff\operatorname{Free}(L).
\]

因此相位 fork 保持原来的三个不同数据点语义；已经在 computational catalogue 中合法完成的位置识别也保留其展开后模式的原意义。该适配没有通过额外禁止合法单边来换取 matching 性质。

`model_iff` 精确识别完整根标记禁止图族与原严格列表的实际模型，包含代码合法性、内层 hom-free 和端点守卫。这里的“完整 compiler”指附齐这些结构条件，不表示尚缺的机器因果列表已经凭空加入。

## 10. 具体局部规则已接到实际普通有限禁图族及密度

[StructuralLocalCompiler.lean](../TuranUniversality/StructuralThree/StructuralLocalCompiler.lean) 不再要求调用者提交这块局部逻辑列表，而直接使用由有限状态谓词生成的 `StructuralLocalGrammar.family`。根码族 $E$、root-block 分配、内层三图 $P$ 仍是输入。

设 $q=|\mathrm{Roots}|$，输入内层图有 $n$ 个顶点。全局局部模式界是五个 data positions、十个 atoms；显式分离最多把 atom 界增到 $10+5^2=35$。完整根标记源的阶数因而满足

\[
w=q+\max\{n,75\},\qquad75=5+2\cdot35.
\]

再使用上一轮已证的真实 root elimination 和 canonical 闭包，得到实际普通有限族，阶数界为

\[
N=w\sum_{j=0}^{q}(qw)^j,\qquad M=N+\binom N2.
\]

`density_eq` 证明这个**局部**普通输出族的密度是其实际完整局部模型边多项式上确界的六倍。边多项式为 $\sum_e\prod_{v\in e}x_v$，未预乘 $3!$，所以因子六与前一轮约定一致。加权值集合保留插入零的退化输入约定；不另外假设每个任意输入都存在正概率合法模型。

四点相位补全的直接输入是实际 `rootedFamily` 自由图及其真实 root/data 呈现。不能因此说每个一般普通输出-free 图已经在原顶点上具有这个标签结构；一般普通自由图进入合法呈现、正支持压缩和正规归约，使用的是前一轮已经建立的相应桥梁。

常数 75 只覆盖本轮局部容量、复制、coherence、phase 与 permissions。未来加入依赖输入长度的 causal/prefix 模式以后，必须重新给出相应的统一阶数界，不能直接沿用此处 75 作为完整 $L_\beta$ 的上界。

## 11. 当前可以划掉的缺口与仍需完成的工作

本轮已经可以划掉“只有抽象匹配／相位系统、没有证明它们从实际有限禁止模式出现”这一块缺口，也可以划掉“只假定 phase 分量闭合，然后列出两相模板”的缺口。现在有完整的具体局部目录、实际图语义、完整箭头、相位缺陷阈值和四点原图证书，以及这块局部目录的普通有限禁图编译。

接下来仍须完成以下相互连接的部分。

1. 构造论文具体的刚性根码及完整机器 $L_\beta$，把 causal windows、转换、commutation 和输入前缀展开到当前物理箭头。
2. 完成真实垂直物理组件的划分和缺陷计数，补出完整垂直缺陷比较；与已证的水平、attachment 比较及组装定理合并，得到无条件的全局 $D_{\rm eff}+D_{A_0}\le8D$，把有效 forward gate 的能量前提接到真实模型的正增益。
3. 将有效有限 terminal 路径扩展为论文所需的完整计算 cylinder、halting 等价、primitive 性及唯一性，包括相关 countable／零缺陷与渐近结论。
4. 证明实际模型上确界等于原稿数值 $F$，并完成完整极值相位分类、极限对象识别和原顶点集上的编辑稳定性。

可计算有限目录、显式有限阶数界和已验证的有限图密度转移，都不自动提供从自然数编码输入到最终输出族的 `Primrec` 定理，也不表示已经枚举出论文某个具体输入的全部巨大禁图。本轮不作这两种声明，不改变已完成 Theorem 9.1 的证明，也不包含已明确排除的 Theorem 1.4。
