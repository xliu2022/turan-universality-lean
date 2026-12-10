# V5 时间能量比较：数学范围审查

日期：2026-12-10（北京时间）。本轮基线为 1cb677a87cb4806f36169f5bf32f9e971f281f2d。原稿为 [turan_universality_V5.tex](../source/turan_universality_V5.tex)，SHA-256 为 9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291。

本报告审查实际源码中的对象、前提和证明，区分原稿的完整具名缺陷与供有限终止论证使用的有效网络能量。正式构建、全声明公理检查和旧版本保存，以本轮 [verification 目录](verification/v5-time-energy-phase-2026-12-10) 的最终记录为准。

## 1. 这次解决的数学问题

上一轮已经从实际有限禁图目录提取了 H/V 箭头、四点相位和有限终止路径，但完整时间缺陷比较仍是显式输入。本轮直接处理这个缺口：把真实 Kc、两类 time incidences 和非终止 Jc 做成精确类型域上的匹配，构造真实时间星，再把所有完整与不完整时间组件的能量统一计入六倍估计。

核心区别在于，这次控制的不只是完整箭头上的 $(2x_c-x_d)^2$，还包括所有应有却缺少的源、目标 incidence 的平方。若只估计完整箭头，未连接的非终止 master 就可能逃过能量账，无法据此使用 forward gate。

本轮不加入机器转移表、交换方块或输入前缀规则，也不把一个 terminal 状态路径等同于论文的合法停机计算圆柱。刚性根码、数值 $F_\beta(\ell_\beta)$、完整极值分类和稳定性仍须另行完成。Theorem 1.4 继续排除。

## 2. 实际匹配的域没有混入无关顶点

[StructuralTimeExtraction.lean](../TuranUniversality/StructuralThree/StructuralTimeExtraction.lean) 以真实局部根标记禁图避免性和 covered support 为输入。所有顶点域都是对同一个有限 support $S$ 按实际 singleton candidate 读取作出的过滤：

| 实际对象 | 源域 | 目标域 |
| --- | --- | --- |
| jcNonterminal | 非终止 master | 非终止 horizontal port |
| kcMatching | 非终止 master | output port |
| timeHMatching | 非初始 master | 非终止 horizontal port |
| timeBMatching | 非初始 master | output port |
| typedVertical | 非终止 master | 非初始 master |

每个 pair membership 都与原图实际 root-block incidence 的 typed 证书双向等价。匹配的左右唯一性来自前一轮已经生成的十组容量禁图；没有额外输入一个假定存在的 matching。

非终止限制是一个需要证明的步骤。jc_domain_compat 用实际 copy-error 避免性证明 Jc 的两端状态相同，因此源是非终止 master 当且仅当其 horizontal port 也是非终止类型。限制到这些类型时只会整条删除匹配组件，不会保留一个端点却删除其既有 partner。jcNonterminal_defect_le 据此得到

\[
D_{J_c^{\rm nt}}\le D_{J_c}
\]

对任意实权重成立，包含两端所有 missing-incidence sums。终止 master 的 Jc 平方被省略后仍是非负项；其 Kc-block 无关 baseline incidence 不会被误读成 typed Kc。

这里的 covered support 仍是明确的结构前提。既有正支持压缩和 reduced 桥梁可提供它，但本轮没有断言任意未作这些处理的三图在全载体上都满足守卫条件。

## 3. 两条部分路线合并，交集才是完整时间箭头

令

\[
\begin{aligned}
R_H&=\{(c,d):\exists h,\ J_c^{\rm nt}(c,h)\land T_H(d,h)\},\\
R_B&=\{(c,d):\exists b,\ K_c(c,b)\land T_B(d,b)\}.
\end{aligned}
\]

Lean 的 PartialMatching.compose 直接按共同的实际 port 定义这一关系。mem_horizontalRoute、mem_outputRoute 证明它们恰是此前定义的两类真实 route。

正向 coherence 证明同一个 source 的两条 route 必有同一个 target；反向 coherence 证明同一个 target 的两条 route 必有同一个 source。因此 $R=R_H\cup R_B$ 是一个真实 partial matching。routeUnionMatching 的 pair set 就是这个字面 union，其单射性不是另外提供的假设。

完整时间箭头为 $V=R_H\cap R_B$。mem_typedVertical 将这一交集精确识别为 Jc、Kc、TH、TB 四条关联全部存在的证书；vertical_pairs_eq 证明它与前一轮 StructuralLocalCompiler.verticalMatching 的 pair set 完全相同。精细化后的源、目标域只修正缺陷应在哪些顶点收费，并不改变实际箭头。

一般的 PartialMatching S S 与精细化匹配即使具有同一个 pair set，其 missing-incidence defect 也未必相同。本轮明确使用上述两个 master 域，未把 ports、payload 或 ambiguous vertices 算作未匹配 master。

## 4. 时间星是实际构造，缺陷精确含单叶与孤立叶

[TwoLeafTimeStars.lean](../TuranUniversality/StructuralThree/TwoLeafTimeStars.lean) 从两条实际匹配 TH、TB 构造旧 StarForest 对象：

- 每个实际 center 对应一个组件，叶集合是它的 H-leaf 与 B-leaf。
- 没有 time partner 的 H-leaf 或 B-leaf 分别成为独立的孤立叶组件。
- 空域无需补一个默认顶点；孤立 center 保留为无叶组件。

实际 center 域、H-leaf 域和 B-leaf 域的必要不交性，由物理类型的不相交构造与唯一 candidate 读取得到。leaf_card_le_two 证明每个组件至多两叶。toStarForest_recorded 与具体实例 actual_star_recorded 证明 recorded incidences 恰为 TH/TB 的 union，没有新增或遗漏。

对任意实权重，actual_star_defect 给出精确恒等式

\[
\begin{aligned}
D_{\rm time}
={}&\sum_{d\in T}
 \bigl(x_d-\widehat h_d-\widehat b_d\bigr)^2\\
&+\sum_{h\in H\setminus T_H^{\rm right}}x_h^2
 +\sum_{b\in B\setminus T_B^{\rm right}}x_b^2.
\end{aligned}
\]

其中 $\widehat h_d$、$\widehat b_d$ 是实际 matched leaf 的质量；缺少该类叶时为零。它们由 reverse.liftWeight 定义，不是任意选择的辅助数。

这与旧 StarForest.defect 的组件平方和完全相等。因此完整星使用 $(d-h-b)^2$；单叶星使用 $(d-h)^2$ 或 $(d-b)^2$；孤立 center、孤立叶各有自己的质量平方。相等关系无需权重非负，也不要求 ambient Data 有限；参与系统的三个实际域为有限集。

## 5. 六倍比较是完整全局计费，不再是局部三平方估计

[GainMatchingDefect.lean](../TuranUniversality/StructuralThree/GainMatchingDefect.lean) 定义

\[
D_V^{(2)}
=\sum_{(c,d)\in V}(2x_c-x_d)^2
 +\sum_{c\in S_{\rm nt}\setminus V^{\rm left}}x_c^2
 +\sum_{d\in T_{\rm ni}\setminus V^{\rm right}}x_d^2.
\]

源的 missing-incidence 项为 $x_c^2$，没有误写成 $4x_c^2$。同一物理 master 同时担任 source 与 target 时，两种具名角色分别计费，这与原稿 lem:component-effective-energy 的形式源／目标副本一致。

[VerticalEffectiveEnergy.lean](../TuranUniversality/StructuralThree/VerticalEffectiveEnergy.lean) 的 complete_gainDefect_le_six 已证明

\[
D_V^{(2)}
\le6\bigl(D_{J_c^{\rm nt}}+D_{K_c}+D_{\rm time}\bigr)
\le6\bigl(D_{J_c}+D_{K_c}+D_{\rm time}\bigr).
\]

通用定理的 coherence 输入是一个 pair set 精确等于两条 route union 的 partial matching。本轮实际图实例的 routeUnionMatching 正好提供它，因此在实际图层不需要再次假设 coherence 或能量不等式。

证明通过有限平方和的精确分解完成全局计费：

1. routeCost_eq 把 target 处的 route error 精确转回已连接 time target 的 ports 上的 unit-copy error。
2. route_sourceGround 把缺少整条 route 的 source 质量精确分到原 unit ground 与未连接 time target 的实际 unit port。
3. route_cost_grounding 同时支付 target route cost 和一半 missing-source cost；已连接与未连接的 port 域不交，故不会把同一平方重复使用。
4. inter_sourceGround_le 用已证明的 union matching 保证：一个 source 在两条 route 中都有配对，当且仅当它在交集中有完整配对。
5. inter_gainDefect_le 连同三项残差估计统一控制交集的完整 gain-two defect，最后用线性算术合并到系数六。

这条证明对任意实权重成立，既包含完整组件，也包含一条 route 存在、另一条缺失和两条都缺失的情况。它没有把“每个物理平方至多使用一次”作为未证明的额外前提，也没有把最终六倍能量估计重新命名为一个输入结构。

## 6. 具名缺陷与终止网络能量须区分

[StructuralTimeEnergy.lean](../TuranUniversality/StructuralThree/StructuralTimeEnergy.lean) 将六倍定理实例化为实际 compiled graph 的 vertical_defect_le_six。这里的 timeDefect 通过精确恒等式识别为实际 StarForest.defect；Jc 的非终止限制通过前述已证不等式换回原 Jc。没有剩余的垂直能量输入。

结合上一轮已证的完整水平与 attachment 比较，formalDefect_le_eight 证明

\[
D_H+D_V^{(2)}+D_{A_0}
\le8\bigl(D_{J_c}+D_{R_c}+D_{K_c}+D_{\rm time}+D_J+D_F+D_G\bigr).
\]

这就是本轮的完整具名形式账。共享 Jc 的系数为 $2+6=8$，其余模块系数不超过八。源和目标的缺失项在同一个物理 master 上重叠时仍按具名角色分别收费。

fullNetwork 使用独立 H/V/A0 edge identifiers，因此两个 named edges 即使端点相同也不会被合并。它的 ground set 则是全部缺失角色位置的 union；同一位置的平方可被合并，所以 fullNetwork_energy_le_formal 和 fullNetwork_energy_le_eight 给出上界而非总相等。该完整形式账及完整网络的能量估计允许任意实权重，不要求 ambient Data 有限。

[CausalEnergyComparison.lean](../TuranUniversality/StructuralThree/CausalEnergyComparison.lean) 把实际 H、A0、V 的 pair sets 与旧 ArrowSystem.network 连接。该网络的 unit edges 使用 H 与 A0 的 union，time edges 使用 V；它只 ground 实际要求 outgoing time 却没有该箭头的位置。

所以网络能量一般比完整具名缺陷小。完整水平缺陷含两个 missing-incidence sums，完整 V gain defect 也含 source 与 target 两类 missing-incidence sums；网络则可能合并同一 grounded vertex，并不负责替所有具名角色重复收费。

正确的连接方向是

\[
E_{\rm network}\le D_H+D_{A_0}+D_V^{(2)}.
\]

network_energy_le 明确保留这一方向，没有声称两者总相等。其域条件允许某个非 terminal 位置不在当前 source support 中，但要求该处权重为零。对真实支持上的质量向量，这避免把 support 之外的零质量 master 错误地变成额外能量假设。

具体的 causalNetwork_energy_le_eight 已把此域条件从“$S$ 之外权重为零”推出。这个旧网络接口使用有限 ambient Data，因为它枚举所有需要时间后继的位置。至此同时保留了原稿完整形式账和较小终止网络的上界。

## 7. 实际 time link 的完成是局部 pair-set 比较

[TwoLeafTimeLinks.lean](../TuranUniversality/StructuralThree/TwoLeafTimeLinks.lean) 构造 TH 与 TB 通过共同 center 诱导的 sibling matching。leaf_withinPairs 证明全部同一组件内的二元叶对恰为这个实际 sibling matching 的 unordered pairs。

完成后的 time link 因而精确包含：所有 center-center 对、所有不属于同星 sibling 的 leaf-leaf 对，以及 recorded center-leaf incidences。它使用旧 StarForest.pairs 的真实有限 pair set，并满足精确加权恒等式

\[
\sum_{e\in \mathrm{pairs}}\prod_{v\in e}x_v
=\frac{X^2+(H+B)^2-D_{\rm time}}2.
\]

[StructuralTimeLinks.lean](../TuranUniversality/StructuralThree/StructuralTimeLinks.lean) 对原图实际 time relation 完成这项连接：center-leaf incidences 由提取定义进入 recorded；同星 H/B 叶对由已存在的三位置禁图排除。actual_time_pairs_subset 由这些实际语义推出原 relation pair set 包含于上述完成 link，actual_time_pairs_weight_le 给出非负权重下的上界。rootPairs_weight_le 再约束单个实际 time root 的 link；weighted_rootPairs_le 对指定 time root block 的非负根权重求和，缺陷系数成为该 block 的根质量总和。

这一结论的范围是给定时间模块域内的局部 link 完成及加权比较。它没有证明可以把原三图的所有缺边同时加入并保持所有模块、守卫条件和完整 forbidden family 的避免性，也没有把局部饱和 link 误说成已构造出完整机器的合法超图。

## 8. 真实七模块缺陷与 score 预算的边界

[StructuralPhysicalDefect.lean](../TuranUniversality/StructuralThree/StructuralPhysicalDefect.lean) 定义七项实际 moduleDefect、其总和 totalDefect，以及给定模块系数 $Z_e$ 后的

\[
Q_{\rm match}=\frac12\sum_{e=0}^{6}Z_eD_e.
\]

每个 $D_e$ 都从当前原图实际 matching 或 time-star 对象取值，不再用任意非负参数代替 Kc/time。若 $Z_e\ge2\gamma$，weightedPenalty_ge 证明 $\gamma D\le Q_{\rm match}$。

budget_of_score_bound 接受显式数值前提

\[
\mathrm{score}\le\Phi-Q_{\rm match}+\kappa a^3,\quad
\Phi\le B<\mathrm{score},\quad \kappa\le u,\quad\gamma>0,
\]

从中推出 $D<ua^3/\gamma$。这里的 score、$\Phi$、$B$ 是接口中的实数参数；上述 raw-score 上界、macro cap 和根块系数下界仍须由调用者提供。该引理没有自行证明任意图的真实边多项式已经满足整套宏观上界，也没有完成原稿对 $q,L,m$ 的有效选择或最终最大值的识别。

因此本轮的物理到有效八倍比较可以不再假设；从论文指定 score 正增益到物理预算的完整几何／优化来源仍要分别核对。

## 9. 物理预算已足以推出真实相位和 terminal 路径

[StructuralPositiveGain.lean](../TuranUniversality/StructuralThree/StructuralPositiveGain.lean) 把已经证明的八倍比较接回前一轮实际相位／terminal 定理。对非负有限权重、总质量至多 $v$、支撑包含于 $S$，给定一个真实声明的 payload $p$，只要

\[
D<\frac{u x_p^3}{\gamma},\qquad
u\ge0,\qquad \gamma>128uv,
\]

phase_and_terminal_of_budget 就产生四点相位证书、其中的真实 seed，以及从这个 seed 到真实 terminal master 的有限简单 V 路径。每一步是原图四条 incidence 全部存在的证书，路径长度严格小于 ambient Data 基数，每个路径位置质量大于 $x_p/2$。

payload_pos_of_budget 从非负实际总缺陷和严格预算推出 $x_p>0$，不再把这个正性额外放进主入口。phase_small_of_budget 和 causalNetwork_small_of_budget 则分别推出原先需要单独提供的两个能量阈值；这一步没有再假设物理到有效的六倍或八倍比较。

phase_and_terminal_of_score_bound 将第 8 节的显式 score 条件接入，并同时给出 fullNetwork 的小能量结论。但 payload 的 singleton 声明及其属于所选 support 仍是输入。这一接口未证明任意 score 正增益都已经排除 ambiguous inner position，也没有独立构造原稿的指定机器或完成其宏观定位。

SeedTerminalCertificate 的半质量结论明确针对实际时间路径。它没有宣称全部计算 ports 都已获得 $x_p/4$ 下界，或路径及相位已经组成闭合的 primitive causal cylinder。

## 10. 有限循环行的含义

[FiniteHorizontalCycles.lean](../TuranUniversality/StructuralThree/FiniteHorizontalCycles.lean) 从有限域上的真实 partial matching、可达位置的 outgoing incidence 和正向闭合性构造 successor。匹配右唯一性使 successor 单射，有限性使它成为 permutation；其最小正周期给出经过指定起点的实际 H-cycle。

Cycle 的前一周期内顶点互异，每一步是实际 H pair，周期不超过可达域的基数，进而不超过整个指定 matching 域的基数。incoming_reachable 还从有限 matching 的双向唯一性推出可达域的反向闭合，无需额外假设每个位置已有 predecessor。

cycle_of_small_energy 用真正的 missing-incidence grounds 和 forward gate 推出 outgoing 条件，得到循环行上所有位置质量大于标记起点质量的一半。这说明有限循环结构可以由能量预算推出，而不是先假定有一条完整行。

这里的结论是循环的实际水平关系。它不要求或推出该行满足原稿的机器字表，不给出相邻时间层之间的交换、同步或固定宽度，也不直接证明一整列循环行组成正确的初始到终止 cylinder。

## 11. 尚未因此完成的结论

本轮建立的时间星、route 计费和六倍比较解决了前一轮单独列出的垂直能量缺口。它们依然服务于给定有限状态类型和局部合法目录；状态机本身及其正确性没有由能量不等式自动产生。

仍需另行证明：

1. 论文指定机器、刚性根码和完整 $L_\beta$，包括转换窗口、commutation、输入前缀与全局 cylinder 结构。
2. 实际正增益边多项式的全部宏观定位、系数与参数选择，使所用预算真正来自论文指定构造的 score，而非仅为数值条件。
3. 有限 terminal 路径到正确停机圆柱、primitive 性、唯一性与 halting 等价；以及相应 countable 零缺陷和灭绝结论。
4. 原稿数值 $F_\beta(\ell_\beta)$ 与已形式化模型上确界的识别、极值和极限对象分类、原顶点集的编辑稳定性、编码层 Primrec 要求。

具体的源类型与精确物理缺陷、有限时间能量控制、原稿完整机器语义和最终极值结论是不同证明层级。本轮不把前两个层级的完成写成加强版 Theorem 1.3 全部完成，也不改动已完成的 Theorem 9.1 或恢复已排除的 Theorem 1.4。
