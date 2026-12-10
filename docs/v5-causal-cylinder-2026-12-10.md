# 加强版 Theorem 1.3：真实评分、有限计算圆柱与精确升阶

日期：2026-12-10。接续基线：`1cb677a87cb4806f36169f5bf32f9e971f281f2d`。

## 结论与范围

**加强版 Theorem 1.3 尚未完整形式化。** 本检查点补齐了三均匀证明中的一条实际推导链：对满足明确归一化及数值条件的有限原图，从其真实边多项式超过宏观上界，推出真实七项缺陷预算、真实相位组件以及嵌入该图的等宽计算圆柱；圆柱满足编译进同一个禁图族的全部给定有限窗口表。与此同时，完整三均匀语义结论到所有 `r ≥ 3` 的升阶接口已完成。

该结论没有把“已经有圆柱”“交换律成立”“窗口已经合法”或“有效网络能量足够小”留作该条推导链的额外输入。但是，完整论文所指定的机器与同步器、三均匀极值分类和编辑稳定性等仍未闭合。最终验收目标是 `Registry.structuralV5Statement`；本项目当前没有一个证明该命题的定理。

本轮恢复了旧工作目录中尚未交付的 12 个时间能量模块，并补正其中三个 doc-comment/`omit` 的位置，随后实际编译。恢复代码与本轮新代码均纳入统一验证。旧 V4 的 Theorems 1.1–1.3 与原有 V5 证明模块保留；Theorem 1.4 继续排除。

## 1. 原图的七项缺陷与真实分数

令 `D_e` 为三个计算匹配、一个时间星以及三个相位匹配的实际缺陷，`Z_e` 为对应根块总质量。新证明直接从原图的四类边出发，得到

\[
 p_H(z,x)\leq \Phi_E(z,y)-\frac12\sum_{e=1}^7 Z_eD_e(x)+I_H(x).
\]

这里 `y` 是原图上每种已声明类型的总质量，`I_H` 是原图自身所有无根三元边的加权和。六个 matching core 和一个 time-star core 的精确权重逐项扣除 `D_e/2`，包括缺失关联的平方项。它们使用实际提取的边关系；证明只需原图边包含于相应 completed link，未假设给所有根同时补边后仍保持禁图避免性。

主要入口：

- `MatchingCoreLinks.core_weight`：两侧匹配 core 的精确权重。
- `StructuralModuleCores.core_weight` / `actual_pair_mem_core`：七个实际模块的统一精确权重与原图边包含。
- `ActualModuleLinkBounds.dataLink_weight_le`：原图每个单根 link 的上界。
- `ActualDeclaredScore.decomposition_bound_of_sum`：原图四类边的分解上界。
- `StructuralActualScore.edgePolynomial_le`：上述完整原图估计。
- `StructuralActualScore.macro_eq_phi`：匹配补码实例与既有宏观多项式完全一致。

这一步适用于整个有限数据载体均 singleton declared，且整个载体两两 root-shadow covered 的情形。对正权重 reduced 载体，coverage 可从已证明的 reduction 性质导出。任意普通自由图到这一全声明情形的完整连接仍须补齐，尤其需处理歧义、零权重及受保护内层的接口。

若进一步有

\[
 \Phi_E\leq B,\qquad I_H\leq \kappa a^3,\qquad
 \kappa\leq u,\qquad Z_e\geq 2\gamma,
\]

则 `p_H>B` 推出

\[
 D:=\sum_eD_e<\frac{ua^3}{\gamma}.
\]

这是 `budget_of_positive_score`。宏观上界、内层立方上界及根块质量下界仍是明确输入；本文件不声称已经为论文最终构造无条件证明它们。

## 2. 从实际缺陷到嵌入原图的圆柱

恢复并验证的 `StructuralTimeEnergy.vertical_defect_le_six` 完成实际竖直缺陷的六倍比较；与水平和 attachment 估计相加后，`fullNetwork_energy_le_eight` 将完整具名有效网络能量控制在 `8D` 以内。缺失 source 与 target 关联分别计费，不以只含现有边的能量代替完整缺陷。

若数据总质量不超过 `v` 且 `γ>128uv`，上述实际预算给出小能量门槛。新证明依次获得：

1. 从实际 payload 提取四点相位与 seed，形成实际初始到 terminal 的有限时间路径。
2. 每个可达 master 都有所需关联，且权重大于起始 payload 质量的一半；真实水平及非终止输出端口的质量大于其四分之一。
3. 每行的水平 partial matching 形成真正有限循环。
4. 从实际禁图避免性推出的 H/V 交换律将整行传送到下一行，保持循环长度。
5. 时间上无返回路径排除行重叠；得到单射的有限等宽圆柱，并有
   \[
   (\mathrm{height}+1)\,\mathrm{width}\leq |S|.
   \]

主要入口为 `StructuralBudgetCompletion`、`StructuralCausalCylinder.phase_and_cylinder_of_budget` 及 `StructuralLegalCylinder.phase_and_legal_cylinder_of_budget`。

几何层允许水平周期为一，也允许 height 为零。它没有擅自假定 initial 与 terminal 的状态集合不交；排除零高度的机器运行必须在具体状态表中证明。时间自环则由已证明的能量门槛排除。

## 3. 有限窗口和输入前缀现在确实编译为禁图

交换方块使用 11 个逻辑位置、12 条真实物理关联及两个输出位置的不等式，枚举所有相容的位置重合。其避免性精确给出实际 H/V 交换律。水平两端的 initial/terminal 标志同步也通过有限表编译。

一般 `Window n h v` 使用 `n+h+2v` 个物理位置与至多 `2h+4v` 条物理关联。给定有限允许表，`CausalWindowSemantics.free_family_iff` 证明：避免编译目录恰好等价于每个已有的 guarded 窗口都遵守该表。`StructuralWindowCompiler` 把任意有限窗口列表加入同一个实际 rooted/ordinary forbidden family，并保留完整模型及普通密度等于加权上确界六倍的接口。

`StructuralMachineWindows` 给出半径一更新窗口和实际依赖二进制输入的前缀

\[
 \beta\;\mathtt{\$}\;\mathtt{pad}.
\]

所有长度不超过 `|β|+2` 的截断前缀均列入规则，避免只在完整长前缀存在时才检查错误。真实初始左墙后的现有前缀必须逐位读取上述输入；提前出现的右墙被排除。

`StructuralInputCylinder.initial_input_read` 已进一步把这些规则读到真实圆柱的初始行。给定实际起点是左墙，它证明逐位读取输入；`width_gt_inputWord` 则推出实际行宽严格大于 `|β|+2`。证明利用过短周期必回到左墙，而所读输入串中没有左墙符号，因而排除短循环伪造完整前缀。`transition_trace` 对所有相邻行和循环偏移逐项读出所供半径一状态表。起点的左墙含义及具体转移表仍属于明确的机器数据。

`StructuralLegalCylinder` 在循环坐标上读取规则，涵盖跨越行接缝的窗口、短周期和重叠位置。它证明得到的完整有限行序列确实遵守所供转移表。**所供表与论文指定 universal machine、clock、firing-squad 系统之间的正确性证明仍未完成。**

## 4. 当前最强的三均匀组合入口

`StructuralScoreCylinder.phase_and_legal_cylinder_of_positive_score` 将以上步骤合成：

> 对全声明 covered 原图，假设实际加强禁图族避免性、宏观及内层上界、根块质量下界、质量界和参数分离；若原图自身边多项式超过 `B`，则原图中存在实际相位组件及一个从 initial 到 terminal 的单射等宽有限圆柱，而且圆柱每个已有窗口都遵守编译入该禁图族的给定表。

`phase_and_legal_cylinder_of_reduced_positive_score` 则从 actual reduced 性和所有数据权重严格为正自动获得所需 coverage。

这不是 `p_H>B → WordHalts β`：后者仍需要固定机器表、输入启动与同步器的正确性，以及所得到 terminal 运行与指定停机谓词之间的证明。

## 5. 精确 V5 目标与所有秩的语义升阶

新增 `RegistryStructuralV5Statement` 明确区分：内层 Theorem 1.1 的固定阈值是有理数，外层加强版 Theorem 1.3 的固定阈值允许为一般代数数。外层目标覆盖全部 `r ≥ 3`，包括：

- 输入无关的固定有限 profile、固定比例、固定测试和固定代数阈值。
- 不停机时整个普通极值空间为一个固定 profile，两个测试坐标分别为零，并有原顶点集上的 `o(n^r)` 边编辑稳定性。
- 停机时整个极值空间恰为两个不交非空紧相位，两项测试坐标分别为 `(c,0)` 和 `(0,c)`，每一相同胚于整个内层极值空间。
- 每个固定秩关于输入 `Primrec`，关于秩与输入联合 `Computable₂`。

`StabilityProfileUniqueness` 从真正的原顶点编辑稳定性推出整个普通极值空间为单点；没有反过来把单点性当作稳定性。

`ExactPhaseTransfer` 将两个测试坐标分别传递到实际 suspension，并识别固定比例的编号有限 profile 与真实 profile 映射。`V5SemanticTransfer.familyRankSpecification_suspension` 一次性为实际输出 `outputFamily (F β) s` 证明 `FamilyRankSpecification (s+3)`。新外层阈值为

\[
 \theta_{s+3}=\frac{27(s+3)!}{6(s+3)^{s+3}}\theta_3.
\]

此转移输入明确的三均匀完整基例数据、相应测试条件和阈值范围；它没有制造基例，也没有把集合层输出自动当成代码层的原始递归编译器。

## 6. 下一阶段仍必须完成的工作

1. **指定机器和规范计算圆柱。** 给出实际有限状态表及同步器正确性，将输入前缀、终端运行、规范宽度、唯一历史与 `WordHalts β` 相连。
2. **三均匀数值与全体模型。** 实例化刚性根码与数值参数，闭合普通自由图到全声明 reduced 模型的接口，识别原稿所需精确上确界 `F_β(ℓ_β)`。
3. **完整极值空间与稳定性。** 补齐可数零缺陷结构、极限传递、两相穷尽分类和三均匀原顶点编辑稳定性。有限圆柱提取不能替代这些结论。
4. **最终有效性与主定理。** 把具体有限构造接到编码层 `Primrec`/`Computable₂`，实例化新 V5 目标并给出无额外语义正确性前提的最终证明。

这些余项包含核心数学证明，不能归为最后几处语法或 build 修复。本检查点不以代码行数或已证引理数估算总完成百分比。

## 7. 验证与复现

本检查点的最终检查已通过：

| 项目 | 实际结果 |
| --- | --- |
| 三个 V5 入口统一构建 | 3,700 jobs，成功 |
| StructuralThree 公共声明审计 | 250 模块，3,192 项，全覆盖 |
| StructuralSuspension 公共声明审计 | 56 模块，453 项，全覆盖 |
| V5 独立目标声明审计 | 1 模块，9 项；不表示目标已证明 |
| 公理审计总数 | 3,654 项，各恰好检查一次，仅允许的标准公理 |
| 全仓源策略扫描 | 741 个 Lean 文件，仅保留原 Challenge 的三个占位符 |
| 新证明模块警告 | 0 |
| 旧源保留 | 700 个旧 Lean 文件逐字节一致；连同配置、原稿等共 710 个受保护文件一致 |
| 相对上次已保存基线的新增收录 | 36 模块、459 项公开声明、329 条 theorem/lemma 声明；其中 12 模块为恢复工作，24 模块为本轮新写 |

这些数量用于复现和核对，不用于估算整个定理的完成百分比。


统一证据位于 `docs/verification/v5-causal-cylinder-2026-12-10/`。验收包括：固定 Lean/Mathlib 工具链下两个 V5 聚合入口及新独立目标的统一构建、两大模块树及 V5 目标文件所有源中公开声明的逐项 `#print axioms`、旧声明与旧证明源保留检查、全仓源策略扫描。最终统计以同目录机器可读记录为准。

工具链为 Lean `4.35.0-rc2`，Mathlib 固定在 `065356127b1dc0016f66b7283ce0ce2c4055aa55`。允许的公理仅为 `propext`、`Classical.choice`、`Quot.sound`。原 `Challenge.lean` 中三个旧题目占位符须保持原状；新增证明不允许 `sorry`、自定义数学公理或新增 `native_decide`。

本轮成功构建的具体命令是：

```sh
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension TuranUniversality.RegistryStructuralV5Statement
```

这三个入口的本地 import closure 覆盖全部 307 个本轮审计模块。旧 V4 证明通过字节保留核对；没有重新运行其完整库构建、Palomar comparator 或独立内核导出重放。曾启动默认 `lake build`，其会重新构建旧 `Weighted.Grounded` 引入的整套 Mathlib；该额外全库构建主动停止，未报告为通过。这里的“统一构建通过”严格指上面列出的 V5 目标，不能混同于默认全库构建。

详细独立范围审查见 [v5-causal-cylinder-scope-2026-12-10.md](v5-causal-cylinder-scope-2026-12-10.md)。
