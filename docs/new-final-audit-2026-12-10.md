# 加强版 Theorem 1.3 收口语义审查

日期：2026-12-10。审查对象是 `source/turan_universality_V5.tex` 中的 `thm:structural`，以及独立陈述 `Registry.structuralV5Statement`。本记录只新增文档，没有修改被审查的 Lean 源码、聚合入口或公理审计程序。

## 结论与验证边界

本次语义审查未发现公开目标相对于论文 Theorem 1.3 的削弱。最终入口是：

```lean
TuranUniversality.Registry.structural_v5_main_theorem :
  TuranUniversality.Registry.structuralV5Statement
```

它没有附加结构假设。`ClockedFiniteTemplateApproximation.finiteTemplateApprox` 已实际消去先前保留的有限模板逼近条件，再经 `reverseInclusion` 和全秩装配到达这个独立目标；不再只证明条件包装定理。

已直接查看两项构建日志：`ClockedFiniteTemplateApproximation` 构建成功（4362 jobs），`RegistryStructuralV5` 构建成功（4363 jobs）。本记录不代替全聚合构建、公理依赖检查或旧文件字节一致性检查；这些结果由 `docs/verification/v5-complete-theorem-1-3-2026-12-10/` 的专门审计记录负责。

## 论文要求与公开陈述逐项对照

| 论文 Theorem 1.3 的要求 | 实际 Lean 保证与关键接口 |
| --- | --- |
| 每个固定 `r ≥ 3`，包括三均匀情形 | `StructuralV5.StatementFor` 对所有 `3 ≤ r` 要求 `RankSpecification`；`ClockedV5Assembly.rankSpecification` 由 `r = s + 3` 统一装配。没有沿用 V4 的“大于某阈值的秩”限制。 |
| 固定代数阈值 `θ_r ∈ (0,1)` | `FamilyRankSpecification` 明确要求 `IsAlgebraic ℚ θ`、`0 < θ`、`θ < 1`。实际见 `ClockedRankCompiler.theta_algebraic`、`theta_bounds`。内层 Theorem 1.1 的固定阈值另为有理数 `tau3`；二者没有混淆。 |
| 固定剖面、比例、两项普通测试只依赖秩 | `θ,k,P,z,d,T₁,T₂` 的存在量词全部在 `∀ β` 之前。`P` 是允许角色多重集的有限模式；`z` 是概率权重。全秩装配对两条分支使用同一组明确见证。 |
| 非停机时密度等于阈值，整个极值空间为固定单点，两项测试均为零 | `complete_nonhalting_branch_add` 给出实际普通编译族的全部结论。公开陈述分别要求 `W₀ T₁ = 0` 和 `W₀ T₂ = 0`，没有用差为零替代两项均为零。 |
| 非停机时所有普通近极值序列具有原顶点编辑稳定性 | `Registry.Structural.StableWithPattern` 量化任意原图 `G_i : RGraph (Fin (n_i)) r` 和普通 `familyFree` 条件；输出同一 `Fin (n_i)` 上的角色映射，真实 `normalizedEditDistance → 0`。它不是仅在同态密度拓扑中的接近，也没有要求输入图预先 covered、fully declared 或饱和。 |
| 稳定模式的比例固定 | `BalancedCounts z d` 对每个 `n` 要求总数恰为 `n`，每个角色数恰为 `floor(n z_a)` 或 `ceil(n z_a)`；`StableWithPattern` 的原顶点划分具有这些精确纤维大小。`d` 本身也在输入 `β` 之前选择。 |
| 停机时密度严格增大，整个极值空间恰为两相并 | `ExactTwoPhases` 要求实际 `extremalProfiles F = phase false ∪ phase true`，且两相不交、紧致、非空。正向实现来自实际历史核心的相位图；反向穷尽现在由 `ClockedFiniteTemplateApproximation.reverseInclusion` 提供。没有仅给出两个极值子空间或两个特殊极值点。 |
| 每相同胚于整个内层极值空间 | `ExactTwoPhases` 的同胚定义域是完整 `SetFamily.extremalProfiles {P_β}`。`ClockedPhaseEmbedding` 的读回针对所有有限内层测试，保留孤立点；`maximizerPhaseHomeomorph` 使用这个实际连续嵌入。没有限制为有限模板内层、某个连通分支或单一优化器。 |
| 两相测试值分别为 `(c,0)`、`(0,c)`，同一个 `c > 0` | `ExactTwoPhases` 逐坐标要求这两个等式。`ClockedPhaseObservables.phaseAmplitude_common` 与全秩 `exactTwoPhases_suspension` 保持同一正振幅；不是只证明分离统计的正负号或绝对值。 |
| 固定秩原始递归，秩与输入联合可计算 | 公开目标同时要求 `Computable₂ compiler` 和固定秩 `Primrec`。实际 `ClockedRankCompiler.compiler_primrec` 还给出联合原始递归，强于目标。原始递归性不是额外参数。所有秩使用同一个实际内层 `forbiddenCompiler`。 |

V5 陈述没有重复 V4 中单独写出的 `Bool × E(P_β)` 整体同胚见证，但它保留了论文逐项要求：两个不交紧致相覆盖整个极值空间，每相同胚于完整内层空间。在这里的 Hausdorff 剖面空间中，这也给出通常的有限拓扑不交并含义，不能将这一表面句式差别视为目标削弱。

## 最后有限抽样与参考数组的风险核对

1. **没有把条件化后的抽样当作独立抽样。** `IndependentArraySelection.expect_restrict` 使用真实独立乘积分布及单射宏观坐标选择；好事件只进入失败概率估计。`exists_good_reference` 返回一个真实完整好样本，所有类型和七项关系数组来自同一份参考样本，不是逐坐标选择互不相容的值。实际误差因子只依赖固定历史核心的大小，不依赖原宿主顶点数。

2. **数组对角没有遗漏。** `arrayValue` 储存非对角关系项并将对角设为零。实际 `ClockedFiniteArray.entry_diag` 已证明七项关系的对角确为零；`ClockedSampledArrayAgreement.canonical_agreement` 对 `i = j` 单独使用这条等式。因此非对角数组相等在后续使用时已恢复为完整数组相等。

3. **时间模块的两个共叶没有被误当作普通独立右端点。** `ModuleRelation.coLeaves_iff_shared_incidence` 对两个不同顶点证明：共叶恰等价于具有共同的实际记录中心。正向证明显式使用无中心组件至多含一片叶的约束；故不存在“两个共叶却没有任何数组中心记录”的漏项。类型和对称关系位先恢复有向 incidence，再经 `coLeaves_map_iff`、`link_pair_map_iff` 恢复整个完成链接，包括共叶对的排除。

4. **数组同意控制完整调色板，而非只控制加权 shadow。** `SaturatedIncidenceTransport`、`ClockedReservoirArrayTransport.pattern_graph_eq` 同时处理固定根、双根编码边、所有单根模块边及任意额外水库顶点。唯一 neutral 类型把 neutral 槽固定住，随后得到核心等价；不需要证明历史标号的自同构唯一。`ClockedSampledTemplateEdit.reference_pullback_eq` 将同一参考模板与每个数组同意的好样本的实际物理补全图精确识别。

5. **neutral 的重复角色单独受控。** 根与核心角色不能重复由既有模式性质保证；neutral 水库角色不属于任一模块域，还需要额外的 `historyRolePattern_neutral_count`，其结论为每条允许边上该角色出现次数至多一。最终 `macro_kernel_zero` 实际使用了这条结论，没有把 generic reservoir 的可重复性错误套到 neutral 上。

6. **编辑回传保留原权重和整个内层。** 参考角色可由扰动后的抽样权重构造，但 `ClockedReferenceWeightedTemplate.full_edit_le_outer_add_deficit` 的编辑量在独立传入的原概率权重上计算。`full_template_eq` 使用原 `endpointData H` 的精确 payload 判别，将模板写成外层模板与实际 `inner H` 的并；共同并图不增加对称差的事实用于回传，没有偷用“外层一定与内层不交”的额外前提。

7. **从有限结论到整个普通极值空间的桥没有额外稀疏权重假设。** `ClockedUniformRootedSequence.exists_uniform_rooted_sequence` 从普通原图序列出发，数据点权重实际为 `1/N`，且 `N → ∞`。固定根后，所需水库碰撞平方和自动趋零。`ClockedFiniteTemplateReadout` 的对角选取保持整个剖面极限；最终读回由极值边坐标和唯一优化器确定角色质量，而非把质量收敛到优化器作为输入。

## 明确不在本次公开目标中的内容

- 原稿紧随 Theorem 1.3 的 **Theorem 1.4 是 `thm:independence`**：对任意一致可计算公理化 `T ⊇ ZFC` 的不可证、不可反驳与结构性质独立性。本定理不形式化理论语法、可证性、一致性、Rosser 句或 ZFC 内部化，不能据本次完成声称 Theorem 1.4 已完成。
- 后文的 singleton-join 结构转移、单禁图稳定数保持及其不可判定性推论也是另外的目标，不包含于 `Registry.structuralV5Statement`。
- Theorem 1.3 后的额外文字讨论停机时保留所选诱导内层的编辑，以及高秩先编辑成 suspension 再投影的具体过程。当前最终有限模板定理确实保留实际 rooted 图的整个 `inner H`，但这段更具体的普通图过程不是公开 `structuralV5Statement` 的独立输出项；本记录不将该段全部具体编辑描述自动算作已单独导出的公共定理。
- Busy-Beaver 规模、见证大小、密度比较层级及有效枚举族的其他分类结论不在此次收口范围内。

本次审查确认的是上述独立目标的语义、最后抽样与模板回传的数学连接，以及两个最终入口的成功构建。完整公理依赖及归档完整性应以同批专门审计结果为准。
