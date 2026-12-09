# V5 三均匀形式化：实际分数、根权平均化与第一步局部化

日期：2026-12-09。工作分支：`v5-common-frame-continuation`。

## 本轮的实质进展

本轮把已经定义的多项式 Φ 接到了真实有限三图的边集上。普通匹配、时间星、根码、内层图分别贡献哪些边，现已逐项计数并通过 Lean 编译。得到的分数恒等式具有真正的组合对象作为输入，并非把期待的恒等式作为结构字段。

本轮还完成了根权平均化：在每个非空根块至少有 8 个顶点的条件下，平均同一块的根权会保持模块亏损和单根边贡献，并增加实际三图的边多项式。块内不等权时严格增加。因此实际图的每个最大权重，以及 Φ 的每个最大权重，都在根块内等权。

进一步，从真实内层图的 Lagrangian 间隙推出了第一步粗局部化：达到纯根基准分数的兼容图，其数据总质量满足明确的平方根上界。

**这些是 V5 Theorem 1.3 三均匀起点中的已完成步骤；完整 Theorem 1.3 仍未完成。Theorem 1.4 的 ZFC 独立性保持排除。前一阶段已完成的 Theorem 9.1 本轮没有改动。**

## 1. 实际组合对象与分数恒等式

### 保留原来的顶点

`typePartition kind` 是数据顶点按类型划分得到的真实纤维。类型质量为

\[
y_A=\sum_{d:\,\mathrm{kind}(d)=A}x_d.
\]

求和时按类型归并，实际图仍在 `Roots ⊕ Data` 上。同类型的多个顶点、孤立顶点及完整的指定内层图都保留。`TypedDeclarations` 还证明：根数为正时，每个已构造数据顶点的实际候选码集合恰为其指定类型的单点集。

### 普通匹配模块

对一个模块的实际左右域 X、Y，先移除 X∪Y 内部的旧不同类型 baseline，再加入 X 内所有二元对、Y 内所有二元对以及实际记录的匹配对。左右域都可以是多个物理类型的并。

Lean 已证明这一实际边集的权重为

\[
e_2(y)+R_e(y)-\frac12D_e(x),
\]

其中

\[
R_e(y)=\frac12\sum_{A\in I_X(e)\cup I_Y(e)}y_A^2-X_eY_e,
\]

\[
D_e(x)=\sum_{uv\in e}(x_u-x_v)^2+
\sum_{v\text{ 在其域中未匹配}}x_v^2.
\]

这里没有要求类型类非空，也没有把左右域中的原始顶点合并。恒等式允许任意实权重。

### 时间星模块

时间模块保留所有中心—中心对、不同星分量之间的叶—叶对，以及实际记录的中心—叶对。其亏损为

\[
D_{\rm time}(x)=\sum_K(d_K-b_K)^2.
\]

空分量、孤立中心和孤立叶都已处理。没有中心的分量至多含一个叶子，避免错误地删除两个独立孤立叶之间的允许对。此计数恒等式允许一般有限星；草稿要求的 H/B 两类叶及各类至多一个叶子，属于后续计算语法的约束，尚未在此构造中实现。

### 整个三图

`SaturatedPresentation` 包含实际类型指派、每个模块的匹配或星森林，以及指定的实际内层三图 J。根三元边、两根边、单根边、内层边由 `TypedModel` 放在同一原始载体上。

令 Z_e 为模块对应根块的总质量。已证明

\[
p_{G_{\rm sat}}(z,x)=\Phi(z,y)-Q_z(x)+p_J(x),
\qquad Q_z(x)=\frac12\sum_e Z_eD_e(x).
\]

这条等式允许带符号的根权和数据权；根权非负时 Q_z 非负。

对与这些码和 link 兼容的原图 M，实际边包含关系也已证明，并定义真实缺边损失

\[
R_M(z,x)=\sum_{e\in E(G_{\rm sat})\setminus E(M)}\prod_{v\in e}w_v.
\]

于是得到更精确的未饱和恒等式

\[
p_M(z,x)=\Phi(z,y)-Q_z(x)-R_M(z,x)+p_J(x).
\]

权重非负时 R_M 非负，立即得到草稿中的未饱和上界。权重严格正且达到无亏损分数时，实际边集必须已经饱和。

J 是指定的饱和内层图。一般接口允许 `M.dataTriples ⊆ J.edges`，此时缺边损失也包括缺失的内层边。若需要原图内层完全保留，应取 `M.dataTriples = J.edges`。

## 2. 内层项确实等于 κa³

给定实际内层边的支撑 U，假设每条 J 边包含于 U，且 U 上的数据权非负，定义

\[
a=\sum_{v\in U}x_v,
\qquad \widehat x_v=\frac{\mathbf1_{v\in U}x_v}{a},
\qquad \kappa=p_J(\widehat x).
\]

当 a>0 时，Lean 已证明这些具体权重是概率权重。当 a=0 时，实际边多项式和 κ 都为零。两个分支合并后得到

\[
p_J(x)=\kappa a^3.
\]

因此 `RawScore` 文件中的 `SaturatedPresentation.edgePolynomial_normalized` 给出

\[
p_{G_{\rm sat}}(z,x)=\Phi(z,y)-Q_z(x)+\kappa a^3.
\]

项目原有的 `J.lagrangian` 含有 3! 的归一化因子。新证明保留了这个约定，得到

\[
0\le\kappa\le\frac{\lambda(J)}6,
\qquad 6p_J(x)\le\lambda(J)a^3.
\]

这里还没有从 V5 的特定禁止图性质推出 κ 的最终统一上界；当前完成的是实际归一化和实际有限图的 Lagrangian 上界。

## 3. 根权平均化已接到实际图

`averageRoots` 按 `rootBlock` 的真实纤维取平均，包括未索引的根块。它精确保留每块质量、总根质量、每个 Z_e、全部模块校正和 Q_z。

每个满码系数在平均后非减。对非负权重，若每个非空根块至少有 8 个顶点，实际图满足定量估计

\[
p_{G_{\rm sat}}(z,x)+
\sum_b\frac{Z_b\,\operatorname{Var}_b(z)}{12}
\le p_{G_{\rm sat}}(\overline z,x).
\]

只要根权不是块内常值，就有某块同时具有正质量和正方差，因此严格增加。这已用于证明：

- 固定数据权重和总根质量时，每个最大点的根权块内相等。
- 实际原始载体的概率单纯形上，每个最大点的根权块内相等。
- 实际有限三图存在一个达到其 Lagrangian 的概率权重，并具有上述对称性。
- Φ 在真实根／类型概率单纯形上取得最大值，且每个最大点的根权块内相等。

当前一般定理采用“非空块大小至少 8”的充分条件。尚未在 Lean 中构造具体 V5 根块并实例化这一条件。最大值存在和块内等权不等于最大点唯一、坐标正性或代数性；后三项仍待证明。

## 4. 已完成局部化的第一步

令 q 为根数，s 为总根质量，t 为总数据质量，V 为根权相对于整体均值的平方偏差之和。假设 q≥8、所有权重非负且 s+t=1。

`CoarseEnvelope` 从实际四类边的权重推出：如果实际内层项满足

\[
p_J(x)\le(1/6-\varepsilon)t^3,
\]

则实际分数满足

\[
p\le A_q+\frac{q-2}{2q^2}t+\frac{q+2}{2q^2}t^2
-\left(\varepsilon+\frac1{2q}+\frac1{3q^2}\right)t^3-\frac{sV}{12},
\]

以及

\[
p\le A_q+\frac{t}{2q}+\frac{t^2}{q}-\varepsilon t^3-\frac{sV}{12},
\qquad A_q=\frac{(q-1)(q-2)}{6q^2}.
\]

这里的根三元项、码项和单根边项分别从真实有限集合估计，并非把总分数上界作为假设。

`InnerGapEnvelope` 进一步从实际内层图条件

\[
\lambda(J)\le1-6\varepsilon
\]

推出上述内层预算，并将结果传递给每个兼容的实际未饱和图 M。若 ε>0 且 p_M≥A_q，则

\[
t^2\le\frac3{2\varepsilon q},
\qquad t\le\sqrt{\frac3{2\varepsilon q}}.
\]

当 ε 是统一固定常数时，这正是粗局部化中的 t=O(q^{-1/2})。还没有证明从特定 V5 禁止图家族统一取得这一 ε，也没有完成后续 t=O(q^{-1}) 和各方差／缺陷 O(q^{-3}) 的精细估计。

## 5. 稿件与主要 Lean 入口

以下名称位于 `TuranUniversality.StructuralThree`，除表中标明的 `RGraph`。

| 稿件内容 | 文件与主要入口 | 状态 |
| --- | --- | --- |
| 真实类型纤维与原载体计数 | `TypedData`、`TypedModel.edgePolynomial` | 已证明 |
| 满码唯一声明 | `TypedDeclarations`、`SaturatedPresentation.model_declared` | 根数为正时已证明 |
| 普通模块 union-block 恒等式 | `ModuleData.matchedLink_weight` | 已证明 |
| 时间模块 union-block 恒等式 | `StarForest.pairs_weight`、`ModuleData.timeLink_weight` | 已证明 |
| Φ−Q+实际内层项 | `SaturatedPresentation.edgePolynomial` | 已证明 |
| 真实缺边损失 | `RGraph.missingEdgeWeight`、`edgePolynomial_eq_sub_losses` | 已证明 |
| 归一化 raw score | `SaturatedPresentation.edgePolynomial_normalized`、`edgePolynomial_eq_normalized_sub_losses` | 已证明 |
| 根块平均化 | `ScalarData.phi_lt_averageRoots`、`SaturatedPresentation.edgePolynomial_le_averageRoots_defect` | 非空块至少 8 个根时已证明 |
| 最大值存在和块内等权 | `ScalarData.exists_blockConstant_phi_maximizer`、`SaturatedPresentation.exists_blockConstant_lagrangian_maximizer` | 已证明 |
| 第一条粗包络 | `CoarseEnvelope.typedModel_expanded_bound` | 显式内层预算下已证明 |
| 从实际内图间隙推出数据质量界 | `SaturatedPresentation.dataMass_sq_le_of_sublinks` | 显式 Lagrangian 间隙下已证明 |

## 6. 还需要完成的工作

### 精细标量分析

仍需参考试值、完整模糊类型项及 capped relaxation 的全局处理，将粗局部化加强为 t=O(q^{-1})，再控制类型方差、根方差和物理亏损。随后才能接严格曲率、唯一性、所有坐标正性，以及最大值和最大点的代数性与有效可计算性。

本轮没有将这些结论放入 `ScalarData` 或 `SaturatedPresentation` 的假设字段。

### 实际有限计算语法

当前给定了实际 matching/star 数据，并明确要求观察图的码和 link 与之兼容。尚未完成从一般合法 raw graph 提取这些数据、逐块取并保持 guarded legality、有限正禁止模式的枚举及其支持界。

时间箭头 coherence、复制状态、指定叶类型、因果窗口、单锚点、阶段模板，以及 firing-squad/cylinder 的完成与识别，仍是独立工作。旧高均匀度构造不能直接替代新的三均匀起点。

### 总结构定理

还需把上述计算语法和精细优化接到两阶段分类、实际禁止图输出及普通图的结构结论，再调用已完成的 Theorem 9.1 升阶。这些完成之前，不能将完整 V5 Theorem 1.3 标为完成。

## 7. 与原项目的关系

本轮直接复用了 `xliu2022/turan-universality-lean` 中的真实基础代码：`Weighted.PartialMatching`、`Weighted.TypePartition`、`Weighted.PerfectPairing`、`Weighted.CodeSystem`、`Weighted.RootedModel`、`Weighted.LinkData`、`RGraph.edgeDifference` 和有限图 Lagrangian／概率权重接口。

本轮新增证明没有调用 `singleton-transfer-lean` 的单例转移结果；这里补的是三均匀结构起点，而非单例转换。Theorem 1.4 仍不在任务范围。

## 8. 验证与复现

本轮从前一可验证提交 `42ed6dd9a1f0b1adea641654f1804f2509cf1382` 继续。实际分数与平均化的中间提交为 `fdcd71d075b809922e8ec9163755bef7fefa1904`；最终包的精确提交号见随附 manifest。

- Lean：`leanprover/lean4:v4.35.0-rc2`。
- mathlib：`065356127b1dc0016f66b7283ce0ce2c4055aa55`。
- 本轮新增 17 个证明模块、161 条公开定理，新增公开声明共 196 个。
- 当前 `StructuralThree` 合计 19 个模块、204 条公开定理、259 个公开声明。
- 259 个声明全部执行 `#print axioms`；仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- `StructuralThree` 与既有 `StructuralSuspension` 已一起实际构建成功。新增模块无 warning；旧依赖仍有原来的 lint 提示。
- 新增代码没有 `sorry`、`admit`、自定义公理或 `native_decide`。仓库旧 `Challenge.lean` 的三个刻意保留的陈述占位仍在，且不进入这条证明链。
- 没有重新运行 PALOMAR Comparator，也没有声称新构造已经具备完整的自然数编码编译器证明。
- 改动已在本地分支提交，未推送到 GitHub。

在已经配置好相同工具链和 mathlib 的项目目录中，可运行：

```bash
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
lake env lean V5ThreeAxioms.lean
python scripts/check-lean-sources.py
```

完整验证记录位于 `docs/verification/v5-physical-final-2026-12-09/`。源码 ZIP 用于查看完整项目；Git bundle 保留完整提交历史；本轮增量 patch 以前述 `42ed6dd` 为基线。验证摘要与精确 SHA-256 位于随附 manifest。
