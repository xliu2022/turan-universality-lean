# V5 三均匀形式化：模糊质量消除、实际分数亏损与等号结构

日期：2026-12-09。分支：`v5-common-frame-continuation`。

本轮起点：`7107ec6ec25d93896123df527c8ec507adabaa3e`。

## 1. 本轮完成的数学连接

此前已经证明实际宏观最优点的唯一性、稳定性、代数性和有效近似。本轮把这些结论接回含模糊顶点、物理模块和真实缺边的有限图，证明删除模糊质量的实际增益，并分析达到宏观最大值时的实际结构。

记实际根数、类型数为 `q,m`，实际宏观最大值为 `B`，模糊总质量为 `w`。在本文列出的兼容性、内层间隙及明确数值阈值下，高分原图满足

\[
P\ge B-q^{-3}
\quad\Longrightarrow\quad
w<1,\qquad
P^{\rm del}-P\ge-d_q\log(1-w)\ge d_qw,
\]

\[
d_q=\frac{(m-1)(m-8)}{16q^2}>0.
\]

这里 `P` 和 `Pᵈᵉˡ` 始终使用同一张实际图的边集。删除将模糊顶点权重设为零，将根和声明顶点的权重除以 `1-w`；缺边不会在比较中被补回。新权重已经证明非负且总和为 1。内层边全部支撑在声明侧或全部支撑在模糊侧的两个分支均有接口。

若内层在声明侧，完整归一化内层权重函数保持相等，包括原本内层总质量为零的情形。若内层在模糊侧，它的贡献随删除消失。

对于任意真正控制删除终点的 `F≥B`，另有全局估计

\[
d_0w\le F-P,\qquad
w\le\frac{F-P}{d_0},\qquad d_0=\min\{d_q,q^{-3}\}>0.
\]

这个结论不要求原分数位于高分区间，允许 `w=1`。在高分区间，实际最优权重因此不能在模糊顶点上有正质量。

Theorem 9.1 的四项已完成结论保持不变。加强后的完整 V5 Theorem 1.3 尚未完成；Theorem 1.4 / ZFC 独立性继续排除。

## 2. 实际输入条件与稿件对应

实际图接口使用已有的有限 `ScalarData`、`SaturatedPresentation`、候选码集合和 `RootedModel`。输入兼容性要求：声明类型是该实际顶点的候选；每个指定模糊候选集包含至少两种类型且属于其实际候选集；实际一根二数据边属于允许的物理连接；实际内层边属于指定内层图 `J`。实际权重非负，总质量为 1。

内层条件为

\[
J.\mathrm{lagrangian}\le6u,\qquad 0\le u\le\frac16-\varepsilon,
\]

以及内层边全部在声明侧或全部在模糊侧。这里库的 Lagrangian 采用乘以 `3!=6` 的约定，所以实际边多项式的奖励系数上界是 `u`。

这一物理接口的内层条件强于稿件对当前归一化内层系数 `κ≤u` 的条件。通用标量三次曲线定理只使用实际系数上界；本轮实际图接口统一从全局 Lagrangian 界推出这些上界。仅已知当前 `κ≤u` 的最弱实际图接口尚未单独给出，不能把本轮结果表述成稿件所有最弱假设版本已完全等价地形式化。

| 稿件内容 | 本轮对应结果 | 准确范围 |
| --- | --- | --- |
| `lem:remove-ambiguity` 的方向裕量与积分 | `ambiguity_direction_margin`、`DeletionBarrier`、`physical_ambiguity_deletion` | 实际码数据、明确阈值、全局内层间隙；真实原图的两个支撑分支 |
| capped 包络删除 | `capped_ambiguity_deletion` | 在高分区间证明整条路径保持高分及对数增益 |
| `eq:ambiguous-macro-maximum` | `cappedAmbiguousScore_le_macroMaximum` 及其等号定理 | 包络上界为实际 `B`，最大点由旧的实际宏观最大点实现 |
| ambiguous inner 不能超过 `B` | `edgePolynomial_add_defect_penalty_le_macroMaximum` | 实际模糊内层图，另同时控制所有实际缺陷 |
| `eq:raw-ambiguity-deficit` | `physical_ambiguity_deficit`、`physical_ambiguity_mass_le_deficit` | 任意 `F≥B` 且实际删除终点分数不超过 `F`；尚未构造全部合法表示的全局上确界 |
| 达到 `B` 的结构 | `edgePolynomial_eq_macroMaximum_iff` | 模糊内层分支；唯一性还使用此前曲率和正性阈值 |

## 3. “增加 q”已经变成明确不等式

记模块数为 `k`，每个模块根纤维大小至多 `L`。沿用

\[
C_{\rm ref}=m^3+m^2+m+kLm^2,\quad C_0=C_{\rm ref}+1,\quad C_1=2+kL,
\]

\[
H=1+2(C_0+C_1)/\varepsilon,\qquad D=C_0+C_1H^2.
\]

`AmbiguityThresholds S ε L` 只包含有限数据与数值条件：

\[
m>0,\quad0<\varepsilon\le1/6,\quad\varepsilon m\ge2,
\]

\[
|\mathrm{moduleRoots}(e)|\le L,\qquad
q\ge16C_{\rm ref},\quad\varepsilon q\ge3456,\quad
\varepsilon^3q\ge6144(kL)^4,
\]

以及本轮新加的方向裕量条件

\[
\boxed{q\ge2048mD,\qquad q\ge32(16D+3C_0).}
\]

这些是更强的显式充分条件，并非声称沿用上一轮阈值即可自动得到新的方向裕量。它们没有把删除结果、导数符号、极值结构或希望证明的结论放进结构字段。由上述条件证明 `q>0,m≥12`，从而 `d_q>0`。

若需要把等号情况认定为特定唯一宏观权重 `S.maximumWeights`，使用 `AmbiguityRigidityThresholds`，在上述条件外附加此前已用的条件

\[
256(64D+2H^2)<q,\qquad256(64D+4D/m)<q,
\]

\[
q\ge64m+16,\qquad q\ge4k(m+1)(5L+m),
\]

以及每个非空根块至少含 8 个根。具体根码族随参数增长的构造仍属于后续组合部分。

## 4. 方向裕量与整条删除路径

记声明类型总质量为 `v`，根方差为 `V`，定义

\[
g_q(v)=\frac{q-3}{2q}(1-v)^2+(1-v)v.
\]

局部化和明确的算术估计实际证明：只要实际分数 `P≥B-q⁻³` 且受已有局部化包络控制，就有

\[
v>\frac3{q+3},\qquad
3P-g_q(v)-V/2\ge d_q>0.
\]

固定模糊部分和保留部分各自的相对权重，用 `ρ` 表示尚保留的模糊质量。保留权重随 `1-ρ` 缩放，模糊权重随 `ρ` 缩放。实际分数成为一条三次多项式曲线。一般形式为

\[
f(\rho)=(1-\rho)^3A+(1-\rho)^2\rho B_1
       +\tfrac12(1-\rho)\rho^2C+U\rho^3.
\]

这里 `B₁` 是曲线系数，不是宏观最大值 `B`。系数保留了实际物理缺陷、模糊原子对角线和真实内层贡献。

对于 capped 包络，码系数中的两个分支均按同一个二次因子缩放，因此即使取最小值的两支相等，沿这条曲线仍然有真正的三次多项式恒等式和导数。

对任意有限 `r` 一致超图，新增通用模块从实际有限边集直接证明

\[
(1-\rho)f'(\rho)=D_{\rm amb}(\rho)-r f(\rho).
\]

在三均匀应用中，`r=3`。实际子图的模糊边际贡献不超过补全图的对应贡献，而补全图的贡献由已证三次系数和方向裕量控制。最终对原图自身得到

\[
f'(\rho)\le-\frac{d_q}{1-\rho}
\quad\text{只要}\quad f(\rho)\ge B-q^{-3}.
\]

`DeletionBarrier` 证明这个局部条件足以使整个区间 `[0,w]` 保持 `f(ρ)≥f(w)`，再积分得到对数增益。整条路径保持高分是证明的结论；没有先把它当作导数估计的全区间假设。

真实子图证明中补全图仅提供边际贡献和包络上界。实际增益的两个端点都属于原图 `G`，不会用补全图的起点替换原图起点。

## 5. 接回原始顶点权重与内层归一化

实际输入为根权重 `z`、声明顶点权重 `x`、模糊顶点权重 `b`，令 `w=Σb`。原始接口不要求先将保留部分或模糊部分分别归一化。

高分条件首先推出 `w<1`，然后在 `w>0` 时取

\[
z_0=z/(1-w),\quad x_0=x/(1-w),\quad b_0=b/w.
\]

Lean 已证明 `z₀,x₀` 的保留总质量为 1、`b₀` 的总质量为 1，曲线在 `ρ=w` 恰好返回全部原始权重，在 `ρ=0` 恰好返回所需删除权重。`w=0` 独立处理：非负性和零总和推出逐个模糊权重为零，删除前后权重函数完全相同，对数增益为零。

对声明内层支撑集 `U`，证明

\[
\operatorname{innerWeights}(U,x^{\rm del})
=\operatorname{innerWeights}(U,x).
\]

这是函数的精确相等，因此对同一个内层图求值的归一化内层系数也相等。证明允许内层质量为零，不依赖未证的正内层质量。

实际极大权重的推论使用真正的最大性条件：任何概率权重在同一原图上的分数都不超过当前分数。已经证明删除权重是合法的概率权重，因此可作为竞争点；结合严格正的 `d_q`，推出每个模糊顶点的权重为零。

## 6. capped 最大值与全局质量亏损

本轮涉及两个不同的分数函数，不能混用：

\[
\mathrm{cappedAmbiguousScore}=\widetilde\Phi+uw^3,
\]

而此前的局部化上包络是

\[
\mathrm{cappedScore}=\widetilde\Phi-Q+(1/6-\varepsilon)(v+w)^3.
\]

前者的内层奖励只作用于模糊质量；后者允许全部数据质量的三次奖励，只用于上界和局部化。代码没有由后者错误地推出最大值等于 `B`。

对于前者，高分时先删除再使用真实宏观最大值 `B`，得到 `d_q w≤B-P`；低分时用 `B-P≥q⁻³` 和 `w≤1`，合并得到

\[
d_0w\le B-(\widetilde\Phi+uw^3).
\]

因此全单纯形上均有 `cappedAmbiguousScore≤B`。`w=0` 且取实际宏观最优点实现等号；等号反过来强制 `w=0`、`Φ=B`。在唯一性阈值下，进一步强制根和类型权重等于 `S.maximumWeights`。

对于真实原图，使用 `F≥B` 且 `Pᵈᵉˡ≤F` 推出相同形式的全局质量亏损。`F` 可以取后续某个已证明的统一上界；本轮没有通过把 `F=P` 定义成当前分数来制造结论，也没有自动构造全部合法表示的上确界或最终 Turán 密度。

## 7. 实际图的缺陷控制和等号结构

若所有内层边支撑在模糊侧，真实分数恒等式与归一化内层界给出

\[
\boxed{P_{\rm actual}+Q_{\rm actual}+d_0w\le B.}
\]

`Q_actual` 是此前直接从真实物理关系、模糊原子与真实缺边定义的 `fullDefect`，不是额外引入的抽象误差。它非负，因此这类实际图不可能超过 `B`。

在唯一性阈值下，有实际等价刻画：分数等于 `B`，当且仅当

- 每个模糊顶点权重为零；
- 根权重和实际声明类型总权重合起来等于唯一宏观最优点；
- 实际物理模块加权缺陷为零；
- 原图相对允许补全图的缺边权重损失为零。

零缺陷进一步被拆成可读的物理关系：匹配边两端权重相等，未匹配顶点权重为零；星形分量的中心质量等于叶质量总和，孤立点遵守相应零质量条件。由于宏观最优点的每个根和类型总权重严格为正，这些关系在每个非空根模块中成立。空根模块没有被错误地赋予额外约束。

根与类型总质量的正性不等于每个实际声明顶点都具有正权重。当前结论仍允许某些实际顶点权重为零，也允许同一类型的质量分摊。

零缺边损失证明实际图和允许补全图在正权支撑上逐边相同。对任意 `τ≥0`，还证明了实际缺边计数估计

\[
\#\{e\text{ 为允许但缺失的边}:\ x_v\ge\tau\ (v\in e)\}\,\tau^3
\le B-P_{\rm actual}.
\]

这提供了带权稳定性的一项具体工具。它不控制含零权顶点的边，也不等于稿件最终原顶点集上的无权编辑稳定性。声明内层分支可能具有高于 `B` 的分数，不能把本节上界套用到该分支。

## 8. 尚未完成的连接

本轮证明在实际图上改权重，因此原图的固定边集和缺边被完整保留。不过，稿件全部 guarded/reduced 语法的构造、从目标合法图提取这种兼容表示，以及删除后仍符合整个目标语法的编译连接，尚未由本轮建立。

后续主要工作是：具体根码族与因果语法；目标禁图性质推出统一内层间隙；guarded reduction 的取期望及模糊质量保持；正增益迫使实际闭合原始计算圆柱和停机；完成轮廓的唯一性及内层系数收敛；两相空间的精确分类；最终原顶点编辑稳定性。稿件的较弱当前内层系数接口也应在适当阶段与现有通用系数定理接合。

本轮没有把已证的宏观唯一性等同于完成轮廓的唯一性，也没有把实际缺陷为零等同于已经重建全部计算历史。这些是下一阶段需要独立完成的数学连接。

## 9. 模块、构建与公理审计

本轮新增 **26 个模块、193 条公开定理、232 个公开声明**。三均匀部分累计 **86 个模块、723 条公开定理、891 个公开声明**。

| 新模块 | 公开定理 | 公开声明总数 |
| --- | ---: | ---: |
| `AmbiguityDeletionPath.lean` | 20 | 28 |
| `AmbiguityDirectionArithmetic.lean` | 11 | 13 |
| `AmbiguityHomogeneity.lean` | 11 | 11 |
| `AmbiguityLocalization.lean` | 3 | 4 |
| `AmbiguityRemoval.lean` | 4 | 6 |
| `AmbiguityThresholds.lean` | 6 | 7 |
| `AmbiguousExtremalStructure.lean` | 2 | 2 |
| `AmbiguousInnerSupport.lean` | 9 | 10 |
| `AmbiguousMaximum.lean` | 8 | 9 |
| `AmbiguousPhysicalDeletionPolynomial.lean` | 7 | 9 |
| `AmbiguousPhysicalRigidity.lean` | 6 | 6 |
| `AmbiguousSubgraphDeletion.lean` | 8 | 8 |
| `DeclaredInnerSupport.lean` | 4 | 6 |
| `DeletionBarrier.lean` | 4 | 4 |
| `GeneralAmbiguityDeficit.lean` | 4 | 4 |
| `GeneralAmbiguityDeletion.lean` | 5 | 5 |
| `GraphDeletionDerivative.lean` | 14 | 20 |
| `InnerNormalizationScaling.lean` | 5 | 5 |
| `PhysicalAmbiguityDeletion.lean` | 6 | 6 |
| `PhysicalAmbiguityRemoval.lean` | 4 | 4 |
| `PhysicalDeletionNormalization.lean` | 9 | 11 |
| `PhysicalDeletionPolynomial.lean` | 6 | 11 |
| `PhysicalHomogeneity.lean` | 6 | 6 |
| `PhysicalZeroDefect.lean` | 16 | 17 |
| `SubgraphDeletionPath.lean` | 10 | 14 |
| `SupportEdgeLoss.lean` | 5 | 6 |

统一入口 `TuranUniversality.StructuralThree` 的导入闭包覆盖全部 86 个源码模块。公开声明清单按源码中的真实命名空间生成，排除私有声明，处理嵌套注释、字符串和引用标识符，保留此前全部 659 个声明。生成器的自检通过；它没有代替 Lean 的证明检查。

实际执行结果：

- 三均匀入口与升阶入口联合构建成功，**3508 个 Lake jobs**，包括缓存重放。
- 全部 **891/891** 公开声明重新执行 `#print axioms`；887 个声明依赖标准三公理，3 个无公理依赖，1 个只依赖 `propext`。没有额外公理。
- 审计日志无 warning；26 个新源码模块在联合构建中无新增 warning。旧依赖重放有 89 条既存 linter warning。
- 源码策略检查覆盖 **570 个 Lean 文件**；证明代码没有新增占位、自定义公理或 `native_decide`。旧 `Challenge.lean` 的三处陈述比较占位保持原样。
- 此前 60 个三均匀源码模块、53 个升阶源码模块，以及工具链、依赖锁定、`Challenge.lean`、`Solution.lean`、Comparator 配置和验证脚本，均与本轮起点逐文件比对保持不变。
- 已完成只读数学复核，覆盖高分路径的不循环性、两种内层支撑、真实子图导数、零质量和全模糊边界、归一化保持、等号刻画及结论范围。

新三均匀与此前升阶部分合计 **139 个模块、1093 条公开定理**。升阶的 447 个公开声明保留此前审计记录，与本轮三均匀审计合计 1338 个已记录审计的公开声明；没有把旧的升阶公理审计说成本轮重新执行。

Lean 仍固定为 `v4.35.0-rc2`，mathlib revision 为 `065356127b1dc0016f66b7283ce0ce2c4055aa55`。V5 稿件 SHA-256 为 `9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。

在已安装对应工具链、获取锁定依赖及缓存的项目根目录，可以复核：

```sh
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
lake env lean V5ThreeAxioms.lean
python3 scripts/check-lean-sources.py
```

完整验证文件位于 `docs/verification/v5-ambiguity-removal-2026-12-09/`，包括构建日志、全部公理输出、声明清单、源码哈希、旧文件保持记录、带自检的审计生成器和机器可读结果。在另一工作目录重跑审计时，应先用生成器的 `generate --repo . --lean V5ThreeAxioms.lean --expected <新清单路径>` 为当前路径生成清单，再将当前 Lean 输出交给 `check --repo . --expected <新清单路径> --log <新日志路径>`；归档中的绝对路径记录的是本次实际运行环境。

本轮未重新运行 Palomar Comparator 或独立内核重放，旧 V4 认证记录不能冒充本轮 V5 认证。代码形成新的本地提交和可复核交付包，未向远程 GitHub 推送。
