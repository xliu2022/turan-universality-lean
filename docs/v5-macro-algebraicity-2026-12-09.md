# V5 三均匀形式化：实际宏观最优权重和最大值的代数性

日期：2026-12-09。分支：`v5-common-frame-continuation`。

本轮起点：`ee1ffe3279a45f6e44f60c043c63ef034068be77`。

## 1. 本轮结论与适用范围

本轮补上此前宏观优化定理中的代数性部分：在已经明确的局部化、根块大小和曲率阈值下，实际宏观多项式的唯一最大概率权重的每个坐标均在有理数域上代数，实际最大值 $B$ 及归一化数值 $6B$ 也在有理数域上代数。

最终入口为 `ScalarData.macro_optimizer_algebraic`。它的结论是：

```lean
(∀ a, IsAlgebraic ℚ (S.maximumWeights a)) ∧
  IsAlgebraic ℚ S.macroMaximum ∧
  IsAlgebraic ℚ (6 * S.macroMaximum)
```

任意达到该最大值的概率权重都有对应入口 `ScalarData.maximizer_isAlgebraic`。严格正性、根块内等权以及坐标局部化都由此前的实际证明推出；最终入口不把这些性质或代数性本身作为额外假设。

**有效计算最优权重与最大值仍未完成，完整 V5 Theorem 1.3 仍未完成。** 本轮没有构造最小多项式、根隔离区间或具有指定误差保证的优化算法。已有的精确有理分数求值器仅处理给定权重，不能据此宣称优化已可计算。Theorem 1.4 按既定范围继续排除；Theorem 9.1 的四项已完成结论保持不变。

这些结论以实际有限 `ScalarData` 为输入，尚未构造全部 V5 根码族或证明任意目标合法图都产生所需兼容数据；$6B$ 在本报告中是归一化宏观数值，其与最终组合分类的全部连接仍属后续工作。

## 2. 数学对象与全部数值条件

实际宏观多项式仍为

\[
\Phi(z,y)=e_3(z)+\sum_A\ell_A(z)y_A
  +s\sum_{A<B}y_Ay_B+\sum_e Z_eR_e(y),
\]

其中 $\ell_A$ 使用实际缺失完美匹配的补集，$Z_e$ 使用实际模块根纤维，

\[
R_e(y)=\frac12\sum_{A\in L_e\cup R_e}y_A^2
       -\left(\sum_{A\in L_e}y_A\right)\left(\sum_{A\in R_e}y_A\right).
\]

最大值 $B$ 是在所有非负、总质量为 1 的联合权重上的真实最大值。它的存在性来自此前的有限单纯形紧性证明。

记根数、类型数和模块数分别为 $q,m,k$，每个模块根纤维的大小至多为 $L$。沿用

\[
C_{\rm ref}=m^3+m^2+m+kLm^2,\quad C_0=C_{\rm ref}+1,\quad C_1=2+kL,
\]

\[
H=1+\frac{2(C_0+C_1)}\varepsilon,\qquad D=C_0+C_1H^2.
\]

参数条件没有比上一轮增加：

\[
m>0,\quad 0<\varepsilon\le1/6,\quad \varepsilon m\ge2,
\]

\[
q\ge16C_{\rm ref},\quad \varepsilon q\ge3456,\quad
\varepsilon^3q\ge6144(kL)^4,
\]

\[
256(64D+2H^2)<q,\qquad 256(64D+4D/m)<q,
\]

\[
q\ge64m+16,\qquad q\ge4k(m+1)(5L+m).
\]

此外，每个非空实际根块至少有 8 个根。此条件用于已经完成的根权平均化定理，由全局最大性推出根块内等权。

代数性证明本身不要求 $\varepsilon$ 是有理数；它只参与保证最优点位置的数值条件，实际被优化多项式的系数均为有理数。

## 3. 实际有理多项式编码

`MacroPolynomial.lean` 定义有限有理单项式数据 `RationalPolynomialData`：一个元素记录一个有理系数和一个变量多重集。变量可以重复，因此平方项被正确保留；相同单项式也允许重复。

`ScalarData.phiTerms` 逐项枚举真实构造中的根三元组、码允许的根对、根与类型对，以及模块中的正半平方项和负交叉项。没有用一个未经证明的抽象系数向量替代原分数。

这些数据提供普通的可执行有理求值函数 `evalRat`，以及到 mathlib 标准对象

```lean
ScalarData.phiPolynomial : MvPolynomial (Roots ⊕ Kinds) ℚ
```

的解释。定理 `aeval_phiPolynomial` 对任意实权重证明

\[
\operatorname{aeval}_p(\texttt{phiPolynomial})=\texttt{jointPhi}(p).
\]

此等式不要求权重非负、总质量为 1 或块内等权。`phiTerms_evalRat_cast` 还证明精确有理求值转换为实数后，确实等于原来的实际分数。

标准 `MvPolynomial` 的解释沿用 mathlib 的非计算定义；可执行输入数据及求值器单独保留。这与最优点的有效计算是两个不同任务。

## 4. 去掉约束且不引入冗余变量

`MacroAffineChart.lean` 的自由坐标包括每个非空根块的共同根权重，以及除一个指定类型 $A_0$ 外的所有类型权重。设块权重为 $u_b$，其余类型权重为 $v_A$，解码公式是

\[
z_i=u_{b(i)},\qquad y_A=v_A\ (A\ne A_0),
\]

\[
y_{A_0}=1-\sum_i u_{b(i)}-\sum_{A\ne A_0}v_A.
\]

这些公式只使用整数系数，可在任意交换环中定义。总质量恒为 1，根块内恒定。编码与解码在对应仿射空间上互为逆；方向解码将自由方向变成总质量为零的块常数方向，而且是单射。

只为非空根块引入坐标很关键：空块变量不会改变任何实际权重，会人为制造 Hessian 的零方向。形式化中的坐标类型排除了这种冗余。

`MacroChartPolynomial.lean` 把上述仿射坐标多项式代入实际 `phiPolynomial`，得到有理系数多项式 $P$。求值桥严格证明

\[
P(x)=\Phi(\operatorname{decode}(x)).
\]

## 5. 从内部最大点到非退化多项式解

设 $p^*$ 是实际最优权重，$x^*$ 是其自由坐标。此前已证明 $p^*$ 的每个坐标严格为正。由于只有有限个坐标且解码连续，$x^*$ 附近的全部解码权重仍然为正；解码又恒保持质量 1。因此全局最大性在自由坐标中给出通常意义下的局部最大性。

`PolynomialCalculus.lean` 实际证明形式偏导与普通实导数的连接，先给 `HasDerivAt`，再取 `deriv`。Fermat 定理因而给出

\[
\partial_iP(x^*)=0\quad\text{对每个自由坐标 }i.
\]

令 $H_{ij}=\partial_j\partial_iP(x^*)$，即这个梯度方程组的 Jacobian。对自由方向 $d$，已证明真正的二阶导数等于

\[
\left.\frac{d^2}{dt^2}P(x^*+td)\right|_{t=0}
=\sum_i(Hd)_i d_i.
\]

此前的曲率证明给出实际方向上的更强上界

\[
\Phi''\le-\frac12\left(\sum_i(dz_i)^2+\sum_A(dy_A)^2\right).
\]

方向解码单射，所以非零 $d$ 的实际联合方向也非零，上界严格为负。如果 $H$ 有非零核向量，上述二阶导数却等于零，产生矛盾。因此 $\det H\ne0$。

此处只在合法仿射方向上使用曲率，没有声称整个原坐标空间的 Hessian 可逆，也没有额外假设凹性、梯度为零或 Hessian 可逆。

## 6. 新增的通用代数性定理

`NondegenerateAlgebraic.isAlgebraic_of_det_ne_zero` 证明如下通用结论。若 $K\to L$ 是域扩张，$I$ 有限，$P_i\in K[X_j:j\in I]$，且

\[
P_i(x)=0\quad(i\in I),\qquad
\det(\partial_jP_i(x))\ne0,
\]

那么每个 $x_i$ 都在 $K$ 上代数。更强的接口 `finite_adjoin_of_det_ne_zero` 给出 $K(x_i:i\in I)$ 在 $K$ 上有限维。

证明没有假设坐标代数，也不需要特征零：

1. 在实际生成域 $E=K(x_i:i\in I)$ 中考虑万有导子 $D:E\to\Omega_{E/K}$。
2. 对多项式方程求导，真实链式法则给出 $J(Dx_i)_i=0$。
3. $J$ 在 $E$ 中可逆，因此所有 $Dx_i=0$。生成域归纳把结论推广到 $E$ 的每个元素；取逆步骤也由导子的逆元公式证明。
4. 万有微分的像生成整个 Kähler 微分模，所以 $\Omega_{E/K}=0$，即该域扩张形式无分歧。
5. 生成域由有限个元素生成，故是本质有限型代数。结合 mathlib 的 `Algebra.FormallyUnramified.finite_of_free`，得到 $E$ 是有限维 $K$ 向量空间。
6. 有限维代数中的每个元素均代数，再由子域嵌入传回 $L$。

将此定理用于 $P_i=\partial_iP$，即得到 $x^*$ 的代数性。仿射解码的有理系数保证实际权重 $p^*$ 的各坐标也代数；再由实际有理多项式求值，得到 $B$ 和 $6B$ 代数。

## 7. 源码和验证

本轮共新增 9 个模块：

| 模块 | 内容 |
| --- | --- |
| `NondegenerateAlgebraic.lean` | 非退化多项式解的坐标代数性及生成域有限维 |
| `PolynomialCalculus.lean` | 形式偏导、真实实导数与 Hessian 行列式 |
| `AlgebraicOptimization.lean` | 有理多项式非退化局部最大点的代数性 |
| `MacroPolynomial.lean` | 实际宏观分数的有理单项式数据与求值桥 |
| `MacroAffineChart.lean` | 无冗余的有理仿射坐标及方向单射 |
| `MacroChartPolynomial.lean` | 实际多项式的坐标代入与代数性传递 |
| `MacroStationarity.lean` | 严格正最大点的局部可行性与驻点条件 |
| `StrictMacroCurvature.lean` | 每个非零合法方向上的真实严格负曲率 |
| `MacroAlgebraicity.lean` | 实际宏观最优权重、最大值和归一化数值的代数性 |

本轮新增 **63 条公开定理、83 个公开声明**。三均匀部分累计 **54 个模块、468 条公开定理、581 个公开声明**；581/581 声明已逐一重新检查公理依赖，完整覆盖上一轮的 498 个声明，只使用标准 `propext`、`Classical.choice`、`Quot.sound` 的子集。

三均匀与升阶入口联合构建成功，共 3435 个 Lake jobs（包括缓存重放）。源码策略检查覆盖 538 个 Lean 文件。9 个新模块没有新增警告；回放的旧依赖仍有原有 linter 警告。

此前 45 个三均匀源码模块、53 个升阶模块、工具链和依赖锁定版本均保持不变。仅聚合入口、当前状态说明和公理检查清单随新模块更新。Theorem 1.4、旧 Challenge/Solution 和 Comparator 配置保持原样。

构建与审计命令：

```sh
lake exe cache get
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
lake env lean V5ThreeAxioms.lean
python3 scripts/check-lean-sources.py
```

Lean 仍固定为 `v4.35.0-rc2`，mathlib revision 仍为
`065356127b1dc0016f66b7283ce0ce2c4055aa55`。完整源码哈希、声明清单、构建和公理依赖记录保存在 `docs/verification/v5-macro-algebraicity-2026-12-09/`。

没有新增证明占位、自定义公理或 `native_decide`。旧 V4 `Challenge.lean` 的三处陈述比较占位保持原样。此次没有重新运行 Palomar Comparator 或独立内核重放；旧登记仍对应 V4 提交陈述。

## 8. 下一步

宏观优化定理现已具备存在、唯一、正性、真实曲率、最大值误差、宏观距离稳定性和代数性。下一项分析任务是有效计算：用实际有理单项式数据，在有限有理网格上作精确搜索，配合明确的值误差和已有平方距离界，得到带精度保证的最优值及最优权重近似。该算法和完整误差证明尚未交付；精确最小多项式与根隔离是更强的输出要求。

组合主线还需完成具体根码族和因果语法、目标合法图到兼容数据的提取、统一内层间隙、模糊质量消除、零缺陷分析、两相分类以及原顶点编辑稳定性，再与已完成的 Theorem 9.1 接合。当前进展不等于完整 Theorem 1.3 已形式化。
