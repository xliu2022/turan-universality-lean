# V5 三均匀优化、代数性与有效计算：审计及实施路线

日期：2026-12-09。

## 1. 文档性质与结论

这是一份基于当前仓库及其 pinned mathlib 源码的只读审计记录和证明设计，**不是已经完成的 Lean 定理清单**。本文提出的“非奇异多项式零点推出坐标代数性”、宏观优化器的代数性、有效参数选择及数值近似接口，均仍需实际编写证明、编译和公理审计。

核对对象是 V5 的三均匀 root-code 构造及优化部分，尤其论文标签 `thm:v8-gain-macro` 中以下断言：不含输入的有理多项式 `Φ` 有唯一、所有坐标为正的最大点；其最大值 `B` 及最优坐标均为实代数数，且可有效计算。还核对了随后“枚举偶数 `q`，用量词消去检查严格余量，固定首个成功参数”的实施描述。

本次审计的主要结论如下：

1. 当前 mathlib 中未找到可直接调用的实闭域量词消去、CAD，或“有理半代数单点的坐标为代数数”的定理。不能把论文最后一句直接翻译成一次现成定理调用。
2. 本例具有比“唯一最大点”更强的信息：正内点性和约束切空间上的严格负 Hessian。可以先用有理仿射坐标消掉约束，再利用非奇异多项式系统及 Kähler 微分证明代数性。这条路线所需的主要代数基础已在 mathlib 中核验。
3. “代数性”“计算到指定精度”“选择有效的固定参数”是三个不同证明任务。建议分别处理。数值近似可以使用有理单纯形格点，无需实数比较 oracle；参数选择可以通过显式有理误差常数和整数阈值完成。

所有来源链接均为相对于仓库根目录的路径。`.lake/packages/mathlib` 中的文件属于当前项目依赖版本，以下结论不对其他版本的 mathlib 作断言。

## 2. 论文断言的准确范围

论文的 unmarked 多项式为

\[
\Phi(z,y)
=e_3(z)+\sum_A\ell_A(z)y_A
+s\sum_{A<B}y_Ay_B+\sum_e Z_eR_e(y),
\]

其中所有根权重和类型权重非负，且总质量为一。有限的根、类型及模块数据固定之后，这是一个有理系数三次多项式。

形式化时必须保留以下信息：

- **可行域是非负单纯形。** 仅写总质量等于一并不足以定义论文中的优化问题。
- **全局最大值先由紧性取得。** 严格凹性是在局部凸邻域中使用的；必须另行证明每个全局最大点都进入该邻域。
- **先证明 block averaging 的等号条件。** 这一步把全局最大点限制在每个根块内常值的子空间。
- **正内点性是从 localization 推出的结论。** 它随后允许在消元后的自由坐标中使用一阶驻点条件。
- **论文的负曲率只在 block-constant 约束切空间上成立。** 它不是原始全部 `z,y` 坐标上的 Hessian 负定断言。

正在建设的实际标量接口位于 [RootScalar.lean](../TuranUniversality/StructuralThree/RootScalar.lean)。后续工作应复用其中的实际有限组合数据、code coefficient 和 `phi` 恒等式，补充有理多项式表示；不应另造一个没有证明与实际构造相等的抽象优化目标。

## 3. 已核验的 mathlib API

下表中的名称和用途已由本地源码核对。表中“可用于某步骤”不表示这些接口已经在本项目中完成组装。

| 用途 | 已核验 API | 来源 |
|---|---|---|
| 单纯形凸性、紧性 | `convex_stdSimplex`、`isCompact_stdSimplex` | [Analysis/Convex/StdSimplex.lean](../.lake/packages/mathlib/Mathlib/Analysis/Convex/StdSimplex.lean) |
| 连续函数在紧集上取得最大值 | `IsCompact.exists_isMaxOn` | [Topology/Order/Compact.lean](../.lake/packages/mathlib/Mathlib/Topology/Order/Compact.lean) |
| 多元多项式的连续性 | `MvPolynomial.continuous_eval` | [Topology/Algebra/MvPolynomial.lean](../.lake/packages/mathlib/Mathlib/Topology/Algebra/MvPolynomial.lean) |
| 严格凹性推出最大点唯一 | `StrictConcaveOn.eq_of_isMaxOn` | [Analysis/Convex/Function.lean](../.lake/packages/mathlib/Mathlib/Analysis/Convex/Function.lean) |
| 内点局部最大值的导数为零 | `IsLocalMax.hasFDerivAt_eq_zero`、`IsLocalMax.hasDerivAt_eq_zero` | [Analysis/Calculus/LocalExtr/Basic.lean](../.lake/packages/mathlib/Mathlib/Analysis/Calculus/LocalExtr/Basic.lean) |
| 一维二阶导数判别严格凹性 | `strictConcaveOn_of_deriv2_neg` 及相关版本 | [Analysis/Convex/Deriv.lean](../.lake/packages/mathlib/Mathlib/Analysis/Convex/Deriv.lean) |
| 形式偏导及乘法规则 | `MvPolynomial.pderiv`、`pderiv_mul`、`pderiv_pow` | [Algebra/MvPolynomial/PDeriv.lean](../.lake/packages/mathlib/Mathlib/Algebra/MvPolynomial/PDeriv.lean) |
| 由变量的微分值定义多项式上的 derivation | `MvPolynomial.mkDerivationEquiv`、`derivation_ext` | [Algebra/MvPolynomial/Derivation.lean](../.lake/packages/mathlib/Mathlib/Algebra/MvPolynomial/Derivation.lean) |
| 子域生成的归纳与有限生成性 | `IntermediateField.adjoin_induction`、`fg_adjoin_of_finite` | [FieldTheory/IntermediateField/Adjoin/Defs.lean](../.lake/packages/mathlib/Mathlib/FieldTheory/IntermediateField/Adjoin/Defs.lean) |
| 有限生成子域的 essentially finite type 性质 | `IntermediateField.essFiniteType_iff`、`fg_top_iff` | [FieldTheory/IntermediateField/Adjoin/Algebra.lean](../.lake/packages/mathlib/Mathlib/FieldTheory/IntermediateField/Adjoin/Algebra.lean) |
| derivation 的逆元规则 | `Derivation.leibniz_inv`、`leibniz_div` | [RingTheory/Derivation/Basic.lean](../.lake/packages/mathlib/Mathlib/RingTheory/Derivation/Basic.lean) |
| 通用微分及其像的生成性质 | `KaehlerDifferential.D`、`span_range_derivation` | [RingTheory/Kaehler/Basic.lean](../.lake/packages/mathlib/Mathlib/RingTheory/Kaehler/Basic.lean) |
| 微分模为零的无分歧接口 | `Algebra.FormallyUnramified` | [RingTheory/Unramified/Basic.lean](../.lake/packages/mathlib/Mathlib/RingTheory/Unramified/Basic.lean) |
| 无分歧且 essentially finite type 的自由代数是有限生成模 | `Algebra.FormallyUnramified.finite_of_free` | [RingTheory/Unramified/Finite.lean](../.lake/packages/mathlib/Mathlib/RingTheory/Unramified/Finite.lean) |
| 有限维推出代数性 | `IsAlgebraic.of_finite` | [RingTheory/Algebraic/Integral.lean](../.lake/packages/mathlib/Mathlib/RingTheory/Algebraic/Integral.lean) |
| 沿代数同态传递代数性 | `IsAlgebraic.algHom`、`isAlgebraic_algHom_iff` | [RingTheory/Algebraic/Basic.lean](../.lake/packages/mathlib/Mathlib/RingTheory/Algebraic/Basic.lean) |
| 可计算谓词的有终止保证的最小搜索 | `Computable.find` | [Computability/RE.lean](../.lake/packages/mathlib/Mathlib/Computability/RE.lean) |

### 当前没有直接接上的基础设施

本地检索未找到适用于本文目的的实闭域量词消去、实代数数根隔离或半代数优化接口。[IsRealClosed/Basic.lean](../.lake/packages/mathlib/Mathlib/FieldTheory/IsRealClosed/Basic.lean) 目前主要定义实闭域并证明基本性质；其文档仍把实数、实代数数的相应实例列为 TODO。已有代数闭域的模型论结果不直接处理这里的实数序关系。

已有 `Polynomial.resultant` 基础设施，但这不等于已有一个可直接求解并隔离任意多元实多项式系统的算法。类似地，形式偏导 `MvPolynomial.pderiv` 与解析导数之间仍需为本项目建立桥接，不能仅凭名称相近省略这一层证明。

## 4. 待实现的代数性路线

### 4.1 先用有理坐标消掉约束

建议先以八个根块的总质量及各类型质量作为变量。块内每个根的权重等于块总质量除以块大小；块大小是正整数，因此变换系数有理。然后消去总质量等于一的线性约束，得到自由坐标上的

\[
f\in\mathbb Q[X_1,\ldots,X_n].
\]

需要实际证明：

1. 坐标映射与论文的 block-constant 可行权重互相对应。
2. `f` 的求值等于实际 `phi` 的求值。
3. 最优点各实际质量严格为正，故对应自由坐标点是可行域内点。
4. 论文在切空间上的曲率界，经过该有理线性坐标变换后，给出自由坐标 Hessian 的负定性，至少给出其行列式非零。

这里不应对原始全坐标 Hessian 直接使用负定性；总质量约束和块内相等约束必须先被准确消除或显式限制。

### 4.2 建议的泛型桥引理

以下是**待证明的数学规格**，不是当前已有 Lean 定理：

> 设 `F : Fin n → MvPolynomial (Fin n) ℚ`，`x : Fin n → ℝ`。若每个 `F i` 在 `x` 处求值为零，并且矩阵 `J i j = aeval x (pderiv j (F i))` 的行列式非零，则每个 `x i` 都满足 `IsAlgebraic ℚ (x i)`。

可使用暂定名称 `isAlgebraic_of_nonsingular_zero`。最初只证明 `ℚ → ℝ` 的版本即可，不必先扩大到最一般的基域与扩域。

推荐证明设计如下：

1. 令 `K = IntermediateField.adjoin ℚ (Set.range x)`，把各坐标和 Jacobian 条目提升到 `K`。
2. 取通用微分 `D : Derivation ℚ K Ω[K/ℚ]`。
3. 建立多元多项式的微分链式恒等式。由 `F i(x)=0` 得

   \[
   \sum_j J_{ij}\,D(x_j)=0.
   \]

4. 利用 Jacobian 在 `K` 中可逆，或其伴随矩阵恒等式，在线性模 `Ω[K/ℚ]` 上推出所有 `D(x_j)=0`。这一步的向量值在微分模中，需要有限和与标量乘法的实际证明。
5. 用 `IntermediateField.adjoin_induction`、加法/乘法规则及 `Derivation.leibniz_inv`，证明 `D` 在整个 `K` 上为零。
6. 用 `KaehlerDifferential.span_range_derivation` 得到 `Subsingleton Ω[K/ℚ]`，从而构造 `Algebra.FormallyUnramified ℚ K`。
7. `K` 由有限个坐标生成，所以通过 `fg_adjoin_of_finite` 与 `essFiniteType_iff` 得到 `Algebra.EssFiniteType ℚ K`。作为域上的向量空间，`K` 满足 `Module.Free ℚ K`。
8. 调用 `Algebra.FormallyUnramified.finite_of_free`，得到 `Module.Finite ℚ K`。再调用 `IsAlgebraic.of_finite`，并沿 `K →ₐ[ℚ] ℝ` 使用 `IsAlgebraic.algHom`。

这条路线没有引入新的公理或“量词消去正确性”假设。现成库承担的是通用微分、无分歧与有限维之间的代数基础；上面第 1–6 步的具体组装仍需完成。

### 4.3 应用于宏观优化器

在消元后的正内点最大值 `x*`，证明每个形式偏导求值为零。取

\[
F_i=\partial_i f.
\]

此时系统的 Jacobian 正是 `f` 的 Hessian。负曲率提供非奇异性，因此泛型桥给出自由坐标的代数性。有理仿射回代得到全部原始 `z*,y*` 的代数性。最大值 `B=f(x*)` 属于同一个有限扩域 `K`，因此也代数。

唯一性在整个优化定理中仍然重要，但这一步的代数性实际上利用的是驻点系统的非奇异性，并不需要建立通用的“唯一最大点必为代数点”定理。

## 5. 待实现的数值近似路线

### 5.1 最大值的有效近似

固定组合参数后，在 block mass 与类型质量组成的有理单纯形上枚举

\[
\left\{(j_1/N,\ldots,j_d/N): j_i\in\mathbb N,\ \sum_i j_i=N\right\}.
\]

计算 `Φ` 在该有限集合上的最大值 `B_N`。从有理多项式的有限系数表，可以构造单位立方体上的有理 Lipschitz 上界 `L`。配合单纯形格点逼近，可证明一个明确的误差界，例如

\[
0\le B-B_N\le C_d L/N,
\]

其中 `C_d` 来自选定的范数与取整方式，并需要在实际证明中明确给出。该常数不是本文已经核验的定理结果。

取显式的 `N(k)`，即可输出宽度不超过 `2^{-k}` 的有理区间。此步骤不需要最大点唯一。系数公分母与 `N^3` 清除后，扫描只比较整数。

### 5.2 最优坐标的有效近似

若 `N` 足够大，使 `B_N ≥ B-q^{-3}`，localization 把格点最大点和真实最大点放入同一个指定凸邻域。利用强凹性证明二次 gap 界

\[
B-f(x)\ge c'\|x-x^*\|^2
\]

后，可以把函数值误差转成坐标误差。这里 `c'>0` 必须是经过坐标变换后已证明的有效常数，不能不经核对直接沿用原始切空间中的 `1/4`。

这给出“输入精度，输出有理向量，并证明距离至多 `2^{-k}`”的自然接口。若还要求编码意义下的 `Computable` 或 `Primrec`，需要另证整数元组枚举、多项式求值、有限最大值选择及精度函数的可计算性。

旧 [PartitionCounts.lean](../TuranUniversality/Hypergraph/PartitionCounts.lean) 和 [FiniteProfileRounding.lean](../TuranUniversality/Density/FiniteProfileRounding.lean) 可复用作格点逼近的存在性工具。但后者的 `roundedCounts` 使用 `Classical.choose`，是 `noncomputable` 定义，不能直接作为近似算法。

### 5.3 不混淆三种输出

应分别标明以下完成层级：

- `IsAlgebraic ℚ B`：存在非零有理多项式在 `B` 处为零。
- 任意精度的有理近似及误差证明：有效地逼近 `B` 或最优坐标。
- 精确实代数数编码，例如多项式加有理隔离区间：还需要编码及隔离正确性等工作。

前两项可以沿本文路线独立完成。不能因为前两项已证，就宣称已经实现第三项，或已经调用了不存在的通用根隔离程序。

## 6. 固定参数 `q` 的有效选择

论文中的另一次 QE 使用是检查高分区域的坐标余量、ambiguity direction margin 和 block-constant Hessian 界，然后选择首个成功的偶数 `q`。这与证明 `B` 代数是独立任务。

### 推荐路线：显式常数与整数下界

把论文各个 `O(q^{-a})` 中的常数落实为由固定有限有理形式计算出的上界。每个严格不等式给出一个可检查的整数阈值，最终取这些阈值与组合参数限制的最大值，再向上取偶数。

例如，曲率误差需要一个实际证明过的有理上界 `C/q`，随后根据目标余量选择 `q`。本文不指定未经计算和证明的 `C` 或最终数字。这个证明任务的产物应是实际常数、实际阈值和对应 Lean 不等式证明。

### 若保留搜索路线

必须先给出有限证书格式、可执行检查器和检查器正确性，再证明充分大的参数具有能被接受的证书。`Computable.find` 只能在检查谓词已经证明可计算、并且搜索已有终止保证之后使用。

以下方式不构成有效算法：定义一个含任意实数全称量词的 `Good q`，然后用 `Classical.decide (Good q)` 搜索。此处的经典可判定实例不能替代可执行的实数公式判定器。

若仅从存在性证明选择一个固定自然数 `q`，可以得到某些非一致的“存在一个可计算函数”陈述；但这不等于已经实现论文所描述的首个成功参数搜索。交付时应区分这两个层级。

## 7. `B` 与 halting 相位权重的区别

本路线的有理系数对象是与输入 `β` 无关的 unmarked 多项式 `Φ`。它的最优坐标及 `B` 是固定基准，因此可进一步支撑 V5 中固定基准密度的代数性；悬挂密度的代数性传递已有独立接口。

对于含参数

\[
\ell=\pi(P_\beta)/6
\]

的 completed score `P_ℓ`，该参数一般只作为实数处理。即使其最大点唯一，也不能据此断言其坐标对 `ℚ` 代数。本文路线不证明所有 halting 相位的最优权重代数，也不需要把这个额外结论加入 V5 固定基准的证明。

## 8. 建议的实施顺序与验收条件

1. 复用实际 `RootScalar`，建立有理多项式表示及有理约束消元。
2. 完成 block averaging、global localization、正内点性和局部强凹性；所有全局最大点进入同一凸邻域的条件必须显式保留。
3. 独立实现并审计 `isAlgebraic_of_nonsingular_zero` 一类泛型桥，不要求该模块依赖 root-code 细节。
4. 用实际驻点系统与 Hessian 非退化性，推出 unmarked 最优坐标及 `B` 代数。
5. 以显式有理误差常数完成有效 `q` 选择。
6. 按需要补充有理格点近似、编码可计算性，以及更强的精确代数数表示。

每一步都应以实际 theorem statement、真实编译结果与公理审计为完成依据。本文仅确定了可复用的库基础与具体证明方向，不把这些后续任务视为已完成的形式化结果。
