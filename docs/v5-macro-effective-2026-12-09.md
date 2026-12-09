# V5 三均匀形式化：带指定误差的宏观最优点与最大值计算

日期：2026-12-09。分支：`v5-common-frame-continuation`。

本轮起点：`179fd258cc258770b348e068a4b9c38f339a3a84`。

## 1. 本轮已经完成什么

现在有了一个实际可执行的 Lean 程序：给定有限宏观数据、坐标枚举及自然数精度 `k`，它用有限次有理数计算返回概率权重 `p_k` 和有理数 `b_k`。在此前已经明确的参数阈值下，Lean 证明

\[
\forall a,\quad |p^*_a-(p_k)_a|\le 2^{-k},
\qquad |B-b_k|\le 2^{-k},
\]

其中 `p* = S.maximumWeights` 是实际宏观多项式的唯一最大点，`B = S.macroMaximum` 是实际最大值。程序还返回两个具有有理端点的区间，分别包含 `B` 和 `6B`，宽度均不超过 `2⁻ᵏ`。

最大值的区间保证比坐标保证需要的条件更少：只要求每个非空根块至少含 8 个根，用于平均化不降低分数；不要求唯一性，也不要求全部局部化与曲率阈值。坐标保证沿用上一轮的全部明确阈值，没有增加新的大小条件。

这一轮补上了此前尚未完成的“有效数值计算”：结合上一轮的代数性，宏观最优点及最大值现在既已证明代数，也有按指定误差产生有理近似的程序。稿件 `thm:v8-gain-macro` 中的宏观优化部分由此得到进一步落实。完整 V5 Theorem 1.3 的组合构造与分类仍未完成；Theorem 1.4 继续排除；Theorem 9.1 的四项已完成结论保持不变。

## 2. 程序输入与输出

主入口位于 `TuranUniversality/StructuralThree/MacroEffectiveApproximation.lean`。

程序输入如下：

- 实际有限 `ScalarData Roots Kinds Modules`，包含已经使用的根码、根块及模块数据。
- 根坐标与类型坐标的显式列表 `verts : List (Roots ⊕ Kinds)`，以及它覆盖所有坐标的证明。列表允许重复，只会增加冗余搜索。
- 一个显式坐标 `a₀ : Roots ⊕ Kinds`。它使搜索定义为总函数；已证明候选集非空，所以搜索不会使用备用点。
- 自然数精度 `k`。

| 可执行接口 | 输出 |
| --- | --- |
| `approximationDenominator` | 从实际多项式系数和 `k` 算出的正整数网格分母 |
| `approximateWeights` | 根块内等权、非负、总质量为 1 的有理权重 |
| `approximateValue` | 上述权重的精确有理分数 |
| `approximateValueInterval` | 包含 `B` 的有理区间 |
| `approximateNormalizedValueInterval` | 包含 `6B` 的有理区间 |

算法不读取未知的真实最大点、最大值或局部化参数 `ε`。这些实数对象只出现在正确性定理和证明中。普通 `def` 的运行路径由有限列表、有限集合、自然数运算、有理数运算及有理数大小比较组成。

`N` 是平均化前搜索网格的分母。根块平均后，最终权重的分母可能还包含根块大小因子；不声称最终权重仍全部属于原来的 `1/N` 网格。

## 3. 明确的误差常数与精度预算

沿用已经证明与实际分数完全相等的有理单项式数据，写成

\[
\Phi(p)=\sum_t c_t\prod_{a\in M_t}p_a,
\qquad c_t\in\mathbb Q.
\]

`M_t` 是变量多重集，重复变量按出现次数计数。因此平方项、负系数和重复单项式均被正确处理。程序直接计算

\[
C=\sum_t |c_t|\,|M_t|\in\mathbb Q_{\ge0}.
\]

对于两个概率权重，如果每个坐标之差的绝对值不超过 `δ`，则有实际分数估计

\[
|\Phi(p)-\Phi(r)|\le C\delta.
\]

这是 `RationalPolynomialBounds.eval_sub_eval_abs_le` 与 `ScalarData.jointPhi_abs_sub_le` 的内容。证明在 `[0,1]` 上逐个替换乘积中的因子，再对所有单项式求和；没有把连续性模或 Lipschitz 常数作为输入假设。

设根数为 `q`，请求精度为 `k`。程序选择

\[
N=1+\left\lceil C\bigl(q^3+8\cdot4^k\bigr)\right\rceil_{\mathbb N}.
\]

因此总有 `N > 0`。精度预算模块实际证明了

\[
\frac{C}{N}\le q^{-3}\quad(q>0),\qquad
\frac{8C}{N}\le 2^{-2k},\qquad
\frac{6C}{N}\le 2^{-k}.
\]

第一个界确保可以应用此前的近最大点稳定性；第二个界控制权重坐标误差；第三个界保证归一化数值 `6B` 仍达到同一个请求精度。`q = 0` 不妨碍最大值区间算法及其证明；坐标定理的已有阈值自动推出 `q > 0`。

## 4. 有限网格搜索确实接近真实最大值

网格由所有整数计数向量构成：

\[
d_a\in\{0,\ldots,N\},\qquad \sum_a d_a=N,
\qquad r_a=d_a/N.
\]

`SimplexGrid.counts` 通过有限列表的笛卡尔积枚举计数，再按总和条件筛选。`mem_counts_iff` 证明枚举与上述数学条件完全一致；`points_probability` 证明候选都是概率权重。

`SimplexGrid.exists_near` 复用已有的整数舍入定理：任意实概率权重都存在网格点，使每个坐标误差至多 `1/N`，同时精确保持总质量为 1。这里没有额外的坐标数因子。

程序用精确有理分数 `phiTerms.evalRat` 比较所有候选，并返回最大者 `r_N`。由网格覆盖、实际分数误差界及搜索最大性，得到

\[
0\le B-\Phi(r_N)\le C/N.
\]

证明中可以给真实最大点选取一个附近网格点，以证明搜索结果足够好；程序本身并不计算或读取这个真实最大点。这一区别由可执行定义及其调用关系直接体现。

## 5. 有理根块平均与有理区间

为了应用已有的宏观稳定性定理，程序对每个实际根块做有理平均，并保留类型坐标，得到 `p_k`。这一平均保持非负性及总质量，且结果根块内等权；这些性质不要求根块大小至少为 8。

当每个非空根块大小至少为 8 时，已有的真实平均化定理保证分数不降。新模块证明有理平均转成实数后与此前的实际平均完全相等，因此

\[
0\le B-\Phi(p_k)\le C/N.
\]

程序精确计算 `b_k = Φ(p_k) ∈ ℚ`，并返回

\[
I_k=[b_k,b_k+C/N],\qquad
J_k=[6b_k,6b_k+6C/N].
\]

两组端点均由有理数运算得到。`approximateValueInterval_spec` 证明 `B ∈ I_k` 及区间宽度至多 `2⁻ᵏ`；`approximateNormalizedValueInterval_spec` 独立使用 `6C/N` 的精度预算，证明 `6B ∈ J_k` 及同样的宽度界。

这些是包含目标值的区间保证。没有使用浮点近似来判断候选大小，也没有把未证的数值输出当成证据。

## 6. 从分数误差得到坐标误差

最终入口为 `ScalarData.approximateWeights_coordinate_error`。它首先由已证明的分数误差得到

\[
B-\Phi(p_k)\le C/N\le q^{-3},
\]

因此 `p_k` 满足此前近最大值稳定性定理的门槛。其概率条件和根块内等权条件也已经由算法证明，不作为额外的未知性质输入。

调用 `MacroStability.distance_sq_le_gap_near_maximum` 得到

\[
\sum_a(p^*_a-(p_k)_a)^2
\le8(B-\Phi(p_k))
\le8C/N
\le2^{-2k}.
\]

每个坐标差的平方不超过该非负平方和，所以

\[
\forall a,\quad |p^*_a-(p_k)_a|\le2^{-k}.
\]

这正是已证明的逐坐标、任意请求精度的误差保证。

### 坐标定理沿用的全部条件

记根数、类型数、模块数分别为 `q, m, h`，每个模块根纤维大小至多 `L`。沿用

\[
C_{\rm ref}=m^3+m^2+m+hLm^2,\quad C_0=C_{\rm ref}+1,\quad C_1=2+hL,
\]

\[
H=1+2(C_0+C_1)/\varepsilon,\qquad D=C_0+C_1H^2.
\]

条件为

\[
m>0,\quad0<\varepsilon\le1/6,\quad\varepsilon m\ge2,
\]

\[
q\ge16C_{\rm ref},\quad\varepsilon q\ge3456,\quad
\varepsilon^3q\ge6144(hL)^4,
\]

\[
256(64D+2H^2)<q,\qquad256(64D+4D/m)<q,
\]

\[
q\ge64m+16,\qquad q\ge4h(m+1)(5L+m),
\]

以及每个非空根块至少含 8 个根。这里的 `C_ref` 与用于选择搜索分母的实际系数常数 `C` 是不同的量。`ε` 可以是实数；它仅参与这些正确性条件，不参与程序执行，也没有新增自动判定这些条件的程序。

## 7. 模块与验证记录

本轮新增 6 个模块、62 条公开定理、78 个公开声明：

| 模块 | 内容 |
| --- | --- |
| `RationalPolynomialBounds.lean` | 从有理单项式数据计算并证明统一误差常数 |
| `SimplexGrid.lean` | 实际有限网格枚举、有理最大化及任意概率点的覆盖 |
| `RationalRootAveraging.lean` | 实际根块上的可执行有理平均及实数分数连接 |
| `PrecisionBudget.lean` | 显式整数分母及坐标、原值、归一化数值的精度预算 |
| `MacroGridApproximation.lean` | 实际搜索及平均后的宏观最大值误差 |
| `MacroEffectiveApproximation.lean` | 按指定精度返回权重、最大值及包含区间的最终接口 |

三均匀部分累计 **60 个模块、530 条公开定理、659 个公开声明**。659/659 声明均重新检查公理依赖，完整覆盖此前 581 个声明，只使用标准 `propext`、`Classical.choice`、`Quot.sound` 的子集。

三均匀与升阶入口联合构建成功，共 **3441 个 Lake jobs**，包括缓存重放。源码策略检查覆盖 **544 个 Lean 文件**；新模块没有新增警告，旧依赖仍有既存 linter 警告。

此前 54 个三均匀源码模块、53 个升阶源码模块、工具链、依赖锁定版本、旧 Challenge/Solution 及 Comparator 配置均保持不变。联合新开发部分累计 113 个模块、900 条公开定理；升阶的 447 个声明保留此前审计记录，与本轮三均匀审计合计 1106 个公开声明。这里没有将此前升阶公理审计表述为本轮重新执行。

实际运行检查使用多项式 `x₀²x₁`、两个非负坐标总质量为 1、分母 `N = 6`。程序枚举 7 个网格点，返回 `(2/3, 1/3)`，精确分数为 `4/27`。另一个实际运行检查给出 `denominator (1/3) 12 3 = 748`。这些小例子检查可执行路径；通用误差结论由上述 Lean 定理证明。实际检查源码和输出保存在验证目录的 `execution-checks.md`。

Lean 仍固定为 `v4.35.0-rc2`，mathlib revision 为
`065356127b1dc0016f66b7283ce0ce2c4055aa55`。主要复核命令为：

```sh
lake exe cache get
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
lake env lean V5ThreeAxioms.lean
python3 scripts/check-lean-sources.py
```

验证目录为 `docs/verification/v5-macro-effective-2026-12-09/`，包含构建日志、公理审计日志、全部声明清单、源文件哈希、带自检的审计程序和机器可读结果。没有新增证明占位、自定义公理或 `native_decide`；旧 V4 `Challenge.lean` 的三处陈述比较占位保持原样。本轮没有重新运行 Palomar Comparator 或独立内核重放，也没有向远程 GitHub 推送。

## 8. 当前完成范围与后续主线

稿件对可计算实数的解释是：能够按指定误差给出有效的有理近似。当前程序和误差定理实现了这一数值意义的有效计算，且与上一轮代数性结果作用于同一个实际宏观对象。

以下更强的结果没有在本轮声称完成：最小多项式及代数根隔离表示、把全部有限输入编码为自然数后的新 `Primrec` 或 `Partialrec` 编译器定理，以及实用运行速度或复杂度保证。当前方法是有限穷举，搜索规模会很大。

`B` 和 `6B` 在这里仍是实际宏观最大值及其归一化数值。要把结果用于完整 V5 Theorem 1.3，还需完成具体根码族与因果语法、目标合法图到兼容数据的提取、从目标禁图性质推出统一内层间隙、模糊质量消除、零缺陷分析、两相结构分类及原顶点编辑稳定性，然后与已经完成的升阶结论接合。

下一步应回到这些组合结构连接，优先处理局部化之后的模糊质量消除及等号情形，使现有宏观优化结论能够用于实际极值图的结构判定。
