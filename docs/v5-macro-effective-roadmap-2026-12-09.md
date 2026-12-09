# 下一步：实际宏观最优点的有效近似

这是下一轮的实施路线。**本文件中的网格误差、精度选择和有效优化结论尚未形式化，不属于本轮已完成的定理。** 当前已完成内容见 `v5-macro-algebraicity-2026-12-09.md`。

## 已核实可复用的源码

| 环节 | 现有接口 | 源码 |
| --- | --- | --- |
| 精确有理分数 | `RationalPolynomialData.evalRat`、`ScalarData.phiTerms_evalRat_cast` | `TuranUniversality/StructuralThree/MacroPolynomial.lean` |
| 保持总量的舍入 | `PartitionRounding.exists_floor_ceil_counts`、`floor_ceil_count_error` | `TuranUniversality/Hypergraph/PartitionCounts.lean` |
| 有限函数枚举 | `List.pi`、`List.mem_pi` | mathlib `Mathlib/Data/List/Pi.lean` |
| 有限有理最大值搜索 | `List.argmax`、`argmax_mem`、`le_of_mem_argmax`、`argmax_eq_none` | mathlib `Mathlib/Data/List/MinMax.lean` |
| 根块平均 | `phi_le_averageRoots`、`rootMass_averageRoots`、`averageRoots_nonneg`、`averageRoots_blockConstant` | `TuranUniversality/StructuralThree/RootAveraging.lean` |
| 从分数到坐标误差 | `distance_sq_le_gap_near_maximum` | `TuranUniversality/StructuralThree/MacroStability.lean` |

本次检查的 mathlib revision 是 `065356127b1dc0016f66b7283ce0ce2c4055aa55`。

## 1. 单项式误差常数

对有限有理单项式数据 $T$，定义可计算的有理常数

\[
C_T=\sum_{(c,m)\in T}|c|\,|m|.
\]

$m$ 是变量多重集，故重复变量按重数计算。拟用多重集归纳和乘积差分解证明：若 $p_i,q_i\in[0,1]$ 且 $|p_i-q_i|\le\delta$，则

\[
|\operatorname{eval}_T(p)-\operatorname{eval}_T(q)|\le C_T\delta.
\]

这样无需预先合并重复单项式或证明所有项恰好三次；该界直接适用于当前 `phiTerms`。

## 2. 全单纯形网格与真实有限搜索

对 $N>0$ 枚举所有整数向量 $a_i\in\{0,\ldots,N\}$ 且 $\sum_i a_i=N$，形成概率网格

\[
G_N=\{a/N:\sum_i a_i=N\}.
\]

算法用精确有理数比较，在有限列表中取分数最大的点 $a_N$。现有 floor/ceil 舍入用于正确性证明：真实最大点附近存在逐坐标误差不超过 $1/N$ 的网格点。算法不需要已知最大点坐标。

拟由此证明

\[
0\le B-\Phi(a_N)\le C_T/N.
\]

## 3. 平均化与位置误差

网格点未必根块内等权。对每个根块作精确有理平均，类型坐标不变，得到 $\bar a_N$。需证明这个有理函数转换到实数后等于现有 `averageRoots`，随后复用概率保持、块内恒定和分数不下降。

在现有条件下，预期得到

\[
0\le B-\Phi(\bar a_N)\le C_T/N.
\]

当 $C_T/N\le q^{-3}$ 时，已有稳定性入口给出

\[
\|\bar a_N-p^*\|_2^2\le8C_T/N.
\]

可尝试的显式精度选择是

\[
N(k)=1+\left\lceil C_T(q^3+8\cdot4^k)\right\rceil_{\mathbb N}.
\]

它只依赖有限输入和精度参数，目标是推出每个坐标误差不超过 $2^{-k}$，同时给出有理包围区间

\[
\Phi(\bar a_N)\le B\le\Phi(\bar a_N)+C_T/N.
\]

此处所有组合后的误差和取整细节都仍需 Lean 证明。最大值近似不需要代数性；最优点坐标近似使用已有定量稳定性。

## 4. 执行数据与范围

`Finset.toList` 经由使用 choice 的 `Multiset.toList`，不能直接用于可执行枚举。应在显式 `Fin n` 编号上用 `List.finRange` 与 `List.pi`，或者接收一个实际覆盖载体的可执行列表；带可计算全序的载体也可使用 `Finset.sort`。

建议三个模块分别负责有限多项式误差界、有理单纯形网格、实际宏观近似的接合。搜索规模可以很大，第一目标是带证明的可计算近似。编码后的 `Primrec` 性质、实际计算效率，以及最小多项式和根隔离输出均是更强的规格，需要单独证明。
