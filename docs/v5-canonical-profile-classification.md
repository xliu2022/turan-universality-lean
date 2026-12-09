# Canonical suspension：完整 profile 误差界与 canonical 层分类

> 历史阶段记录：后续已完成 Theorem 9.1 四项结论的 Lean 证明。最新状态及验证范围见 [结构悬挂总报告](v5-structural-suspension-2026-12-09.md)。下文的“待完成”仅描述当时状态。

## 状态与范围

这是 2026-12-09（Asia/Shanghai）的续作证明设计。stage2 源码归档当前尚未恢复；下文关于 stage2
结果的引用依据上一轮已完成工作的记录，不能当作对当前文件的重新编译验证。
旧 V4 仓库接口已通过只读 GitHub 文件访问及恢复后的本地源码核实，固定基线为
`173becc4c553aaa344e7890b31d088533cd36db8`。

本轮新增的 `Density/WeightedHomWeightDistance.lean` 已在该旧基线上使用
Lean 4.35.0-rc2 实际编译成功（exit 0，无 warnings）。下文的 canonical
分类仍是完整数学证明设计，尚未宣称已完成其 Lean 实现。

目标先闭合 **canonical 加权极值空间** 的分类：

\[
 E_{\mathrm{can}}(F,s)=\Sigma_s(E(F)).
\]

这里左侧是 canonical 有限图的概率加权 profile 的闭包中达到最优 edge coordinate
的点。它不是所有 `canonicalFamily`-free 有限图生成的整个极值空间。后一个空间
是否等于前者，仍需要 arbitrary-free 图的 degree/edit stability 或对应逼近定理。

## 1. 记号与 normalization

固定 `s : ℕ`，令 `r=s+3`。输入有限 3-graph 族为 `F`，每个成员有边；记

\[
 \mu=\pi(F),\qquad b=\mu/6,\qquad
 \kappa=27/r^r,\qquad \Lambda=\kappa b.
\]

下面的 canonical 分类证明只需要 `μ>0`；手稿中的 `μ≥μ₀>3/4` 当然足够。
`3/4` 阈值用于正 tetrahedron 框架和恢复公式，并不是本节 compactness
分类的输入。

令 `G` 是有限顶点集 `V` 上的 canonical `r`-graph，固定其实际角色分配 `θ`。
设根类为 `Rᵢ`、data 类为 `D`，`J` 是 **G 实际边的投影 data 3-graph**。
记 `Ĝ` 为该实际投影图的完整 suspension product，故

\[
 G\subseteq\widehat G,\qquad J\text{ is }F\text{-hom-free}.
\]

给定概率权 `x : V → ℝ`，定义

\[
 y_i=\sum_{v\in R_i}x_v,\qquad t=\sum_{v\in D}x_v,
 \qquad t+\sum_i y_i=1.
\]

当 `t>0` 时，真实 data 顶点上的归一化权为 `a_v=x_v/t`，是概率权。
使用 `λ_x(G)=G.edgePolynomial x`，而不是除以 binomial 系数的有限阶密度。
普通 hom-edge coordinate 恰好是 `r! λ_x(G)`；内层为 `6 λ_a(J)`。

对于外层测试 `A`，写 `m=v(A)`、`q=e(A)`，并定义

\[
 \Delta=\sum_{i<s}|y_i-1/r|+|t-3/r|,
 \qquad \varepsilon=\lambda_x(\widehat G)-\lambda_x(G)\ge0.
\]

## 2. 有限完成图的精确 quotient identity

把每个根类 collapse 为一个根点，保留每个实际 data 顶点。所得映射是

\[
 c:V\longrightarrow\operatorname{Fin}(s)\sqcup D,
 \qquad c(v)=i\ (v\in R_i),\quad c(v)=v\ (v\in D).
\]

必须证明或复用真实图等式

\[
 \widehat G=(J.\mathrm{suspension}(s)).\mathrm{inverseImage}(c).
\]

于是旧 `weightedHomDensity_inverseImage` 给出，对 **任意** 有限测试 `A`，

\[
 t_x(A,\widehat G)=t_p(A,S*J),
 \quad p(i)=y_i,\quad p(v)=t a_v=x_v\ (v\in D).
\]

这是真正有限和恒等式，不是极限近似。`c` 不必全局单射；inverse-image hom
定理已经正确处理边内碰撞和边外允许的重复。它适用于有孤点或无边的测试。

实现时也可沿用 stage2 的整个原载集版本 `projectedData G θ`：其根角色顶点都是
孤点，data 权在根角色处为零。先在 `Fin s ⊕ V` 上调用已有 `roleMap θ`
及 inverse-image 恒等式，再用 `weightedHomDensity_zero_extension` 与实际
`dataGraph` 的 profile 对接。不要把 canonical 存在性见证中可能有额外边的内图
偷偷当成实际 projected data graph。

## 3. 权重 L1 误差：精确常数 m

对同一有限宿主 `H`、两组概率权 `p,p*`，一般有限采样不等式为

\[
 |t_p(A,H)-t_{p^*}(A,H)|
 \le m\sum_v|p_v-p^*_v|.
\]

足够先证明更通用的有限 product-distribution 界：

\[
 \sum_{f:V(A)\to V(H)}
 \left|\prod_u p_{f(u)}-\prod_u p^*_{f(u)}\right|
 \le m\sum_v|p_v-p^*_v|.
\]

实际 Lean 实现使用公共子权：令 `z_v=min(p_v,p*_v)`，`c=∑z_v`，则
`0≤c≤1`，且 `∑|p_v-p*_v|=2(1-c)`。每个样本映射上，`∏z` 同时不大于
`∏p` 和 `∏p*`，所以 product laws 的 L1 距离至多 `2(1-c^m)`。由
`1-c^m≤m(1-c)` 得到上界。乘上绝对值至多 1 的测试函数并求和，即得
weightedMean 版本；homIndicator 是其直接特例。这个常数与宿主顶点数无关。

本轮已编译的公开接口为：

```lean
Density.productWeight_l1_le
Density.weightedMean_weights_abs_sub_le
RGraph.weightedHomDensity_weights_abs_sub_le
```

对本节 quotient 宿主，平衡权取

\[
 p^*(i)=1/r,\qquad p^*(v)=(3/r)a_v.
\]

它是概率权，并且有 **精确** L1 恒等式

\[
 \begin{aligned}
 \sum_{z\in\operatorname{Fin}(s)\sqcup D}|p_z-p^*_z|
 &=\sum_i|y_i-1/r|+\sum_{v\in D}|(t-3/r)a_v|\\
 &=\sum_i|y_i-1/r|+|t-3/r|=\Delta.
 \end{aligned}
\]

结合 stage2 的 `suspensionProfile_weighted`，得到

\[
 \boxed{\left|t_x(A,\widehat G)-
       \Sigma_s(\operatorname{weightedProfile}(J,a))(A)\right|
       \le m\Delta.}
\]

使用 quotient 权重有实际好处：不需要除以任何 root 类的质量，根类为空或权重为零
均允许。唯一的归一化条件是 `t>0`。

## 4. 加入真实 completion error

旧 `weightedHomDensity_sub_bounds` 对 `G⊆Ĝ` 给出

\[
 0\le t_x(A,\widehat G)-t_x(A,G)
 \le r!\,q\,[\lambda_x(\widehat G)-\lambda_x(G)].
\]

三角不等式因而给出所需完整误差界：

\[
 \boxed{\left|t_x(A,G)-
       \Sigma_s(\operatorname{weightedProfile}(J,a))(A)\right|
       \le m\Delta+r!\,q\,\varepsilon.}
\]

若把 completion error 定义成 normalized edge-coordinate deficit
`δ=r! ε`，最后一项就是 `q δ`。普通均匀权 `x=1/|V|` 时，

\[
 r!\,q\,\varepsilon
 =r!\,q\,|E(\widehat G)\setminus E(G)|/|V|^r.
\]

本界没有碰撞误差、`O(1/n)` 项或最大原子质量条件。
孤点通过概率权的总和 1 自动处理，不需要在这里删除孤点。

## 5. Canonical 近最优序列的全 profile 比较

允许有限载集 `V_n` 随 `n` 变化。给定实际 canonical 图 `G_n`、固定presentation
`θ_n` 和概率权 `x_n`，假设

\[
 \lambda_{x_n}(G_n)\longrightarrow\Lambda.
\]

注意：stage2 `canonical_finite_recovery` 是 **uniform weighting** 的恢复定理，
不能直接用于这里的任意概率权。这里应调用 `suspension_near_optimal` 的任意实数
质量版本，并用实际 completion 的 polynomial factorization 提供其输入，从而推出：

\[
 y_{i,n}\to1/r,\quad t_n\to3/r,\quad
 \lambda_{a_n}(J_n)\to\mu/6,\quad \varepsilon_n\to0.
\]

具体地，真实的密度夹逼为

\[
 \lambda_{x_n}(G_n)
 \le t_n^3\Bigl(\prod_i y_{i,n}\Bigr)\lambda_{a_n}(J_n)
 \le t_n^3\Bigl(\prod_i y_{i,n}\Bigr)(\mu/6)
 \le\Lambda.
\]

为了在最初可能有 `t_n=0` 的项上也应用该数值定理，可先把 `normalizedData`
按 Lean 实数除法定义为 data 权除以 `t_n`；在 `t_n=0` 时它恒为零，内层
edgePolynomial 也为零。非负性及 data 总质量为零保证原 data 权逐点为零，故
completion factorization 仍成立，且内层上界 `0≤μ/6` 成立。在 `t_n>0` 时，
归一化权才是概率权，内层上界由实际 `F`-hom-freeness 与变分上界给出。
这样 `suspension_near_optimal` 的每一项假设均来自已证明的有限恒等式/不等式，
没有预先假设需要推出的质量平衡、data近极值或completion误差趋零。

### data 质量为零的初始项

由于 `3/r>0`，`t_n>0` 最终成立。对序列选 `N` 并改用 `n↦n+N`，使所有剩余项
都可使用真实 data 的概率权 `a_n`。各极限通过 `tendsto_add_atTop_nat N` 保持。
无需对空 data subtype 编造概率权，也无需要求从第 0 项开始就有正 data 质量。
得到最终正性后，再把数值推导中使用的 full-carrier data 权与真实 `dataGraph`
上的概率权及 profile 通过零延拓/限制恒等式识别。

令 `U_n=weightedProfile J_n a_n`。逐坐标误差界的右侧趋零，因此

\[
 \forall A,\quad t_{x_n}(A,G_n)-\Sigma_s(U_n)(A)\longrightarrow0.
\]

若 `weightedProfile G_n x_n → W`，那么 `Σ_s(U_n)→W`。证明按
`tendsto_pi_nhds` 展开即可；不要求宿主载集固定。

## 6. Canonical 加权极值空间的完整分类

定义

```lean
def canonicalGraphClass (F : Finset (FiniteGraph 3)) (s : ℕ) :=
  fun G : FiniteGraph (s + 3) => Canonical F G.2

def canonicalWeightedExtremalProfiles (F : Finset (FiniteGraph 3)) (s : ℕ) :=
  SetFamily.weightedExtremalProfiles (canonicalGraphClass F s)
    (27 / (s + 3 : ℝ) ^ (s + 3) * (familyTuranDensity F / 6))
```

其中 `weightedExtremalProfiles C Λ` 的现有定义是
`closure (weightedClassProfiles C) ∩ {W | W(edgeTest r)=r!Λ}`。

### 6.1 逆向包含：canonical 极值点属于 suspension image

取 `W∈E_can`。旧 `SetFamily.exists_weighted_sequence` 给出真正的 canonical
有限加权逼近 `weightedProfile G_n x_n→W`。

1. 在 `edgeTest r` 坐标求极限，再除以非零 `r!`，得到 `λ_xn(G_n)→Λ`。
2. 应用第 5 节，得到实际 data profiles `U_n`，其 edge 坐标趋于 `μ`，且
   `Σ_s(U_n)→W`。
3. 因 `J_n` 真正 `F`-hom-free、`a_n` 真正概率权，
   `U_n∈freeLimitProfiles F`。这里可以直接证明 forbidden 坐标全零，或用
   `closure_homFreeProfiles`。
4. `freeLimitProfiles F` 紧，旧 `isCompact_freeLimitProfiles(...).tendsto_subseq`
   给出严格递增子列 `φ` 和 `U_n[φ]→U`，其中 `U∈freeLimitProfiles F`。
5. edge 极限唯一给 `U(edgeTest 3)=μ`，所以 `U∈E(F)`。
6. `continuous_suspensionProfile` 给 `Σ_s(U_n[φ])→Σ_s(U)`。
   另一个极限是 `W`，由 profile 空间的 Hausdorff 性得 `W=Σ_s(U)`。

没有使用 suspension image exhaustion、全局 inverse 或 tetrahedron 正性。

### 6.2 正向包含：suspension image 属于 canonical 加权闭包

这一步不能只引用 `Σ(E(F))⊆E(canonicalFamily F s extra)`，因为后者的目标空间更大。
需要直接进入 canonical 加权闭包。

1. 任意实际有限 `F`-hom-free `J` 的 `J.suspension s` 是 canonical；
   stage2 已有 `BaseAdmissible.suspension` 与 `canonical_of_baseAdmissible`。
2. 平衡权是概率权。对有限 `J,a`，精确兼容式给
   `Σ_s(weightedProfile J a)=weightedProfile (J.suspension s) (balancedWeights s a)`。
3. 用 `FiniteGraph.ofRGraph` 重标号，将右侧放入
   `weightedClassProfiles (canonicalGraphClass F s)`。旧
   `Structural.CanonicalProfiles.weightedProfile_mem` 的证明可作为短范本，
   不应直接引入其具体 old compiled 类型。
4. `closure_homFreeProfiles F`、连续性及目标闭包的闭性，把此包含推广到所有
   `U∈freeLimitProfiles F`。
5. 对 `U∈E(F)`，已证明的 `suspensionProfile_edge` 给
   `Σ_s(U)(edgeTest r) = 27 r!/(6 r^r) μ = r!Λ`。

所以 `Σ_s(E(F))⊆E_can`。与上一方向合并得到准确的集合等式。

## 7. 已核实的旧 API 与建议新模块

以下链接均指向旧固定基线，不代表 stage2 已恢复。

| 旧文件 | 已核实接口 | 本证明用途 |
| --- | --- | --- |
| [WeightedHomPushforward](https://github.com/xliu2022/turan-universality-lean/blob/173becc4c553aaa344e7890b31d088533cd36db8/TuranUniversality/Density/WeightedHomPushforward.lean) | `RGraph.weightedHomDensity_inverseImage`、`Density.pushforwardWeight_probability` | 完成图 collapse 的精确全坐标公式 |
| [WeightedHomCoupling](https://github.com/xliu2022/turan-universality-lean/blob/173becc4c553aaa344e7890b31d088533cd36db8/TuranUniversality/Density/WeightedHomCoupling.lean) | `weightedHomDensity_sub_bounds`、`weightedHomDensity_abs_sub_le` | completion / symmetric edit error；系数是 `r! * A.edges.card` |
| [WeightedHomConvergence](https://github.com/xliu2022/turan-universality-lean/blob/173becc4c553aaa344e7890b31d088533cd36db8/TuranUniversality/Density/WeightedHomConvergence.lean) | `weightedHomDensity_sub_tendsto_zero_of_completion`、`..._of_mismatch` | 已允许随序列变化的有限载集 |
| [ExtremalProfiles](https://github.com/xliu2022/turan-universality-lean/blob/173becc4c553aaa344e7890b31d088533cd36db8/TuranUniversality/Structural/ExtremalProfiles.lean) | `exists_weighted_sequence`、`closure_homFreeProfiles`、`isCompact_freeLimitProfiles` | 真正有限逼近、内层自由空间紧性 |
| [CanonicalProfiles](https://github.com/xliu2022/turan-universality-lean/blob/173becc4c553aaa344e7890b31d088533cd36db8/TuranUniversality/Structural/CanonicalProfiles.lean) | `weightedProfile_mem`、`exists_compiled_sequence` 的证明结构 | finite relabel 与从极值闭包取近最优有限序列的参考；不直接套其old compiled具体类型 |
| [PhaseExhaustion](https://github.com/xliu2022/turan-universality-lean/blob/173becc4c553aaa344e7890b31d088533cd36db8/TuranUniversality/Structural/PhaseExhaustion.lean) | `compiled_limit_is_phase` 中的紧子列论证 | 只复用 compact subsequence 的证明模式，无需旧phase/collision机制 |

建议新增顺序：

1. **已完成并编译：** `Density/WeightedHomWeightDistance.lean`，证明 product
   weights 的 L1 界、一般 bounded `weightedMean` 的权重误差、homDensity 特例。
2. stage2 恢复后，`StructuralSuspension/CanonicalProfileCoupling.lean`：精确 quotient
   profile、L1 距离恒等式、明确的 `mΔ+r!qε` 界、varying-carrier 收敛。
3. `StructuralSuspension/CanonicalProfileClassification.lean`：两个方向的闭包论证和
   `canonicalWeightedExtremalProfiles = suspensionProfile s '' extremalProfiles F`。

实现时必须保留的边界：实际 projected data graph；data质量最终正之后才归一化；
源测试无需无孤点条件；不同宿主载集不影响统一常数；canonical层分类不替代
arbitrary-free 图的稳定性和整个外层极值空间的满射性。
