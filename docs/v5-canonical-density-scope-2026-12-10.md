# V5 canonical 类、有限禁图与普通密度：数学范围审查

日期：2026-12-10（北京时间）。

本轮基线为 `547c0d1fa04e5e1ff309e4b0b573f5c71e226fac`。核对原稿为 [turan_universality_V5.tex](../source/turan_universality_V5.tex)，SHA-256 为 `9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。本报告重点核对 `def:v12-canonical-class`、`prop:v12-root-elimination`、`lem:direct-canonical-family`，并检查本轮普通图、权重和实际归约的连接范围。

**本轮已证明：对给定的有限实际根标记图族，构造其普通 canonical 禁图族，并把该族的普通 Turán 密度精确识别为合法模型实际加权上确界的六倍。** 这个结论已经实例化到给定的内层图、代码表和有限正规则表；上确界由实际模型定义，不是另行假定的数值。

**尚未完成的是这个实际上确界与原稿数值公式 \(F\) 的相等，以及论文的具体机器代码和规则输入。** 因而不能把本轮密度等式解释为完整的加强版 Theorem 1.3。Theorem 1.4 继续排除。

本文审查陈述及证明之间的数学对应，不替代完整构建、公理依赖审计或独立内核复核。下文所称“本轮已证明”以相应 Lean 源码为准；本轮整体核验数值由同目录下的正式进展及验证记录提供。

## 1. 三种图类及映射含义

设 `F : Finset (RootedGraphPatterns.Packed Roots)` 为给定的有限实际根标记三图族，根标签数为 \(q\)。本轮始终区分以下对象。

| 对象 | 实际含义 | 使用的映射 |
| --- | --- | --- |
| 根标记 `Free F H` | 没有 `F` 的成员在实际根／数据图 `H` 中实现 | `Sum.map id f`；固定根标签，保持数据类型，允许数据位置合并 |
| 普通基类 \(\mathcal D_F\) | 普通图存在一个合法的部分单射根指定，即 `Admits F G` | 基类对普通非诱导子图嵌入单调；此处没有一般逆同态封闭断言 |
| canonical 类 \(\mathcal C_F\) | 普通图同态映入某个有限的 \(\mathcal D_F\) 成员 | 任意普通保边同态；没有命名根或数据类型限制 |

前一轮的 `OrdinaryRootElimination.basis F` 精确刻画 \(\mathcal D_F\) 的普通子图避免。本轮的新族 `RootedCanonicalFamily.family F M` 则枚举阶数不超过 \(M\) 的所有非 canonical 图。这两个族不同，不能把前一轮的普通 basis 直接当作本轮的同态闭包输出族。

## 2. canonical 类是实际同态闭包，且可判定

[RootedCanonicalClass.lean](../TuranUniversality/StructuralThree/RootedCanonicalClass.lean) 定义

```lean
Canonical F G :=
  ∃ D : FiniteGraph 3, Admits F D.2 ∧ ∃ f, G.IsHom D.2 f
```

定义中的目标 `D` 是实际有限三图。`Canonical.of_hom` 通过真实同态复合证明逆同态封闭；普通子图、诱导子图、inverse image 和 blowup 封闭均由相应实际映射推出。

`canonical_iff_exists_homomorphicImage` 进一步证明，若普通有限图 canonical，则可把目标缩到原图的一个 simple homomorphic image，并保持合法性。该像保留全部源顶点的像，包括孤立顶点的像；其阶数至多原图阶数。因而不是把“存在任意大的合法目标”当作可计算判定的黑箱。

`canonicalTargets` 实际过滤所有有界 simple homomorphic images；`canonicalDecidable` 则给出有限载体上的可计算判定。`canonical_iff_embeds_blowup` 证明这个类也恰好是合法基图有限 blowup 的子图闭包，所用 blowup 可取每个目标点具有原图阶数那么多的克隆位置。

如果原图 covers pairs，任何普通同态在其顶点上都必须单射。因此 `canonical_iff_admits_of_coversPairs` 得到

\[
G\text{ covers pairs}\quad\Longrightarrow\quad
(G\in\mathcal C_F\iff G\in\mathcal D_F).
\]

这个结论仍未声称一般 canonical 图本身有单射的部分根指定；一般 canonical 图允许一个根类中有多个普通顶点。

## 3. 原稿的真实根类分区及 collapsed-union target 已对应

[RootedCanonicalPresentation.lean](../TuranUniversality/StructuralThree/RootedCanonicalPresentation.lean) 用一个函数 `θ : V → Option Roots` 表示原图顶点的根类／数据划分。`some a` 表示属于根类 \(R_a\)，`none` 表示数据；因此所有根类均允许为空。

数据类型严格定义为

\[
\mathrm{Data}\(\theta\)=\{v\in V:\theta(v)=\mathrm{none}\}.
\]

`collapse θ` 只合并同一根类的顶点，每个数据顶点仍单独保留。`graph G θ` 的边集来自实际原边的投影，并只保留大小为三的投影。这里的过滤没有隐藏删边假设：`Presents` 明确要求 `collapse θ` 保持每条原边；`collapse_hom_iff_rootClassesIndependent` 证明这个要求恰好等价于每条原边至多使用每个根类一次。

在有效的 `Presents` 下，`Presents.graph_edges` 证明该过滤没有删除任何投影边，目标边集精确等于原边集的投影并。这正对应原稿“includes a projected edge whenever an original edge has that projection”。

`canonical_iff_presents` 证明

\[
G\in\mathcal C_F
\iff
\exists\theta,\quad
\text{根类在每条边内不重复，且实际 collapsed-union target 避开 }F.
\]

反向构造从普通同态及目标的合法部分根指定拉回实际根标签，建立一个根固定的数据同态，把源 collapsed target 映到目标部分根呈现。源数据即使在后续映射中相撞，也仍在源 collapsed target 中分别保留。`Presents.precomp` 还明确保留拉回的实际标签。

`legalPartitions` 枚举原顶点集上的全部 \(\theta\)，故另有一个直接的有限判定法，候选分区数至多 \((q+1)^{|V|}\)。这与前述枚举 simple homomorphic images 的算法是两种已证明等价的判定方式；没有声称该上界给出整个编译流程的高效运行时间。

## 4. 实际有限 canonical 禁图族与 pair-covering 阶数界

[RootedCanonicalFamily.lean](../TuranUniversality/StructuralThree/RootedCanonicalFamily.lean) 定义

\[
\mathcal G_{F,M}=\{A:v(A)\le M,\ A\notin\mathcal C_F\}.
\]

实现使用已证明的 `FiniteGraph.forbiddenBasis` 和可计算 canonical 判定，枚举 `Fin k` 上的实际有限三图。没有去重同构类；保留所有编号代表不改变普通避免含义。

由于 \(\mathcal C_F\) 逆同态封闭，非 canonical 图的 simple homomorphic image 仍非 canonical；满射还保证像的阶数不增加。这给出输出族实际的同态像闭包，以及

\[
\operatorname{Forb}(\mathcal G_{F,M})
=\operatorname{HomFree}(\mathcal G_{F,M}).
\]

所有 canonical 图均属于这个自由类。反向等价目前在阶数不超过 \(M\)、或充分 cutoff 下的 pair-covered／symmetrized 图上成立；**没有把所有一般自由图都断言为 canonical**。

设前一轮的普通小障碍界为

\[
N=w\sum_{j=0}^{q}(qw)^j.
\]

本轮的充分 cutoff 是

\[
M_0=N+\binom N2.
\]

`basis_free_of_pairCovered_free` 的实际证明如下。若 pair-covered 自由图包含一个非合法小核心 `A`，则取 `A.pairExtension`：对每个无序顶点对加入一个私有第三点和相应三边。该扩张恰有 \(v(A)+\binom{v(A)}2\) 个顶点，全部原始顶点及孤立点都保留。

如果这个扩张 canonical，其到合法基图的同态在 `A` 上必单射，于是 `A` 也合法，矛盾。另一方面，`A` 在 pair-covered 主图中的嵌入给出整个私有扩张到主图的普通同态。输出族的普通避免已经等价于同态避免，所以这个同态足以得到矛盾；私有第三点无须在主图中分别占据不同位置。

这就是本轮与原稿“保留各对的一条覆盖边”的对应。代码采用私有扩张加同态避免，保持同一个阶数界，并消除了需要无孤点扩张的额外条件。因此 `admits_of_pairCovered_free` 对任意输入 `F` 成立，不需要额外假定每个输入成员有边。

本轮新增的是该通用转移的三均匀版本。原稿 `lem:direct-canonical-family` 的一般 \(r\) 陈述在这里没有被重新推广；三均匀结果正是当前加强版 1.3 的基础部分所需。

## 5. 权重运输及因子六

[PartialRootedWeights.lean](../TuranUniversality/StructuralThree/PartialRootedWeights.lean) 把普通顶点的原权重留在它的真实根／数据位置，给未指定根标签权重零。它证明总质量、概率权重和实际边多项式完全保持；所有有限源图的 weighted homomorphism densities 也完全保持，包括带孤立源顶点的图。

这些是零延拓的精确等式。普通同态的 fiber 权重推送通常只给出“不下降”，不能把二者混为同一个等式。`RootedCanonicalReduction.exists_rooted_presentation_profiles` 的不等式来自普通同态推送，部分根呈现这一步本身是精确保持。

[RootedOrdinaryLagrangian.lean](../TuranUniversality/StructuralThree/RootedOrdinaryLagrangian.lean) 定义

\[
\Lambda_F=\sup\Bigl(\{0\}\cup
\{p_G(x):G\in\mathcal D_F,\ x\text{ 为概率权重}\}\Bigr),
\quad
p_G(x)=\sum_{e\in E(G)}\prod_{v\in e}x_v.
\]

这里的 `classLagrangian F` **没有**乘 \(3!\)。仓库原有的 `RGraph.lagrangian` 却已经归一化，定义为 \(\sup_x 6p_G(x)\)，同样插入零处理空载体。因此必须区分：

\[
p_G(x)\le\Lambda_F,
\qquad
\texttt{G.lagrangian}\le6\Lambda_F,
\qquad
\pi(\mathcal G_{F,M})=6\Lambda_F.
\]

本轮所有这些因子均与源码一致；没有把已归一化的 `G.lagrangian` 再乘一次六。`classLagrangian_nonneg` 和 `classLagrangian_le_one_sixth` 给出 \(0\le\Lambda_F\le1/6\)。

## 6. 普通密度转移已实际闭合，包括退化输入

[RootedCanonicalDensity.lean](../TuranUniversality/StructuralThree/RootedCanonicalDensity.lean) 的 `density_eq` 对每个 \(M\ge M_0\) 证明

\[
\boxed{\pi(\mathcal G_{F,M})=6\Lambda_F.}
\]

下界来自每个实际合法基图的加权 blowup：该基图 canonical，因而对输出族 hom-free，已有有限图 blowup 密度下界即可应用。这里没有先假定输出族非退化。

上界从任意实际自由图及其概率权重出发。已有的有限权重压缩使正权重支持 covers pairs，且不降低原边多项式。`admits_support_of_coversWeightSupport` 把这个实际支持图放回 \(\mathcal D_F\)，由上确界定义得到所有普通自由图的加权上界。这个过程不要求原自由图本身 canonical。

`minimumSupportMaximizer_support` 还把原稿的最小支持最优权重接到同一个结论：其实际正支持图合法并 covers pairs。`exists_admissible_lagrangian_support` 的存在陈述保留了 `Nonempty V` 前提；空载体上不存在概率权重，源码没有断言它存在。

任意给定的根标记输入可能让合法模型类为空，或使输出含无边禁止图。因此 `weightedValues` 明确加入 \(0\)，而不是把零声称为一个一定存在的合法模型值。上界证明区分输出所有成员有边与含无边成员两种情形：后一种直接使用仓库的退化族普通密度为零的定理。故 `density_eq` 无须额外输入“所有无边图都合法”。

这比原稿引理所假设的非退化输入范围更广，但没有证明论文具体实例的密度严格位于 \(0\) 与 \(1\) 之间，也没有证明一般参数下模型类非空。

`density_independent_cutoff` 证明增加充分 cutoff 不改变密度；`lt_density_iff` 在非负阈值 \(b\) 下给出严格超值的实际有限合法加权见证。非负前提排除了集合中额外插入的 \(0\) 被误当作模型见证。

## 7. 完整给定语法的总入口与实际模型上确界

[RootedCompleteCanonical.lean](../TuranUniversality/StructuralThree/RootedCompleteCanonical.lean) 将上述实际族应用到 `RootedCompleteCompiler.family P E payload block L`。在 `L` 满足 `Positive` 的前提下，`canonical_iff_exists_model_hom` 的目标是已有完整 `DecodedModelNormalization.IsModel`，包含实际内层禁图、代码合法性、规则合法性和端点守卫。

若内层源图阶数为 \(n\)，输入规则的核心数和原子数分别不超过 \(a,b\)，则

\[
w=q+\max\{n,6,a+2b\},\qquad
N=w\sum_{j=0}^{q}(qw)^j
\]

给出输出阶数上界 \(N+\binom N2\)。这是给定有限输入的实际上界；没有把它直接认定为已经生成的机器实例参数 \(N_\beta,M_\beta\)，也没有证明当前默认 cutoff 已包含原稿后续所有 pinning 见证。后续若需扩大 cutoff，通用密度不变定理已可使用。

[RootedWeightedSupremum.lean](../TuranUniversality/StructuralThree/RootedWeightedSupremum.lean) 证明根标记实际图的全部加权值与普通基类的全部加权值精确相等，两个集合都加入零。一个方向忘掉根标签并使用完整根指定；另一个方向使用真实部分根指定，给缺席根权重零。有限数据载体通过精确等价编号，固定根坐标，不补出虚假数据点。

[RootedCompleteDensity.lean](../TuranUniversality/StructuralThree/RootedCompleteDensity.lean) 再用已证明的 `model_iff`，将图族 `Free` 换成实际语义模型。其 `modelSupremum` 定义为这些实际完整模型的边多项式值的上确界，而 `modelSupremum_eq_classLagrangian` 证明它等于基类的 \(\Lambda_F\)。最终主定理是

```lean
RootedCompleteDensity.density_eq
```

其结论为

\[
\pi(\texttt{RootedCompleteCanonical.family }P,E,\mathrm{payload},\mathrm{block},L)
=6\,\texttt{modelSupremum }P,E,\mathrm{payload},\mathrm{block},L.
\]

`lt_density_iff_exists_model` 把严格密度超值精确转换成一个实际有限完整模型及实概率权重的超值见证。此处没有假设原稿的数值公式正确；目前尚缺的数值工作正是进一步识别这个 `modelSupremum`。

## 8. 任意普通自由图已经可以进入真实正规归约

[RootedCanonicalReduction.lean](../TuranUniversality/StructuralThree/RootedCanonicalReduction.lean) 先把 canonical 普通加权图映到有界合法目标，再转为真实部分根呈现，最后使用前一轮已经证明的完整正规归约。目标普通商图的顶点数至多原图顶点数，缺席根的权重保持为零。

`NormalizedReduced` 明确包含：同一个完整根标记图族的避免性、外层代码补全与块内取并的不动点、概率权重，以及按实际内层端点计算的零质量或保护载荷归约分支。它没有包含未经证明的尖锐数值上界。

[RootedFreeReduction.lean](../TuranUniversality/StructuralThree/RootedFreeReduction.lean) 更进一步，从任意普通输出-free 加权图出发，先压缩到实际 pair-covered 正支持，再进入上述正规归约。`exists_normalized_reduced` 输出真实有限商图、部分根指定、最终图和权重，并保证最终边多项式不少于原值。

这里的内层保留陈述精确为

```lean
inner K = inner (PartialRootedPresentations.graph D.2 μ)
```

也就是保持中间合法根呈现的实际内层。它没有声称在尚无根划分的原始普通图上保持一个预先指定的内层，更没有声称正规归约图与原图只差少量编辑。

`density_le_of_normalized_reduced_bound` 将任意**实际已证明的**终态上界传递到普通密度。`normalized_reduced_score_le_density` 给出任何真实终态加权模型的密度下界。`density_eq_of_normalized_reduced_maximum` 因而说明：若终态统一上界为 \(B\)，且有一个实际终态达到它，则普通密度等于 \(6B\)。这里的统一上界及达到上界的图均是明确输入，不能把这个接口称为已经证明论文的最值公式。

`lt_density_iff_normalized_reduced` 则给出非负阈值以上的严格密度超值，当且仅当存在一个真实正规归约模型超过对应阈值；此结论不需要额外的无边合法性假设。

## 9. 对称化、精确极值数与稳定性边界

[RootedCanonicalStructure.lean](../TuranUniversality/StructuralThree/RootedCanonicalStructure.lean) 通过实际 independent-twin quotient 证明：充分 cutoff 下，每个 symmetrized 自由图 canonical。这个商图嵌入原图并 covers pairs，因而上文的 pair-covered 结论适用。

`exists_canonical_symmetrization` 对任意给定自由图，产生同一原顶点载体上的一个 symmetrized canonical 自由图，边数不少于原值，并有从新图到原图的实际普通同态。这是精确的有限对称化。

`exists_canonical_extremal` 还要求**输出族每个成员都有边**。在这个明确条件下，每个阶数存在可选为 symmetrized 且 canonical 的精确极值图。此条件保证每阶至少存在一个自由图；任意退化参数下不能忽略它。审计范围字段已写为 `finite_extremal_number_has_canonical_witness_under_nonempty_edge_condition`。

上述结果没有给出任意近极值图到 canonical 图的编辑距离上界，也没有给出两相唯一性、相位空间同胚或所有极限对象的逆向识别。对称化可能改变很多边；同一顶点载体不等于编辑稳定性。

## 10. 与原稿对应关系及仍需完成的实例化

| 原稿步骤 | 当前实际形式化 | 保留的边界 |
| --- | --- | --- |
| `def:v12-canonical-class` | 实际普通同态闭包、subgraph/blowup 描述、精确根类分区、保留每个数据顶点的 collapsed-union target、两种有限判定法 | 针对给定实际目录；论文机器目录与原稿类相同仍须实例化 |
| `prop:v12-root-elimination` 的有界障碍 | 前一轮真实失败见证、fresh-root 修复和搜索树已经给出 \(N\)，本轮直接使用 | 没有把有界障碍作为未证假设重新输入 |
| 同命题的合法类上确界 | 普通基类与实际根标记完整模型的全部加权值相等 | 上确界等于原稿数值 \(F\) 尚未证明 |
| `lem:direct-canonical-family` | 已完成三均匀的实际有限族、同态像闭包、pair-covered／symmetrized 结论、所有普通自由图的加权上界、密度等式 | 一般 \(r\) 的完整新证明不在本轮；退化输入用明确零值约定覆盖 |
| 后续极值分析接口 | 普通输出-free 图可进入真实正规归约；终态上界与见证均可传递到密度 | 尖锐终态上界、达到上界的论文实例及相位刚性仍待证明 |

因此，本轮可以把“对给定目录的 canonical 同态闭包和普通密度转移”从通用缺口中划掉。剩余工作集中在论文的具体刚性代码和完整机器列表、实际模型上确界的数值识别、正增益所强制的计算核心、尖锐相位结构、整个内层极值空间的实现及识别，以及原顶点集上的编辑稳定性。

有限族和两个有限判定程序的可计算定义，并不自动给出机器输入到最终图族的 `Primrec` 编码定理，也不提供可行运行时间或已经算出的实例禁图清单。本轮没有修改已完成 Theorem 9.1 的证明，也不包含已明确排除的 Theorem 1.4。
