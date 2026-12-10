# V5 完整根标记目录与部分根指定：范围及原稿对应审查

日期：2026-12-10（北京时间）。

本报告针对本轮新增源码的数学陈述与原稿对应关系。审查基线为提交 `c8b5af4dfe1384232ba0ba288c3f2ef5a9cfeaae`；原稿为 [turan_universality_V5.tex](../source/turan_universality_V5.tex)，SHA-256 为 `9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。重点核对 `def:v12-root-codes`、`prop:v8-finite-gain-grammar`、`lem:v12-protected-cloning`、`prop:v12-protected-reduction`、`lem:unroot`、`def:v12-canonical-class`、`prop:v12-root-elimination` 和 `lem:direct-canonical-family`。

本文是陈述范围审查，不替代本轮完整构建、公理依赖和源码策略审计。此前报告中“内层禁图仍是输入条件”“必须另外给出外／内层形状与端点集”的描述，已经被本轮更强的总入口取代。

**本轮已完成：对给定有限实际根标记图族的通用普通根消去，并将它与给定内层图、代码表和有限正规则列表的完整编译器组合。** 输出是真正以普通子图嵌入解释的有限三图族。具体机器输入的规则列表构造、与原稿机器类的相等以及后续 canonical／密度／极值结论，仍是单独的工作。

## 1. 当前总入口实际证明了什么

[RootedCompleteCompiler.lean](../TuranUniversality/StructuralThree/RootedCompleteCompiler.lean) 把以下输入编译为一个实际有限根标记三图族：

- 一个实际有限内层三图 `P : RGraph (Fin n) 3`；
- 给定的代码表 `E`、载荷类型 `payload`、根块映射 `block`；
- 已提供的有限解码规则列表 `L`，其中每个模式满足 `DecodedPositiveCertificates.Positive`。

最终禁止族是

```lean
RootedInnerObstructions.family P ∪
  RootedPatternFlattening.flattenFamily
    (RootedGuardedCompiler.family E payload block L)
```

其成员属于 `RootedGraphPatterns.Packed Roots`：一个自然数 `m` 与一张实际三图 `RGraph (Roots ⊕ Fin m) 3`。源图具有通常的有限边集及三均匀性证明；判断出现时使用实际 `RGraph.IsHom`，允许的映射形如 `Sum.map id f`。

`RootedCompleteCompiler.model_iff` 给出准确的双向等价：

```lean
RootedGraphPatterns.Free (family P E payload block L) H ↔
  DecodedModelNormalization.IsModel P E payload block (expand L)
    (outer H) (inner H) (endpointData H)
```

这里 `H` 是**单张实际三图**。外层、内层和内层端点均从 `H` 的边集确定；它们不再是需要另行证明正确的外部输入。

右侧模型的每一项具体条件均有来源：

| 条件 | 提供该条件的实际构造／定理 |
| --- | --- |
| 实际内层图 `P.HomFree (inner H)` | `RootedInnerObstructions.free_family_iff`，将整个内层禁图条件编入总族。 |
| 每个实际数据点的候选类型集合非空 | 先前的非法代码证书族，经 `RootedGuardedCompiler` 和 `RootedPatternFlattening` 纳入总族。 |
| 给定规则列表合法 | 相容位置识别、独立根选择、声明正边证书及私有端点伙伴的实际图编译。最终语义为 `Free (expand L)`，等价于输入列表的 `WeakFree L`。 |
| 每个实际内层端点与载荷代码相容 | `RootedEndpointCertificates.codeFamily`。 |
| 实际内层端点在根影中独立 | `RootedEndpointCertificates.independenceFamily`。 |
| 外层边含根、内层边只含数据 | `RootedGraphSplit.outer_isOuter` 与 `inner_dataOnly`，由分解定义自动证明。 |
| 端点集精确等于实际内边端点 | `RootedGraphSplit.endpointData_eq`，不存在任意指定或遗漏端点。 |

`GuardedEndpointModel.IsModel` 中的辅助原始禁图族取为空。非空的规则内容由明确给定的解码列表及其实际编译族承担；没有暗中假定任意原始禁图族都能在加边操作下保持。

## 2. 任意内层源图的边界已逐项处理

[RootedInnerObstructions.lean](../TuranUniversality/StructuralThree/RootedInnerObstructions.lean) 没有额外假定 `P` 有边、没有孤立点，或目标数据类型非空。

最直接的图把 `P` 的所有源顶点放在数据一侧，所有命名根孤立。它的根固定实现恰好是一个将 `P` 映到实际数据顶点的内层同态。不过，旧模型的 `P.HomFree J` 使用通常的全载体同态：孤立源顶点也允许映到根。因此，需要处理以下情况，不能直接把两个定义视为相同。

| 输入情况 | 处理方式 | 精确含义 |
| --- | --- | --- |
| `P` 至少有一条边 | 使用直接的全数据源图。任何同态的这条边给出一个实际数据点，可用于安置孤立源位置；位于边上的位置本来就被强制映入数据。 | 与旧 `P.HomFree J` 精确等价，不需要预设数据非空。 |
| 根类型为空 | 使用直接的全数据源图。 | 目标全载体就是数据，普通同态与数据同态一致。 |
| `P` 无边且根类型非空 | 使用没有数据位置、没有边的 `universal` 根标记图。它在每个根标记目标中都可实现。 | 旧内层普通同态总能把源顶点映到根，因此 `P.HomFree J` 为假；统一编译器准确保留这一边界。 |
| 空源或空目标数据 | 由空函数或不存在函数处理。 | 没有选择默认数据点，也没有用额外孤立数据点改变出现语义。 |

因此 `RootedInnerObstructions.family P` 恰有一个成员，阶数至多 `q+n`，且 `free_family_iff` 对任意有限 `P` 成立。无边输入的异常分支可能使模型类为空，这是与旧模型相等的正确结论，并不是证明所有参数下都存在合法模型。

在原稿的机器实例中，`P_β` 还须由相应构造提供。这一总化处理消除了通用接口的边界漏洞；它本身没有构造 `P_β`，也没有证明原稿实例的所有非退化性质。

## 3. 一张图的分解及有限归约

[RootedGraphSplit.lean](../TuranUniversality/StructuralThree/RootedGraphSplit.lean) 定义：含至少一个根的边属于 `outer H`，不含根的边属于 `inner H`。`union_parts` 和 `parts_disjoint` 证明这是原边集的精确分割。`endpointData H` 恰好收集实际内边的数据端点。根固定、保持数据类型的同态自动保持这两种边角色，见 `hom_parts`。

这里的“只用单张图”是指不再需要分别给出两张图及其形状证明。根标签和根／数据类型仍是该层接口的一部分。不能因为删除了外／内边颜色，就把 `RootedGraphPatterns.Realizes` 解释成不受限制的普通图同态。

`RootedCompleteCompiler.exists_normalized_reduction` 的语义输入现在只有总族的 `Free`、列表正性和概率权重，以及构造总族所需的有限参数。它给出实际目标图 `K` 和权重 `z`，满足：

- `inner K = inner H`，保留整个实际内层图；
- `K` 避开同一个完整编译族；
- 外层图为代码补全和块内取并的公共不动点；
- 根权重逐点不变，存活内层载荷的归一化权重保持；
- 正数据支持在正确的汇总载荷权重下满足已有 reduced 条件；
- 原实际图的无序边多项式不下降。

它覆盖零端点质量和非零端点质量两种分支。汇总载荷后的 reduced 结论没有要求展开的所有内层端点两两被外边覆盖。

`score_le_of_normalized_reduced_bound` 仍要求另行提供终态上界 `hB`。因此，该入口不能被读作已经证明原稿的尖锐数值 `F_β(ℓ_β)`、非停机／停机值的分离、唯一宏观极值点或两种极值相位。

## 4. 源图重新编号和实际有界失败见证

[RootedPatternFlattening.lean](../TuranUniversality/StructuralThree/RootedPatternFlattening.lean) 使用有限端点集合的次序枚举，将旧的核心加私有伙伴载体双射编号为

\[
\operatorname{Fin}(n+2|\mathrm{endpoints}|).
\]

`realizes_graph_iff`、`free_flattenFamily_iff_unionFree` 证明重新编号严格保持实际出现和禁止语义；`order_flatten` 保持准确阶数。构造没有为方便编号补入数据顶点。不同证书的私有伙伴在目标中仍可以重合；三边内部的不同性由三均匀性保证。

若所有输入规则核心数至多 `N`、原子数至多 `M`，而内层源图 `P` 有 `n` 个顶点，`RootedCompleteCompiler.family_order_le` 给出

\[
q+\max\{n,6,N+2M\}
\]

这一真实源图阶数上界。加入内层条件只需至多一个额外源图；`family_card_le` 给出总族大小至多 `1 + |RootedGuardedCompiler.family|`。

[RootedGraphWitnesses.lean](../TuranUniversality/StructuralThree/RootedGraphWitnesses.lean) 从实现函数 `f` 提取真实数据像 `S = image(f)`。`realizes_on_finite_data` 证明 `|S| ≤ A.n`，并证明原禁止图 `A` 仍在保留全部命名根、只保留这些实际数据点的实际三图中实现。它只要求原同态在每条源边上单射，没有加入全局单射条件。

`RootedCompleteCompiler.bounded_failure` 因而提供真实有界子图失败见证，不是把“已有有界见证”作为新假设。其阶数界正是上述源图上界。但单独这一命名根子图结论尚不是普通无根障碍；缺席根和实际根值还需要下面的部分根指定桥接。

## 5. 部分根指定使用真实的数据补集

[PartialRootedPresentations.lean](../TuranUniversality/StructuralThree/PartialRootedPresentations.lean) 采用已有

```lean
Rooting Roots V :=
  { f : Roots → Option V // assigned values are injective }
```

并严格定义

```lean
Data μ := { x : V // x ∉ μ.range }
```

这与原稿“其他所有顶点均视为数据”的部分根指定一致。已被指定为根的普通顶点没有再作为孤立数据副本保留。这个细节会影响实际禁止语义：一个没有边但有一个数据位置的源图，是否实现取决于目标中是否存在真实数据点；用额外孤点填充会改变答案。通用规则中单点声明也可能产生空边证书，因此不能依赖“所有实际源位置都会出现在边上”规避这一问题。

`rootLabel` 用有限唯一搜索计算逆标签；`rootings` 枚举全部部分单射，且

\[
|\mathrm{rootings}|\le (|V|+1)^q.
\]

`legalRootings` 实际过滤这些赋值，`Admits` 为过滤结果非空；`admitsDecidable` 和 `admits_iff` 分别给出可判定性及存在合法部分根指定的精确语义。该决定过程没有使用 `Classical.decEq`。证明中为了构造一个存在见证而使用抽象逆赋值，不会改变实际枚举定义的可计算性。

`encode μ` 将每个普通顶点映到它的已赋根标签或唯一实际数据位置；`encode_injective`、`graph_embedding` 和 `image_mem_graph_iff` 证明每条普通边被精确保留。未赋值根标签仅以孤立的命名根存在；`graph_root_assigned` 证明任何出现在边中的命名根必须真的有已赋值普通顶点。这与原稿“missing root labels give absent incidences”相符。

`restrict μ T` 把根赋值限制到保留顶点集合 `T`；`restrict_graph_hom` 给出实际根固定图同态，`admits_restrict` 得到普通顶点删除保持。根与数据类型为空的边界均可表达，没有默认顶点假设。

## 6. 新根在见证之外时，实际证书为什么保持

原稿 `lem:unroot` 的关键不是几何级数的求和，而是修复一个失败根指定时，必须把见证内部某个旧数据点提升为新根。本轮这一命题有实际图层证明。

设 `ν` 扩展 `μ`，且在普通顶点集 `S` 内没有新增根。`rootLabel_eq_of_no_new_root` 证明 `S` 上每个普通顶点的逆标签完全不变。随后 `extensionDataMap` 把 `G[S]` 中的真实数据点映到 `G[T]` 中的真实数据点，其中 `S ⊆ T`。`extension_graph_hom` 证明这是实际三图的根固定同态。

因此 `realizes_extension` 传递任意实际正图证书；`fresh_root_of_repair` 得出：若同一个图族在 `G[S]` 的限制根指定下失败，却在 `G[T]` 的扩展根指定下通过，则存在

```lean
∃ a x, μ.val a = none ∧ ν.val a = some x ∧
  x ∈ S ∧ x ∉ μ.range
```

这正是旧 `Rooting.bounded_obstruction` 搜索树定理的修复条件。证明没有假定目标结论式的 `hbounded`，也没有额外假定规则在重新指定根后保持；保持性来自每个实际正图边的同态复合。

此处已经把声明与候选集合的语义问题交给完整实际编译族处理。证明保持的是已经出现的正边证书；不能把这一结论推广到任意含 `candidate` 原子的失败公式。`Positive` 排除这种原子的边界仍然存在。

[PartialRootedMonotonicity.lean](../TuranUniversality/StructuralThree/PartialRootedMonotonicity.lean) 进一步证明 `admits_of_embedding`：沿任意普通三图嵌入拉回根指定，像外的根变为未指定，并通过 `graph_hom` 得到实际根固定同态。因此部分根合法类对一般子图嵌入单调，包括孤立顶点和非诱导嵌入；`admits_iff_of_equiv` 给出同构不变性，`finiteClass_monotone` 是旧有限禁止基定理所需的准确前提。

## 7. 已完成的普通根消去：真实障碍、搜索树及有限枚举

对一个给定有限根标记目录 `F`，定义

\[
\mathcal D_F=\{G:\text{存在一个部分单射根指定，使其实际根标记表示避开 }F\}.
\]

这里的 ordinary graph `G` 没有指定根／数据划分；这个划分由存在量词中的部分根指定产生。原稿 `lem:unroot` 的有限树论证已经在旧 [Hypergraph/Rooting.lean](../TuranUniversality/Hypergraph/Rooting.lean) 和 [BoundedSearch.lean](../TuranUniversality/Hypergraph/BoundedSearch.lean) 中证明。本轮新接口为它提供真实的有限目录、可判定根指定、普通子图单调性和 fresh-root 修复机制，连接已经完成。

[PartialRootedObstructions.lean](../TuranUniversality/StructuralThree/PartialRootedObstructions.lean) 实际构造普通支持集

\[
S=\operatorname{im}\mu\cup
  \{\operatorname{val}(f(i)):i\in\operatorname{Fin}(A.n)\},
\]

其中 `A` 是实际出现的禁止图。它包含全部已赋根值和源图所有数据位置的像，阶数至多 `q+A.n`；数据位置即使孤立也保留，缺席的孤立命名根则没有被伪装成实际普通顶点加入 `S`。`mem_onVertices_iff` 证明保留已赋根时的实际图限制还反射边，`realizes_on_witnessVertices` 和 `realizes_on_vertices` 证明 `A` 仍在限制后的准确部分根表示中出现。

`failed_rooting_witness` 从这一个实际出现推得 fresh-root 修复条件。`bounded_nonmember F w hw G hG` 随后直接调用旧搜索树定理，输出普通顶点集 `T`，满足

\[
|T|\le B(q,w):=w\sum_{j=0}^{q}(qw)^j,
\qquad G[T]\notin\mathcal D_F.
\]

输入 `hw` 只是有限**源图**阶数都至多 `w`；没有输入“所有普通非成员已经有有界障碍”的假设。源阶数界、实际失败保留、扩展修复和普通非成员提取在此形成完整证明链。定理不要求 `w>0`，也不要求根集、数据集或目录非空。

[OrdinaryRootElimination.lean](../TuranUniversality/StructuralThree/OrdinaryRootElimination.lean) 将该普通非成员编号为 `Fin |T|` 上的三图，保持其失败性和到原图的嵌入。然后实际枚举

\[
\mathcal A_{F,w}=\{A:v(A)\le B(q,w),\ A\notin\mathcal D_F\}.
\]

`basisAt` 的定义调用可计算的 `FiniteGraph.forbiddenBasis`；成员测试调用已实现的部分根指定枚举。`basisAt_spec` 给出 `D_F = Forb(A_{F,w})`。`sourceBound F = F.sup RootedGraphPatterns.order` 从目录本身计算源阶数界，`basis` 与 `basis_spec` 因而不再需要调用方提供任何有界性证明。

[RootedCompleteUnrooting.lean](../TuranUniversality/StructuralThree/RootedCompleteUnrooting.lean) 将 `basis` 应用于完整根标记编译族。`exists_model_iff` 的左侧量化普通图上的某个部分根指定，并要求其实际分解满足完整 `IsModel`；右侧是避开输出普通三图族的所有普通嵌入。这一层已经消去外部命名根与数据划分，而不仅是外／内边颜色。

若规则核心数、原子数界分别为 `N,M`，内层图阶数为 `n`，`RootedCompleteUnrooting.family_order_le` 给出显式上界

\[
w=q+\max\{n,6,N+2M\},\qquad
v(A)\le w\sum_{j=0}^{q}(qw)^j.
\]

这个界针对**已经提供的有限输入**，不是尚未构造的机器列表 `L_β` 的长度分析，也不声称整条机器编译流程的原始递归编码或有效运行时间。

通用 `basis_spec` 不需要“所有无边图均合法”作为假设。`edgeless_admits`、`basis_has_edges` 另外证明：若每个根标记禁止源图都有边，则所有无边普通图都属于 `D_F`，输出基中也没有无边成员。任意 `P,E,L` 未必满足这一条件；原稿的具体 `D_β` 包含所有无边图仍应在实例化时验证，不能从任意参数的总编译器无条件推出。

## 8. 不同禁止含义及原稿实例仍须明确区分

已经证明的 `D_F = Forb(A_F)` 使用 [FiniteGraph.Contains](../TuranUniversality/Hypergraph/FiniteBasis.lean)：存在一个**全局单射、保边的普通图嵌入**。这是通常的非诱导子图禁止。输出枚举所有 `Fin k` 上的有限三图而不去重同构类；这些普通编号没有重新加入命名根或数据类型。

上述结论不同于以下两个命题：

1. 所有输出图对任意普通顶点同态均不存在，即普通 `HomFree`；
2. 目录直接刻画原稿的 canonical 类
   \[
   \mathfrak C_F=\{G:G\to D\text{ for some }D\in\mathcal D_F\}.
   \]

部分根类 `D_F` 的单调性针对普通嵌入。其 canonical 闭包另外量化普通同态；原稿后续使用成对覆盖扩张及 simple homomorphic images，再构造对应的有限 Turán 禁止族。`RootedCompleteCompiler.model_of_hom` 的逆向同态结论则始终保留命名根和数据类型。这三层同态／嵌入语义不能互换。

对任意给定目录 `F` 的普通根消去已经完成。把它识别为原稿 `prop:v12-root-elimination` 的具体机器实例，仍需要证明：输入 `β` 生成的有限列表包含所有所需物理箭头、端口、因果窗口、输入前缀、时间星、相干性和相位规则；声明定义域与不等式要求准确；选定代码表满足原稿所需结构；由这些参数得到的 `D_F` 与原稿的 `D_β` 相等。

总编译器只编译**已经提供的列表**，不会自动补上列表中遗漏的规则。相容识别和独立根选择的通用正确性，不能替代机器规则列表的实例化及覆盖证明。旧完全不同核心模式应经过 `separateAll`／`strictFamily` 接口，以避免把匹配分叉的两叶子错误地合并；这一前轮已证明的语义边界继续适用。

## 9. 与加强版 Theorem 1.3 的距离

本轮已把“实际有限根标记图族的缺席”接到完整有限模型和保持内层图的归约，并完成对给定目录及给定有限正规则输入的普通根消去。这些是实质性的图层证明；可以把“通用普通根消去”从剩余工作中划掉。

尚不能据此宣称完成加强版 Theorem 1.3。剩余工作包括具体机器列表及原稿类相等、相应 canonical／Turán 转移的最终实例化、尖锐最值与两相结构、任意内层极值空间的实现及逆向识别，以及原顶点集上的编辑稳定性。有限源图枚举的可计算性也没有自动升级为整条机器输入到最终图族的 `Primrec` 编码证明。

Theorem 1.4 的 ZFC 独立性形式化继续明确排除。此前已完成定理的源码和数学范围不由本报告改写。
