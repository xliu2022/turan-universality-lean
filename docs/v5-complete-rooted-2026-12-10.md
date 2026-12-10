# V5 形式化进展：内层禁图并入与给定规则表的普通根消去

日期：2026-12-10（北京时间）。

本轮基线：`c8b5af4dfe1384232ba0ba288c3f2ef5a9cfeaae`。

## 本轮结论

这轮把上次的根标记编译又向前推进了两步：**内层 `P`-hom-free 条件已经并入实际有限图族；给定有限正规则表的根名字也已经消去，输出普通有限禁止三图。**

主要结果是：对于给定内层图 `P`、根码表 `E`、根块划分、载荷类型和有限正规则表 `L`，现在可以计算一组普通有限三图，证明一个原始三图避开这组普通子图，当且仅当它存在一个部分根指定，使得到的实际外层／内层呈现满足全部已经定义的模型条件。

这里的普通子图检查使用任意全局单射、保边的非诱导子图嵌入，不要求映射固定根名字，也不要求保留数据类型。根与数据的区分只存在于等价右侧的“存在一个合法呈现”中。

**这是给定有限输入的通用编译与根消去结果，不是加强版 Theorem 1.3 的完整证明。** 论文的刚性根码族、机器专属规则表及其与原稿类的对应仍须构造和核对；canonical 同态闭包的密度转移、具体尖锐极值分析、相位分类和极限稳定性也还要连接。Theorem 1.4 继续排除。

本轮新增 **11 个模块、143 个定理、190 个公开声明**。上轮的 168 个三均匀模块及 53 个升阶模块全部保留，不把以前完成的证明重复计算为本轮进展。

## 1. 内层禁图现在是实际输出的一部分

上轮总图族还把 `P.HomFree J` 作为归约入口的独立前提。本轮 `RootedInnerObstructions.family P` 构造一个实际根标记图，并证明在外边含根、内边只含数据的呈现中，避开它恰好等价于原来的 `P.HomFree J`。

一般情形的构造很直接：把 `P` 的所有顶点作为数据位置，把命名根留作孤立根，保留 `P` 的每条边。由于外层边含根，一个纯数据的源边不可能由外层边实现，所以整个测试精确落在内层图中。

### 孤立点与空数据集没有被忽略

旧的 `P.HomFree J` 允许源图孤立点映到载体中的孤立根；直接要求所有源点映到数据，在空数据目标上可能不等价。因此证明分清了以下情形：

- `P` 有边时，任何旧同态都会给出一条实际数据边。可以从这条边中取一个实际数据点，安置原本映到根的孤立源点，无需预先假设数据类型非空。
- `P` 无边且根类型非空时，旧同态总可以把所有源点送到一个根。编译器在这个可判定分支输出零数据位置、空边的根图；它在每个根标记目标中都实现，准确反映旧 `HomFree` 条件此时不成立。
- 空根、空源图和空数据类型的组合也已实际证明覆盖。

因此主等价不需要“`P` 有边”“`P` 无孤点”或“数据集非空”这些附加条件。输出数量恰为一，阶数至多 `q+n`，其中 `n` 是 `P` 的顶点数。

## 2. 统一的实际图目录与精确编号

`RootedGraphPatterns` 使用统一格式

```lean
Σ n : ℕ, RGraph (Roots ⊕ Fin n) 3
```

表示任意有限根标记三图，不再限制内边必须来自私有伙伴证书。其实现是实际保边映射 `Sum.map id f`；其有限目标上的实现、避免性都有可计算判定。

上轮私有伙伴源图的数据载体依赖端点集合。本轮 `RootedPatternFlattening` 先按既有有限序给端点编号，再组合和、积及二元类型的显式等价，把载体精确变为

\[
\operatorname{Fin}(n+2|\mathrm{endpoints}|).
\]

这只重命名源顶点，不增加孤点，不要求目标有默认数据点。实际图、同态见证及避免性都精确保持，阶数也精确保持；构造定义没有依赖任意有限类型的非计算选择。

## 3. 现在总归约入口只需一张实际图

`RootedGraphSplit` 从一张 `H : RGraph (Roots ⊕ Data) 3` 自动提取：

- `outer H`：实际含根的边；
- `inner H`：实际纯数据边；
- `endpointData H`：实际内边使用的数据顶点。

已证明两部分不交、并恰好等于 `H`，端点集合也是实际内边端点的精确数据版本。形状与端点等式不再需要调用者提供。

`RootedCompleteCompiler.family` 合并新的内层图与上轮全部代码、规则、端点相容和端点独立禁止图。主等价为：

```lean
RootedCompleteCompiler.model_iff
```

它从“单个 `H` 避开实际总图族”精确得到旧 `DecodedModelNormalization.IsModel`，其中外图、内图和端点集合均由 `H` 自动计算。输入规则的正性仍是明确前提。

新的

```lean
RootedCompleteCompiler.exists_normalized_reduction
```

只需给定上述输入表、规则正性、实际族避免性和概率权重，便产生同一顶点载体上的实际图 `K` 及权重 `z`，保证：

1. `inner K = inner H`，整个实际内层图保留。
2. `K` 仍避开同一总图族。
3. `outer K` 是两根代码补全与根块取并的公共不动点。
4. 根权重及存活内层质量的归一化权重保持。
5. 零质量和非零保护载荷分支均得到相应归约性质。
6. 实际边多项式不下降：`H.edgePolynomial x ≤ K.edgePolynomial z`。

内层 HomFree、全局代码合法、端点相容、端点根影独立和语义规则合法性均由实际图族推出。尖锐上界本身仍由 `score_le_of_normalized_reduced_bound` 的终态上界前提另行提供，没有在这里当作已证明结论。

## 4. 普通部分根指定使用精确的数据载体

对普通图 `G` 和部分根指定 `μ`，`PartialRootedPresentations` 将数据类型定义为

\[
\mathrm{Data}(\mu)=\{v\in V(G):v\notin\operatorname{im}\mu\}.
\]

每个普通顶点被单射地编码为其已指定根标签，或自己的实际数据副本。未指定根标签只作为孤立的命名根出现；已经指定为根的普通顶点不会再留下数据副本。

这个区别在有孤立源位置的正模式上很重要：补出不存在的数据点，可能让一个本不该出现的单点模式出现。本轮的图编码、有限根指定枚举、限制和实际同态全部使用精确数据类型。

有限普通目标上的全部部分根指定可以计算枚举；若有 `v` 个普通顶点、`q` 个根标签，数量至多 `(v+1)^q`。`legalRootings` 对它们执行实际图族测试，`Admits F G` 表示其中至少一个合法。

`PartialRootedMonotonicity.admits_of_embedding` 证明这个普通图类沿任意图嵌入拉回。目标图中落在嵌入像之外的已指定根，会在源图中变为未指定；源顶点的根标签／数据身份与其像精确相容。由此得到根固定的实际呈现同态，再回送禁止族避免性。

## 5. 去掉根名字的关键证明已经完成

这一步复用了仓库已经证明的有界根搜索树定理。本轮补的是它针对新实际图族所需的具体见证和修复条件。

### 5.1 每次失败有真实的小见证

若某个根标记禁止图 `A` 出现在 `G` 的 `μ` 呈现中，设其数据映射为 `f`。取普通顶点集

\[
S=\operatorname{im}\mu\ \cup\ \operatorname{im}(\operatorname{val}\circ f).
\]

这里保留全部已指定根，以及所有实际数据像，包括只用于孤立源位置的点。已证明同一个 `A` 仍出现在实际诱导子图 `G[S]` 的受限根指定中，而且

\[
|S|\le q+v_{\rm data}(A)=v(A).
\]

这给出真实的子图见证，不是另行假设每次失败存在有界障碍。

### 5.2 修复必须在见证内增加根

若只在 `S` 外增加根，`S` 内原有的根标签和数据身份保持，见证中已经存在的边也保留。本轮构造了这两个实际呈现之间的根固定数据同态，证明旧禁止图仍然出现。

因此，任何修复都必须在 `S` 内把一个原数据顶点指定为一个新根。对应实际定理是 `fresh_root_of_repair`，再由 `failed_rooting_witness` 接到搜索树。

### 5.3 搜索树给出真正的普通非成员

每步增加一个已指定标签，最多走 `q` 步；每步分支数至多 `qw`，每个见证至多 `w` 个顶点。所有见证的并因此至多有

\[
N(q,w)=w\sum_{j=0}^{q}(qw)^j
\]

个顶点。`PartialRootedObstructions.bounded_nonmember` 已证明：任何完全没有合法部分根指定的图，都包含一个至多这么大的实际诱导子图，并且该子图仍没有任何合法部分根指定。

证明没有加入额外的 `hwitness`、`hrepair` 或有界障碍假设；它们已经由实际图见证推得。

## 6. 已经得到普通有限禁止族的精确等价

`OrdinaryRootElimination.basis F` 先计算给定根标记族的最大阶数 `w`，再枚举所有不超过 `N(q,w)` 个顶点、且没有合法部分根指定的普通三图。所有判定都来自实际有限枚举，因此这是可计算的有限族定义。

主结果：

```lean
OrdinaryRootElimination.basis_spec
```

给出

\[
G\text{ 存在一个 }F\text{-合法的部分根指定}
\iff
G\text{ 不含输出族中任何图作为普通子图}.
\]

右边使用普通图嵌入，不附加根固定或数据类型条件。输出采用 `Fin n` 编号只是有限图的存储方式，不是对匹配映射的限制。

`RootedCompleteUnrooting` 将这一结果实际应用到本轮包含内层 `P` 的总图族。其 `exists_model_iff` 精确表示：

> 原普通图存在一个满足全部模型条件的部分根呈现，当且仅当它避开本轮输出的普通有限图族。

这里已经完成了**给定正规则表的通用根消去**。剩余任务不是重新证明这条通用根消去引理，而是实例化论文的实际输入，证明该模型恰好是原稿需要的类，并接入后续密度与结构结果。

### 这里的 Forb 和 HomFree 不能混淆

这个普通族刻画的是

\[
\mathcal D_F=\{G:\text{某个部分根呈现避开 }F\}.
\]

它使用普通嵌入避免。它尚未完成原稿随后使用的

\[
\mathfrak C_F=\{G:G\to D\text{ 对某个 }D\in\mathcal D_F\}
\]

的 canonical 同态闭包及最终密度族连接。普通嵌入允许任意顶点位置，并不表示同态可以任意合并顶点。

任意输入族也不一定允许所有无边图。`basis_spec` 不需要这一条件；`basis_has_edges` 则另行证明，在每个根标记源禁止图都含边时，所有无边普通图合法，输出禁止图也都有边。原稿的具体机器输入仍须验证这一条件或其相应版本，不能从任意 `P,E,L` 无条件推出。

## 7. 显式阶数界

设内层源图 `P` 有 `n` 个顶点，根数为 `q`，输入规则的核心数至多 `N`、原子数至多 `M`。本轮根标记总族的每个图阶数至多

\[
w=q+\max\{n,6,N+2M\}.
\]

加入内层条件只增加至多一个根标记禁止图；精确编号不增加顶点数。

`RootedCompleteUnrooting.family_order_le` 因而给出普通输出族的阶数界

\[
w\sum_{j=0}^{q}(qw)^j.
\]

这个界针对已经提供的有限输入表。尚未证明机器参数 `β` 到完整表的生成函数，因而也没有把它直接称为原稿全部机器构造的 `Nβ`，没有宣称完成编码后的 `Primrec` 总编译器或高效运行时间界。

## 8. 新增模块

| 模块 | 定理 | 公开声明 | 本轮作用 |
| --- | ---: | ---: | --- |
| `RootedGraphPatterns` | 16 | 23 | 任意实际根标记图目录、判定与同态闭包 |
| `RootedPatternFlattening` | 15 | 21 | 私有伙伴载体的可计算精确编号 |
| `RootedInnerObstructions` | 21 | 27 | 任意内层 P 的实际单图编译及空载体边界 |
| `RootedGraphSplit` | 12 | 15 | 单图的实际内外分解与精确端点集 |
| `RootedGraphWitnesses` | 6 | 7 | 根标记图的实际有限数据见证 |
| `RootedCompleteCompiler` | 9 | 10 | 完整根标记模型等价及单图归约 |
| `PartialRootedPresentations` | 29 | 41 | 精确部分根呈现、枚举、限制和修复桥 |
| `PartialRootedMonotonicity` | 6 | 8 | 普通嵌入下的合法呈现逆像 |
| `PartialRootedObstructions` | 16 | 20 | 普通失败见证及真实搜索树应用 |
| `OrdinaryRootElimination` | 10 | 14 | 可计算普通有限禁止族及精确 Forb 等价 |
| `RootedCompleteUnrooting` | 3 | 4 | 完整给定语法的实际普通图族及阶数界 |
| **合计** | **143** | **190** | **11 个新模块** |

独立数学范围审查见 [本轮范围核对](v5-complete-rooted-scope-2026-12-10.md)。主要对照原稿 `lem:unroot`、`prop:v8-finite-gain-grammar`、`prop:v12-protected-reduction`、`prop:v12-root-elimination` 和 `lem:direct-canonical-family`。

## 9. 验证记录

本轮冻结后的统一构建、公理审计与综合证据核对全部通过。完整记录位于 `docs/verification/v5-complete-rooted-2026-12-10/`，其中 `v5-complete-rooted-verification.json` 包含逐文件哈希、声明覆盖和范围标志。

| 核验项目 | 结果 |
| --- | --- |
| 两个 V5 公开总入口的统一构建 | **3,604 个 Lake 作业，退出码 0**。作业数含匹配缓存的重放，不表示重新编译了 3,604 个项目源码文件。 |
| StructuralThree | **179 个模块、1,632 个定理、2,037 个公开声明**；声明公理依赖恰好覆盖一次，无漏项。 |
| StructuralSuspension | **53 个模块、370 个定理、447 个公开声明**；声明公理依赖恰好覆盖一次，无漏项。 |
| 合计公理审计 | **2,484 个声明**，仅使用 `propext`、`Classical.choice`、`Quot.sound` 的子集。 |
| 相对基线的新增量 | **11 个模块、143 个定理、190 个公开声明**。 |
| 源码策略 | 检查 **665 个 Lean 源文件**；除了既有 `Challenge.lean` 中 3 个声明比较占位，没有证明洞，无自定义公理或 `native_decide`。 |
| 既有成果保留 | 基线的 **168 个三均匀模块、53 个升阶模块、7 个受保护文件及 4 个核验控制文件**逐字节不变，旧声明全部保留。 |
| 警告 | 统一构建日志有 84 条旧模块／依赖警告；**本轮新模块警告为 0**。两个公理审计均成功退出。 |
| 运行环境 | Lean 版本及提交核对一致；mathlib 等 **9 个依赖**均处于固定提交，受版本管理的依赖源码没有修改。 |

本轮执行的是固定 Lean 版本下的证明检查、源码策略检查和声明公理依赖审计。没有重新运行 Palomar Comparator，也没有执行 NanoDa／con-ron 等独立内核复核；不把旧 V4 注册结果解释为本轮 V5 的外部认证。

## 10. 加强版 Theorem 1.3 仍需连接的内容

1. **论文的具体有限输入。** 刚性根码族的有效存在、完整物理机器规则、类型权限与状态／时间／因果／相位条件，及这些输入与原稿模型的一致性。
2. **从普通合法类到最终密度族。** 连接 canonical 同态闭包、相应有界禁止族和密度转移。当前 ordinary basis 已刻画给定规则的部分根合法类，不能直接替代这一步。
3. **具体极值结构。** 从正增益或小缺陷推出完整计算核心、相位完成态、尖锐上界及唯一性。
4. **极限与稳定性。** 接通有限合法逼近、整个内层极值空间的两相分类和原顶点集上的编辑稳定性。

本轮没有改动既有 Theorem 9.1 的证明，没有推进已排除的 Theorem 1.4。定理计数不用于估算主定理的完成百分比。

## 11. 复现与交付

固定 Lean 为 `4.35.0-rc2`，mathlib 为 `065356127b1dc0016f66b7283ce0ce2c4055aa55`。原稿 `source/turan_universality_V5.tex` 的 SHA-256 保持为 `9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。

```sh
python3 docs/verification/v5-complete-rooted-2026-12-10/prepare-v5-complete-rooted-audit.py generate
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension > docs/verification/v5-complete-rooted-2026-12-10/v5-complete-rooted-build.log 2>&1
lake env lean V5ThreeAxioms.lean > docs/verification/v5-complete-rooted-2026-12-10/v5-complete-rooted-axioms.log 2>&1
lake env lean V5StructuralAxioms.lean > docs/verification/v5-complete-rooted-2026-12-10/v5-suspension-axioms.log 2>&1
python3 scripts/check-lean-sources.py > docs/verification/v5-complete-rooted-2026-12-10/v5-complete-rooted-source-policy.log
python3 docs/verification/v5-complete-rooted-2026-12-10/check-phase-evidence.py --lean /absolute/path/to/pinned/lean
```

交付包括源码 ZIP、完整 Git bundle、相对 `c8b5af4` 的补丁、此报告、验证 JSON 和文件哈希清单。代码在本地形成检查点，未向远程 GitHub 推送。
