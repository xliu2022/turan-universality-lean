# V5 继续形式化：有限随机归约、内层保留与亏损传递

日期：2026-12-09。分支：`v5-common-frame-continuation`。

本轮起点：`187cf971fc1f450a88d1236b5933ef83fee2c31e`。

## 1. 这轮推进到了哪里

此前已完成实际宏观优化、有效近似、模糊质量消除和物理等号结构。这轮证明了有限随机归约的实际构造：按原质量选择一个内层端点，完整保留原内层图，随后反复合并一对没有共同外层边的正权重数据点，直到正权重数据支撑两两被覆盖。

证明从实际有限边集出发。端点选择及每次合并的期望恒等式均已逐边、逐坐标证明，有限终止也已证明。整个过程不是一个只有“期望正确”字段的待实现接口。终点的类别质量处罚、三次活动质量处罚以及高分事件上的类别界，已经有可直接调用的传递定理。

此外，优先合并活动点的过程已单独构造，之后继续合并外部数据点，使终点真正满足完整的归约条件。这使精确的三次增益与系数饱和结论有了实际有限操作的依据。

Theorem 9.1 的四项已完成结论保持不变。加强后的完整 Theorem 1.3 尚未完成；Theorem 1.4 / ZFC 独立性仍排除。

## 2. 以正式 V5 原稿为准

本轮核对的是已保存的正式 `turan_universality_V5.tex`，SHA-256：

```text
9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291
```

主要对应“Reduction preserving the inner hypergraph”小节以及下列标签：

| 正式 V5 内容 | 本轮对应内容 | 范围 |
| --- | --- | --- |
| `lem:v12-protected-cloning` | 原端点选择律、逐边外层平均恒等式、保留完整实际内层图 | 概率与多项式部分；具体守卫失败模式的逆向映射尚未完成 |
| `prop:v12-protected-reduction` 的有限归约步骤 | 实际合并、严格减少支撑、有限概率树、两阶段构造 | 已构造有限粗表示；全体合法表示上确界、双向合法展开、halting 判别尚未完成 |
| `lem:v12-active-first` 的有限操作与增益 | 优先合并活动点，再完成外部归约；精确三次矩与亏损估计 | 使用明确的终点分数上界；极限对象抽样传递尚未完成 |
| `lem:v8-protected-role-masses` 的期望推导 | 坏事件估计、类别界传递、有限模型序列的收敛结论 | 终点的宏观界作为明确输入；尚未把全部具体 guarded 输出接入旧物理模型 |

早先蓝图中的通用有限概率思路适用，但本轮定理编号和适用范围均以这份正式 V5 为准，不把辅助草稿的局部命题当作正式稿的完整结论。

## 3. 输入是真实的外层与内层边集

设 `G` 是外层有限超图，`J` 是实际三均匀内层图，二者初始位于同一有限载体。指定可合并的数据集 `D`、内层支撑集 `U⊆D` 和实际概率权重 `x`。要求每条 `J` 边都包含在 `U`，每条外层 `G` 边至多包含 `U` 中一个点。

这个外层条件已接回真正的根影：对每条边都含根的三均匀图，两个不同数据点共边，当且仅当存在一个实际根与这两个点组成一条边。因此，稿件中的根影独立端点集给出所需条件；终点的数据两两共边也等价于根影两两覆盖。

由三均匀性和上述支撑条件，外层、内层边集不交。新增 `ProtectedPayloadGraph.union` 是其实际并图，并已证明

\[
P_0=P_{G\cup J}(x)=P_G(x)+P_J(x).
\]

令

\[
a=\sum_{u\in U}x_u,\qquad
\omega=\operatorname{innerWeights}(U,x),\qquad
\kappa=P_J(\omega).
\]

当 `a>0` 时，`ω` 是原载体上的概率权重，且

\[
P_J(x)=\kappa a^3.
\]

`ProtectedPayload` 保存实际图 `J`、完整权重函数 `ω` 及其概率性证明。质量改为 `t` 时，原图上的权重是 `tω`，其实际多项式为 `κt³`。这里没有把 `κ` 换成 `J` 的 Lagrangian，也没有重新选择内层极值图。

`InnerEndpoints` 另定义实际端点集为所有内层边的并集，并提供定理：每个被抽中的端点都属于某条真实内层边。通用支撑版本允许支撑中有孤立点；实际端点版本消除了这个额外自由。它仍不代替整套守卫语法的合法性证明。

## 4. 两个随机步骤已经实际构造

### 4.1 选择一个原端点

在 `a>0` 时，以 `x_u/a` 的概率选择 `u∈U`，把粗表示中的全部 `U` 质量放到这个点，其余 `U` 点粗权重归零。`U` 外权重保持。

选择律是一个真正有限的概率树。每个叶子选择的都是原来权重严格为正的端点；零权重点不会成为叶子。逐坐标和逐边证明了

\[
\mathbb E[x'_v]=x_v,\qquad
\mathbb E[P_G(x')]=P_G(x),\qquad
x'_u=a.
\]

因此任意固定类别 `A` 的质量都保持期望，无论类别是否恰好等于一个物理类型。每个结果仍携带同一个 `J,ω`，所以内层贡献固定为 `κa³`。

### 4.2 合并一对没有共同外层边的点

若正权重点 `v,w` 不同，且没有外层边同时包含它们，令其质量为 `s,t`。以概率 `s/(s+t)` 把质量合到 `v`，以概率 `t/(s+t)` 合到 `w`。

从实际边乘积直接证明了

\[
\mathbb E[P_G(x')]=P_G(x),\qquad
\mathbb E[x'_z]=x_z\quad\text{对每个固定 }z.
\]

若其中一个点携带内层图，它存活时保留完整图并取得合并后的质量，死亡时内层贡献为零。此时

\[
\mathbb E[\text{内层得分}]-\text{原内层得分}
=\kappa st(2s+t)\ge0
\]

（这里 `s` 是活动点质量）。因此总得分期望不下降。

每次操作严格删去一个正权重数据坐标，且原来零权重的坐标以后不会重新出现。`FiniteDecoratedReduction.exists_certificate` 用这个严格下降量构造了有限归约树。若开始有 `n` 个正权重数据点，后续合并的最大次数不超过自然数意义下的 `n−1`；`n=0,1` 的情形也包括在内。

这个次数界针对合并阶段。端点选择本身的有限二叉编码另有分支深度，不能把整棵两阶段概率树的深度也直接说成 `n−1`。

## 5. 两阶段的总定理

`ProtectedRandomReduction.exists_certificate_with_inner` 从实际并图出发构造完整有限概率律。终点状态记录所选原端点 `u` 和终点粗权重 `y`。已证明：

- 每个结果都是概率权重，正权重数据支撑两两被实际外层边覆盖；
- `D` 外每个坐标逐结果不变，根版本因此逐个保持所有根权重；
- 任意原坐标和固定类别的总质量保持期望；
- 原内层支撑中，除选中的活动点以外，其余点的粗权重始终为零；
- 终点活动质量 `A=y_u` 满足 `E[A]=a`；
- 外层得分期望精确保持，完整装饰得分满足 `P₀≤E[P_terminal]`。

这个总定理不需要任何全局内层 Lagrangian 界，所用 `κ≥0` 由原图和非负权重直接推出。它没有把此前模糊质量删除定理中的全局 Lagrangian 假设自动改弱；旧删除 API 保持原样。

终点目前是带完整内层装饰的有限粗表示。逐个把终点展开成满足具体 V5 禁止模式的实际 guarded 图，以及证明展开没有引入新的失败模式，仍是后续工作。当前定理没有把“合法”这个目标结论作为一个隐蔽结构字段。

## 6. 亏损与近极值质量如何传回原图

令初始分数为 `P₀`，终点分数为 `P`。若每个终点 `P≤F`，则

\[
0\le\mathbb E(F-P)\le F-P_0.
\]

对于任何保持期望的类别质量 `w`，若终点逐点满足 `d w≤F-P`，则

\[
d w_0\le F-P_0.
\]

对于活动质量，已证明有限概率树上的三次 Jensen 不等式，因此

\[
dA^3\le F-P,\quad d\ge0
\quad\Longrightarrow\quad
da^3\le F-P_0.
\]

这些是可直接接到实际归约证书上的定理，不要求用户重新证明期望保持或得分不下降。

再令高分阈值为 `B−η`，其中 `F≥B, η>0`。坏事件概率满足

\[
\Pr(P<B-\eta)\le\delta,
\qquad
\delta=\frac{F-P_0}{\eta}.
\]

若某终点类别质量 `Y` 总在 `[0,1]`，高分时满足 `L≤Y≤U`，并且 `L,U≥0`，则原质量 `y=E[Y]` 满足

\[
L(1-\delta)\le y\le U+\delta.
\]

还证明了允许每一项有不同有限载体的序列版本：当 `P₀,n→F` 时，期望亏损、坏事件概率和带固定正处罚系数的质量都趋于零；任意严格放宽的类别区间最终成立。根坐标在每个结果中保持相同，所以可用一个得分至少达到期望的叶子直接传递高分根界。

这里的 `F` 仍是明确给定的终点上界。尚未在本轮将它定义并识别为全体合法 guarded/reduced presentations 的共同上确界或普通 Turán 密度。

## 7. 优先合并活动点的精确增益

对于已经选好活动点 `c` 的粗图，令其质量为 `a>0`，它所有正权重外部非邻点的总质量为 `b`。`ActiveFirstReduction` 实际构造优先处理这些非邻点的有限过程；活动点一旦死亡就停止这个阶段。它存活时吸收全部质量 `a+b`，否则质量为零，且期望活动质量保持 `a`。由此精确得到

\[
\mathbb E[A^3]=a(a+b)^2.
\]

`ActiveFirstCompletion` 随后只合并活动点以外的数据点，保持每个结果的活动质量不变，并证明最终正支撑满足完整归约条件。不是只在一个尚未完成归约的中间状态上使用终点上界。

把内层系数由 `κ` 提高到 `ℓ` 后，终点的精确期望增益为

\[
(\ell-\kappa)a^3+\ell ab(2a+b).
\]

在 `a>0, ℓ>0, κ≤ℓ`、终点得分均不超过 `F` 的条件下，原始亏损 `Δ=F−P₀` 控制

\[
\ell-\kappa\le\frac{\Delta}{a^3},
\qquad
b\le\frac{\Delta}{2\ell a^2}.
\]

精确极值时得到 `κ=ℓ` 且 `b=0`。端点选择之前的版本把 `b` 替换成选中端点的外部非邻质量 `b_u`，并控制

\[
N_U=\sum_{u\in U}x_u b_u=a\,\mathbb E_u[b_u].
\]

初始端点选择之前的实际图版本给出

\[
\ell-\kappa\le\frac{F-P_{G\cup J}(x)}{a^3},\qquad
N_U\le\frac{F-P_{G\cup J}(x)}{2\ell a}.
\]

`actual_rigidity_of_positive_gain` 在明确输入 `P_G(x)≤B<F=P_{G∪J}(x)` 后，还从实际分数分解推出 `a>0`，随后得到 `κ=ℓ,N_U=0`。

这里需精确区分上界前提的强弱：最终实际图接口的 `hbound` 量化固定 `G` 上每个 `u∈U` 和所有满足概率权重、`Reduced G D` 的 `y`，要求系数 `ℓ` 下的得分不超过 `F`。这个前提没有合法性谓词，比“只有合法终点才受上界控制”更强。应用到具体稿件时，仍需从守卫语法和 raw 优化结论推出这个统一界，或进一步把接口收紧到可达的合法终点。较底层的归约证书接口已经允许只在其实际叶子上提供上界。

原稿关于无限 guarded extremizer 的抽样论证仍未形式化。

## 8. 仍未完成的实质连接

1. 具体 V5 守卫语法及其所有扩展失败模式；复制外层行、块并与码补全的完整合法性证明。
2. 全部终点粗表示的合法实际图展开；随后识别全体 guarded/reduced presentations 的上确界。
3. 从目标禁图的 hom-free 性质导出所需内层系数界与统一间隙，并把这里的终点族接入已有物理删除和宏观界接口。
4. 有限 rooted sampling 到极限对象的证明，包括内层端点证书被抽样看到的概率和质量收敛。
5. 正增益迫使实际闭合原始计算柱，完成计算轮廓唯一性、两相分类及原顶点编辑稳定性。

本轮的概率构造和期望推导为这些工作提供可调用的有限定理，不意味着完整 Theorem 1.3 已经完成。

## 9. 验证、复现与模块清单

本轮新增 **24 个模块、277 条定理、325 个公共声明**。三均匀部分累计 110 个模块、1000 条定理、1216 个公共声明。

- 聚合构建成功：`3532` 个 Lake 任务，包含缓存重放。
- 新模块编译／linter 警告为零；构建日志重放 `82` 条已有依赖警告。
- 全部 `1216/1216` 个三均匀公共声明逐一完成公理检查，仅依赖允许的三项标准公理；其中 3 个声明不依赖公理、1 个只依赖 `propext`，其余依赖标准三项。
- 源码策略检查通过：`594` 个 Lean 源文件；没有新增证明空洞、自定义公理或 `native_decide`。原有 Challenge 的三个比较占位符保持不变。
- 旧三均匀 86 个模块、升阶 53 个模块及 7 个关键文件与本轮起点逐字节相同；公共入口覆盖全部 110 个三均匀模块。
- 升阶部分沿用已经记录的 447 个声明审计，其源码未变；本轮没有重新运行该部分的独立公理打印。
- 已完成独立交叉审阅：两阶段期望、严格支撑下降、内层实际归一化、完整 active-first 终态、非邻质量分母、正式 V5 对应与剩余前提。

复现命令使用仓库固定的 Lean 与 mathlib 版本：

```bash
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
python3 scripts/check-lean-sources.py
python3 docs/verification/v5-random-reduction-2026-12-09/prepare-v5-random-reduction-audit.py selftest
python3 docs/verification/v5-random-reduction-2026-12-09/prepare-v5-random-reduction-audit.py generate --repo . --lean V5ThreeAxioms.lean --expected /tmp/v5-random-reduction-audit-expected.json
lake env lean V5ThreeAxioms.lean > /tmp/v5-random-reduction-axioms.log
python3 docs/verification/v5-random-reduction-2026-12-09/prepare-v5-random-reduction-audit.py check --repo . --expected /tmp/v5-random-reduction-audit-expected.json --log /tmp/v5-random-reduction-axioms.log
```

归档中的原始审计清单记录了本轮工作目录；以上命令先生成当前检出的本地清单，再运行检查。该检查要求公共声明完整覆盖、无重复、源文件和审计驱动哈希不变，并仅允许标准公理 `propext`、`Classical.choice`、`Quot.sound`。

本轮未运行新的 Palomar Comparator 比对或独立内核重放；已有 V4 正式记录不能用来代替本轮 V5 新增声明的外部验证。

| 新模块 | 新定理数 |
| --- | ---: |
| `ActiveFirstCompletion.lean` | 16 |
| `ActiveFirstReduction.lean` | 14 |
| `ActiveFirstRigidity.lean` | 6 |
| `DecoratedMerge.lean` | 7 |
| `FiniteCloneLaw.lean` | 17 |
| `FiniteDecoratedReduction.lean` | 10 |
| `FiniteLawAttach.lean` | 6 |
| `FiniteLawConstruction.lean` | 4 |
| `FiniteLawTransfer.lean` | 13 |
| `FiniteReductionLaw.lean` | 33 |
| `InnerEndpoints.lean` | 8 |
| `ProtectedActiveNonneighbors.lean` | 10 |
| `ProtectedActiveRigidity.lean` | 8 |
| `ProtectedPayload.lean` | 14 |
| `ProtectedPayloadGraph.lean` | 9 |
| `ProtectedRandomReduction.lean` | 6 |
| `RandomClonePolynomial.lean` | 22 |
| `RandomMergeArithmetic.lean` | 11 |
| `RandomMergePolynomial.lean` | 21 |
| `RandomReductionConvergence.lean` | 4 |
| `RandomReductionTransfer.lean` | 17 |
| `ReductionCertificateTransfer.lean` | 7 |
| `RootShadow.lean` | 6 |
| `RootedRandomReduction.lean` | 8 |
