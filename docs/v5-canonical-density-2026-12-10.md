# V5 形式化进展：canonical 同态闭包、实际有限禁图与密度转移

日期：2026-12-10（北京时间）。

本轮基线：`547c0d1fa04e5e1ff309e4b0b573f5c71e226fac`。

## 本轮结论

**已经把“给定有限规则表后的普通根消去”接到了普通 Turán 密度，并把所有输出禁图族的自由图接到了真实规范归约。**

给定内层图 `P`、根码表 `E`、载荷类型、根块映射及有限正规则表 `L`，现在实际计算一个普通有限三图族 `RootedCompleteCanonical.family P E payload block L`，并在 Lean 中证明：

\[
\pi\bigl(\operatorname{RootedCompleteCanonical.family}(P,E,\ldots,L)\bigr)
 =6\,\operatorname{modelSupremum}(P,E,\ldots,L).
\]

右侧的 `modelSupremum` 由全部实际有限完整合法模型及其实概率权重定义。它没有被直接指定为论文中的数值公式。论文具体机器规则的构造，以及这个上确界等于原稿的 \(F_\beta(\ell_\beta)\)，仍需完成。

与此同时，任意避开新普通禁图族的概率加权图，都能经过实际正支持压缩、合法部分根呈现和已有规范归约，得到一个真实 `NormalizedReduced` 图，得分不下降。对于非负阈值 \(b\)，还证明了：

\[
6b<\pi(\mathcal G)
\iff
\text{存在一个实际有限规范终态，其得分大于 }b.
\]

本轮新增 **12 个模块、167 个定理、192 个公开声明**。这使原稿 `def:v12-canonical-class` 和 `lem:direct-canonical-family` 在给定有限输入的三均匀实例上形成完整证明链；没有把它扩大为加强版 Theorem 1.3 已经全部完成。Theorem 1.4 继续排除。

## 1. 从上轮的普通合法类出发

对实际有限根标记图目录 `F`，记

\[
\mathcal D_F=\{G:\operatorname{Admits}(F,G)\}.
\]

`Admits` 表示存在一个部分单射根指定，使其准确的根／数据呈现避开 `F`。数据载体是未被指定为根的真实顶点补集。

上轮已经构造普通有限禁止基 `OrdinaryRootElimination.basis F`。本轮 `RootedOrdinaryLagrangian.admits_iff_familyFree` 把等价推广到任意有限顶点载体：

\[
G\in\mathcal D_F
\iff
G\text{ 避开 }\operatorname{basis}(F)\text{ 的所有普通子图嵌入}.
\]

“普通子图嵌入”在代码中是全局单射、保边的映射，不要求诱导性。这个类及其禁止基与随后构造的 canonical 输出族是不同对象。

定义实际未归一化得分上确界

\[
\Lambda_F=\sup\Bigl(\{0\}\cup
\{p_G(x):G\in\mathcal D_F,\ x\text{ 是实概率权重}\}\Bigr).
\]

`RootedOrdinaryLagrangian.classLagrangian` 正是这个量。已经证明 \(0\le\Lambda_F\le1/6\)、任意合法图的得分上界，以及严格超越非负阈值的真实有限加权见证等价。

这里要区分归一化：本工程 `RGraph.edgePolynomial` 是 \(p_G\)；非空有限载体上，`RGraph.lagrangian` 等于 \(\max_x6p_G(x)\)，其统一定义为在可达值中插入零后的上确界，因而空载体取零。本轮的类上确界 \(\Lambda_F\) 不包含因子 6。

## 2. 实际 canonical 类与可判定性

`RootedCanonicalClass.Canonical` 定义

\[
\mathfrak C_F=\{G:G\to D\text{ 对某个有限 }D\in\mathcal D_F\}.
\]

这里的箭头是普通超图同态，允许识别不共边的顶点，不固定源图上的根名字。

已证明以下具体结论：

- 每个 canonical 有限图都映到一个合法的实际简单同态像，目标阶数不超过源图阶数，孤立源点也包含在像分解中。
- `canonicalTargets` 实际枚举这些有限简单像并逐个检查 `Admits`；`canonicalDecidable` 则通过等价的有界目标与有限函数枚举实现判定。
- canonical 类对普通子图、普通同态逆像、诱导子图和 blowup 封闭。
- 它恰好是合法 base 图的有限 blowup 的子图闭包；每个 base 顶点取至多源图阶数个 clone 槽位就足够给出嵌入。
- 若原图 covers pairs，则任何普通同态都单射，因此 canonical 与 `Admits` 精确等价。

这些不是把可判定性、同态闭包或有界像存在性作为接口假设，而是对实际有限图目录的证明。

## 3. 根类分割与 collapsed-union 也已经实现

原稿的分割刻画进一步要求：只合并同一个根类，所有数据顶点分别保留。本轮使用实际标签函数

\[
\theta:V(G)\to\operatorname{Option}(\mathrm{Roots}),
\qquad
\mathrm{Data}(\theta)=\{v:\theta(v)=\mathrm{none}\}.
\]

`collapse θ` 把同一根类的顶点映到该根标签，把每个数据顶点映到自己的单独位置。`RootedCanonicalPresentation.graph G θ` 的边是原图边的实际投影。

核心结论 `canonical_iff_presents` 为

\[
G\in\mathfrak C_F
\iff
\exists\theta,\quad
G\to\operatorname{graph}(G,\theta)
\quad\text{且}\quad
\operatorname{graph}(G,\theta)\text{ 避开根目录 }F.
\]

已经证明第一项准确等价于“没有一条边两次使用同一根类”。在合法呈现下，投影图边集恰好是所有原边投影，定义中的三元边过滤没有删掉任何原边。

`Presents.precomp` 沿普通同态拉回具体标签，而不重新选择一个无关分割。`legalPartitions` 给出另一种可计算判定：枚举顶点的根／数据标签，总数至多 \((q+1)^{v(G)}\)。

另外，`rooted_free_admits` 证明任意实际根标记合法图在忘掉名字后都属于普通 base 类。这是后面加权问题双向相等的必要桥梁。

## 4. 最终普通有限族及显式阶数界

令 \(q\) 为根数，\(w\) 为目录 `F` 中最大源图阶数。取

\[
B=w\sum_{j=0}^{q}(qw)^j,
\qquad M=B+\binom B2.
\]

上轮有界根搜索已经证明：\(\mathcal D_F\) 的任何非成员含有阶数至多 \(B\) 的非成员。本轮定义实际有限输出

\[
\mathcal G_{F,M}
=\{A:v(A)\le M,\ A\notin\mathfrak C_F\}.
\]

`RootedCanonicalFamily.family F M` 枚举所有相应的 `Fin k` 上的普通三图，调用已证明的 canonical 判定。它不需要枚举无限目标，也不需要对同构类作非计算选择。不同编号可能重复表达同一个同构类型，不改变其禁止语义。

这个输出族已证明对简单同态像封闭，因而

\[
\operatorname{familyFree}(\mathcal G_{F,M},G)
\iff
\operatorname{familyHomFree}(\mathcal G_{F,M},G).
\]

这项等价属于**本轮新构造的 canonical 输出族**；没有把上轮普通根消去基的 embedding 禁止直接改称 HomFree。

对于完整编译器，若内层源图阶数为 \(n\)、规则核心数至多 \(c\)、原子数至多 \(a\)，可以使用

\[
w=q+\max\{n,6,c+2a\},\qquad
B=w\sum_{j=0}^{q}(qw)^j,
\qquad v(A)\le B+\binom B2.
\]

`RootedCompleteCanonical.cutoff_le` 与 `family_order_le` 已经把这个界接到实际完整输入 `P,E,payload,block,L`。

## 5. pair-covered 自由图为什么属于合法 base 类

本轮证明 `admits_of_pairCovered_free`：当 cutoff 至少为上述 \(M\) 时，每个 covers pairs 的输出族自由图都在 \(\mathcal D_F\) 中。

证明使用一个真实普通小障碍 \(A\)。对 \(A\) 的每对顶点加一个私有第三点和一条三边，得到 `A.pairExtension`。它的阶数精确为

\[
v(A)+\binom{v(A)}2.
\]

如果这个扩张能映到某个合法 base 图，覆盖边会迫使同态在原始核心 \(A\) 上单射，于是 \(A\) 嵌入一个合法图，与其非成员性质矛盾。因此扩张非 canonical。

另一方面，若 \(A\) 嵌入一个 covers pairs 的主图，就可以为每个核心点对选一条覆盖边，把私有第三点同态送到其第三点。不同私有点允许映到同一个实际顶点。输出族已经证明 ordinary-free 与 hom-free 等价，因此这样的同态足以产生矛盾，无需错误地要求所有私有点在主图中互异。

这条证明保留孤立核心位置，并覆盖空图、单点及无边输入；pair-covered 结论没有额外的“每个输入图都有边”前提。

## 6. 原稿直接 canonical 密度引理已经接通

### 上界

对任意输出自由图 \(G\) 及实概率权重 \(x\)，旧的实际质量转移给出权重 \(y\)，满足

\[
p_G(x)\le p_G(y),
\]

且正支持的实际诱导图 covers pairs。它仍然输出自由，因而由上节属于 \(\mathcal D_F\)。所以

\[
p_G(x)\le\Lambda_F,
\qquad
G.\mathrm{lagrangian}\le6\Lambda_F.
\]

这里没有假定原来的任意自由图都 canonical。合法性在真实压缩后的正支持上获得。

`minimumSupportMaximizer_support` 还证明，最小正支持的实际最优权重，其正支持确实合法并且 covers pairs。

### 下界

每个合法 base 图都 canonical，因而避开输出族的所有同态。已有实权重／有理 blowup 的普通密度下界适用于每一个这样的图及权重。对全部真实得分取上确界，得到 \(\pi(\mathcal G_{F,M})\ge6\Lambda_F\)。

结合两边：

\[
\boxed{\pi(\mathcal G_{F,M})=6\Lambda_F.}
\]

`RootedCanonicalDensity.density_eq` 不是把 \(\Lambda_F\) 作为一个已经给出的界，而是使用 `RootedOrdinaryLagrangian.classLagrangian` 的实际定义。增加 cutoff 超过充分阈值后，密度也已证明不变。

### 无边退化情况

任意给定目录可能不允许某些无边图。本轮的密度等式仍不需要额外排除它们：若输出族全部成员有边，使用普通极值密度的标准上界；若含无边禁止图，足够大阶数没有自由主图，工程采用的普通极值数约定给出密度零，与同一公式一致。

“所有输出禁止图都有边”和“每个阶数都有 canonical 极值图”的独立结论保留其明确前提，不从任意目录无条件推出。

## 7. 对称化结构与同阶极值图

`RootedCanonicalStructure.canonical_of_symmetrized_free` 已证明每个对称化的输出自由图 canonical。其独立孪生商图是原图的实际嵌入子图，并 covers pairs，因此先属于 base 类；普通孪生投影再把 canonical 性拉回原图。

`exists_canonical_symmetrization` 在原来的顶点载体上产生一个真实对称化 canonical 图，边数不减少，并有普通同态映回输入图。

若输出族所有成员有边，则每个阶数都有自由主图。此时 `exists_canonical_extremal` 给出同阶的 canonical、对称化图，其边数恰好等于普通极值数。

这些是精确有限图结论，不是任意近极值图的编辑稳定性，也没有给出论文要求的两相分类。

## 8. 加权呈现与完整模型的上确界

`PartialRootedWeights.weights` 保留每个真实普通顶点的权重，给缺席根标签权重零。已证明：

- 总质量和概率权重精确保留；
- 实际边多项式精确相等；
- 对任意有限测试图，全部加权同态密度精确相等，包括有孤立点的测试图；
- 正 uniformity 下，原图与呈现的归一化 Lagrangian 精确相等，空普通载体也覆盖。

`RootedWeightedSupremum.exists_numbered_model` 进一步精确编号数据点，不增加默认数据点、不填充额外孤点，并保持根权重逐点不变。

因此 rooted 与 ordinary base 的可达得分集合本身相等，而不仅是它们的上确界相等。两侧都显式插入零，以兼容空模型类。

`RootedCompleteDensity.modelWeightedValues` 使用实际 `DecodedModelNormalization.IsModel`，外层、内层及端点全部由实际图计算。输入规则正性 `hpos` 通过已经证明的 `RootedCompleteCompiler.model_iff` 把它与完整实际禁图目录连接。因此最终证明

\[
\pi(\mathcal G(P,E,\ldots,L))
=6\sup\{0,\ p_H(x):H\text{ 满足完整实际模型条件， }x\text{ 为概率权重}\}.
\]

对于一般给定 `P,E,L`，这个上确界尚未等同原稿专属机器参数的尖锐公式。该等同依赖后续的具体机器语法和极值论证。

## 9. 所有普通自由图已经进入真实规范归约

`RootedCanonicalReduction` 先把普通 canonical 图映到一个不超过原阶数的合法有限目标，将权重按同态纤维求和，再转为精确部分根呈现。其得分不下降，缺席根权重为零。

`RootedFreeReduction.exists_normalized_reduced` 在此之前加入实际正支持压缩，因而适用于**任意**输出自由图。它产生实际 \(D,\mu,K,z\)，证明：

1. \(v(D)\le v(G)\)。
2. `graph D μ` 避开完整根标记图族。
3. `inner K = inner (graph D μ)`。
4. `NormalizedReduced` 的全部条件成立，包括实际族避免、代码补全与根块取并的不动点、概率权重及正确的端点归约分支。
5. 未指定根的终态权重仍为零。
6. \(p_G(x)\le p_K(z)\)。

这里保留的是进入最后归约的合法呈现的内层图，没有声称在前面的普通同态商或正支持压缩中保留一个尚未指定的“原内层”。

后续只要证明实际规范终态得分均至多 \(B\)，即可推出所有普通自由图的同一得分界；若 \(B\ge0\)，则普通密度至多 \(6B\)。反过来，任意实际规范终态给出密度下界。如果一个终态恰好达到统一上界，便得到密度等于 \(6B\)。

另外，对 \(b\ge0\)，`lt_density_iff_normalized_reduced` 已证明严格阈值的双向真实见证等价。**具体终态的尖锐上界不是本轮证明结果**，相应接口保留清楚的 `hB` 假设。

全部 weighted hom profile 的精确保持仅属于部分根重表示；普通同态推前给出单向比较，而后续规范归约仅保证得分不下降，没有宣称保持所有 profile。

## 10. 新模块清单

| 模块 | 定理 | 公开声明 | 主要作用 |
| --- | ---: | ---: | --- |
| `RootedOrdinaryLagrangian` | 12 | 14 | 实际普通合法类与未归一化得分上确界 |
| `RootedCanonicalClass` | 17 | 20 | 普通同态闭包、有限像、可计算判定 |
| `RootedCanonicalPresentation` | 27 | 36 | 实际根类分割、数据分离的投影图、分割枚举 |
| `PartialRootedWeights` | 20 | 22 | 精确权重、得分、全部加权同态 profile 与 Lagrangian |
| `RootedWeightedSupremum` | 15 | 17 | 精确数据编号及 rooted／ordinary 可达得分集合相等 |
| `RootedCanonicalFamily` | 24 | 27 | 实际有限 canonical 输出族、同态像闭包、pair-covered 转移 |
| `RootedCanonicalStructure` | 4 | 4 | 实际 canonical 对称化及同阶极值见证 |
| `RootedCanonicalDensity` | 13 | 13 | 所有自由图上界、最优支持及无附加退化前提的密度等式 |
| `RootedCompleteCanonical` | 8 | 9 | 给定完整模型规则的实际普通输出族及阶数界 |
| `RootedCanonicalReduction` | 8 | 9 | 普通 canonical 图接完整真实规范归约 |
| `RootedCompleteDensity` | 12 | 14 | 普通密度等于实际完整模型得分上确界的六倍 |
| `RootedFreeReduction` | 7 | 7 | 任意普通自由图接归约、终态上下界与严格阈值见证 |
| **合计** | **167** | **192** | **12 个新模块** |

另附 [原稿对应及数学范围审查](v5-canonical-density-scope-2026-12-10.md)。

## 11. 验证记录

冻结后的统一构建、两份声明公理审计和综合证据核对全部通过。证据位于 `docs/verification/v5-canonical-density-2026-12-10/`，完整逐项结果为其中的 `v5-canonical-density-verification.json`。

| 项目 | 核验结果 |
| --- | --- |
| 两个 V5 公开总入口的统一构建 | **3,617 个 Lake 作业，退出码 0**；作业数包含匹配缓存重放，不等于新编译项目文件数。 |
| StructuralThree | **191 个模块、1,799 个定理、2,229 个公开声明**，全部声明的公理日志恰好覆盖一次。 |
| StructuralSuspension | **53 个模块、370 个定理、447 个公开声明**，全部声明的公理日志恰好覆盖一次。 |
| 合计公理依赖 | **2,676 个声明**全部只依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集。 |
| 相对上轮新增 | **12 个模块、167 个定理、192 个公开声明**。 |
| 源码策略 | 检查 **677 个 Lean 源文件**；仅保留原 `Challenge.lean` 中 3 个声明比较占位，无新增证明洞、自定义公理或 `native_decide`。 |
| 旧成果保留 | 上轮 **179 个三均匀模块、53 个升阶模块、7 个受保护文件、4 个核验控制文件**逐字节不变，全部旧声明保留。 |
| 警告 | 构建日志有 85 条旧模块／依赖警告；**本轮 12 个新模块警告为 0**。两份公理审计均成功退出。 |
| 工具链与输入 | 固定 Lean 版本及提交一致；**9 个依赖**处于固定提交，受版本管理的依赖源码干净；V5 原稿哈希不变。 |

本轮没有重新运行 Palomar Comparator，也没有运行 NanoDa／con-ron 等独立内核复核。这里报告的是固定 Lean 版本下的构建、声明公理依赖和源码／证据检查，不把旧 V4 的外部注册认证解释成本轮 V5 的外部认证。

## 12. 加强版 Theorem 1.3 仍未完成的部分

这轮已经完成给定目录的 canonical 闭包、直接有限普通族与密度转移，因此不再把这一整块列为未完成。

仍需完成的主要内容是：

1. **论文的具体输入构造。** 根码族、完整机器规则表及实际物理规则的覆盖，和原稿 \(\mathcal D_\beta\) 的准确对应。`P,E,L` 仍是输入，当前结论没有自动产生全部机器专属数据。
2. **具体规范终态的尖锐分析。** 从正增益或小缺陷提取计算核心、相位完成态，并把实际 `modelSupremum` 识别为原稿 \(F_\beta(\ell_\beta)\)。已有宏观优化和有限归约需要在这个实际机器实例上继续连接。
3. **极限分类与稳定性。** 完整两相结构、整个内层极值空间的实现及逆向识别、抽样／紧致性连接和原顶点集上的编辑稳定性。
4. **整条有效性。** 从机器输入到最终普通图族的编码后 `Primrec` 证明；这里的有限目录枚举及 canonical 判定可计算，不直接等同于全部机器编译器已经有原始递归证明。

没有完成百分比或运行时间估计。Theorem 9.1 的既有证明保留；Theorem 1.4 不在范围内。

## 13. 复现与交付

固定 Lean `4.35.0-rc2`，mathlib 提交 `065356127b1dc0016f66b7283ce0ce2c4055aa55`。原稿 `source/turan_universality_V5.tex` 的 SHA-256 仍为 `9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。

```sh
python3 docs/verification/v5-canonical-density-2026-12-10/prepare-v5-canonical-density-audit.py generate
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension > docs/verification/v5-canonical-density-2026-12-10/v5-canonical-density-build.log 2>&1
lake env lean V5ThreeAxioms.lean > docs/verification/v5-canonical-density-2026-12-10/v5-canonical-density-axioms.log 2>&1
lake env lean V5StructuralAxioms.lean > docs/verification/v5-canonical-density-2026-12-10/v5-suspension-axioms.log 2>&1
python3 scripts/check-lean-sources.py > docs/verification/v5-canonical-density-2026-12-10/v5-canonical-density-source-policy.log
python3 docs/verification/v5-canonical-density-2026-12-10/check-phase-evidence.py --lean /absolute/path/to/pinned/lean
```

交付包括源码 ZIP、完整 Git bundle、相对 `547c0d1` 的补丁、此报告、验证 JSON 和文件哈希清单。源码在本地形成检查点，未向远程 GitHub 推送。
