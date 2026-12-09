# V5 形式化进展：结构悬挂定理的四项结论

日期：2026-12-09（Asia/Shanghai）

## 结论

**V5 Theorem 9.1 的四项数学结论已经合并为一个 Lean 定理，并通过编译与公理审计。**

公开入口是：

```lean
import TuranUniversality.StructuralSuspension.Main

TuranUniversality.StructuralSuspension.structural_suspension
TuranUniversality.StructuralSuspension.outputFamily_specification
```

给定有限三图禁族 \(F\)，每个成员有边，且
\(\pi(F)\ge \mu_0>3/4\)，代码构造一个有限的 \((s+3)\)-均匀禁族
\(\mathrm{outputFamily}(F,s)\)，并证明下面四项。令 \(r=s+3\)。

| 论文结论 | 已证明的内容 | 主要文件 |
| --- | --- | --- |
| (i) 密度公式 | \(\pi(H)=\frac{27r!}{6r^r}\pi(F)\) | `DensityScaling.lean` |
| (ii) 近极值结构 | 任意普通 \(H\)-free 近极值序列，在原顶点集上与完整悬挂积相差 \(o(n^r)\) 条边；每个根类比例趋于 \(1/r\)，数据类比例趋于 \(3/r\)；实际数据子图是 \(F\)-hom-free 且趋于内层极值密度 | `OrdinaryStructure.lean` |
| (iii) 极值空间 | 平衡悬挂给出整个普通极值空间之间的同胚，并有明确的逆坐标公式 | `ProfileExtremal.lean`、`ProfileTopology.lean` |
| (iv) 有限模板稳定性 | 内层对一个固定有限模板稳定，则外层对它的悬挂模板稳定；保留角色重数，并固定每个阶数的取整人数 | `FiniteProfileStability.lean` |

总定理的输入没有额外假设“图已经 canonical”“存在框架”“已经顶点可扩张”或
“外层极值对象已经属于悬挂像”。这些中间性质均在证明中建立。

本轮主证明提交：

```text
c4d3e14bc3e971c96e6856e7dd248817bc708690
Prove all four structural suspension conclusions and profile recovery
```

## 1. 有限禁族是怎样构造的

代码直接枚举顶点数不超过显式整数上界的全部标号图，保留其中不能呈现为合法悬挂子图的图。

合法呈现具有 \(s\) 个根类和一个数据类；每条边在每个根类恰取一个点，并在数据类取三个点。
内层图由实际外层边的数据三元组投影得到，并要求它是 \(F\)-hom-free。

截断值同时容纳两种有限障碍：

- 加入一个顶点时，所有可能角色均失败的共同证据；
- 把小非 admissible 图补成覆盖每对顶点的图时所需的顶点数。

定义位于 `Parameters.lean`：

```lean
outputCutoff F s
outputFamily F s
```

两者都是普通可执行的 `def`。构造只读取有限图 \(F\) 和自然数 \(s\)，
**不需要 \(\pi(F)\) 的精确值，也不读取 \(\mu_0\)**。下界只用于证明结构与稳定性。

形式化保留输入禁图中的孤立点，枚举所有标号代表；论文证明先删孤点并对同构类取代表。
因此得到的具体列表可以更大，但它满足同一存在性定理。代码没有强行宣称两份列表逐项相等。

这里的有效性是已实现的可判定有限枚举。尚未为这条新输出构造证明独立的
`Primrec₂` 编码和解码正确性定理；旧结构编译器处理的是另一类高均匀度对象，不能拿它代替。

## 2. 从任意自由图到悬挂结构

核心进展是把共同框架接到了实际的有限障碍和稳定性定理上。

首先，若给新顶点尝试一个角色，失败只能由某条边的角色数不对，或某个禁图同态出现而引起。
对所有角色保留有限条实际外层边，得到共同失败证据。这里保留的不只是新出现的数据三元组：
把新顶点放进根类时，旧边也可能增加投影三元组，因此旧边的实际提升同样纳入证据。

接着，利用近极值最小度条件找到同一个悬挂四面体框架；指定的有限多个根顶点可以分别替换框架中的对应根。
这些替换框架和数据顶点的关联边共同固定证据顶点的角色，排除另一套分部绕过失败证据的可能。

由此证明真正的顶点可扩张性，再使用旧工程中已证明的度稳定性工具，从任意普通自由近极值图删去少量低度顶点，得到 canonical 子图。
最后把它在原顶点集上补成完整悬挂积，证明编辑距离趋零。

对应文件包括：

```text
RoleFailures.lean
PinningCertificate.lean
FiniteExtension.lean
DeletedPresentation.lean
UniformReplacement.lean
VertexExtension.lean
DegreeStability.lean
NearExtremalEdit.lean
OrdinaryStructure.lean
```

实际数据图的载体是数据顶点子类型 `DataVertex θ`，不是仍含全部根顶点的形式上的内层载体。
其阶数趋于无穷、hom-free 性和归一化边数极限都已证明。
早期数据类为空的情形已在权重转换和稳定性传递中处理。

## 3. 同胚覆盖整个极值空间

正向悬挂映射 `profileMap` 是对有限角色分配求和定义的连续映射。
代码先证明该公式对实际有限加权图成立，再延伸到普通极限 profile。

满射性从任意外层极值 profile 出发：取其普通自由近极值逼近图，应用已经证明的编辑结构，
抽取归一化数据图的极限，再证明原 profile 正是该内层极限的平衡悬挂。

单射性通过实际同态的分解与恢复测试证明。设 \(K=K_4^{(3)}\)，对没有孤点的三图测试 \(A\)，
外层 profile \(Z=\Sigma_r(W)\) 满足

\[
t(A,W)=
\left(\frac r3\right)^{v(A)}
\frac{t(S*(K\sqcup A),Z)}{t(S*K,Z)}.
\]

分母为正由 \(\pi(F)>3/4\) 保证。含孤点的测试先缩到支持集，无边测试单独处理，
因此恢复的是全部坐标。

在这一基础上，代码得到整个极值空间的同胚：

```lean
SuspensionProfiles.extremalHomeomorph
SuspensionProfiles.extremalHomeomorph_symm_eq_recoveryProfile
```

另外已经证明唯一极值 profile、两相紧集分解和精确分离坐标可以沿悬挂传递。
两个同阶的刚性测试所需的共同系数是

\[
s!\,r^{-s}\left(\frac3r\right)^{v(A)} >0.
\]

这些是后续 Theorem 1.3 的升维工具；它们自身不构造新的三均匀起点。

## 4. 固定有限模板的稳定性没有弱化

`FiniteProfileSuspension.lean` 以多重集记录允许的角色组合，因此保留同一角色在一条边上出现多次的情形。
外层模板的边恰好由每个根角色一次和一个内层允许三重集组成。

内层稳定性先应用于真正的数据图。随后使用悬挂积的精确编辑公式，把内层编辑转到原外层载体；
再依据根类和数据类比例极限，把各角色人数调整到一套事先固定的 floor/ceil 计数。
这些额外编辑仍是 \(o(n^r)\)。

最终结论使用旧工程公开的同一个 `Registry.Structural.StableWithPattern` 谓词。
输出模板和计数函数在输入近极值序列之前已经固定，没有随序列选择不同模板。

## 5. 验证记录与可信边界

聚合入口 `TuranUniversality/StructuralSuspension.lean` 包含 **53 个模块**。
本目录累计有 **370 条公开定理**；加上 77 个公开定义、缩写和结构，
`V5StructuralAxioms.lean` 对 **447 个声明**执行传递公理审计。

实际完成的检查：

- `lake build TuranUniversality.StructuralSuspension`：成功。
- `lake env lean V5StructuralAxioms.lean`：成功，447 项结果齐全。
- 所有审计结果的公理集合均包含于 `{propext, Classical.choice, Quot.sound}`；其中 9 项没有公理依赖。
- 新悬挂模块没有新增编译 warnings。
- 源码策略检查通过；新增证明没有 `sorry`、`admit`、自定义 `axiom` 或 `native_decide`。

旧 `Challenge.lean` 仍有原项目为 statement comparison 保留的三个目标定理占位符。
本轮没有把这些占位符当成证明，也不宣称整个源码树连目标陈述占位符都为零。
这次运行的是 Lean 编译和公理审计，尚未提交新的 PALOMAR comparator 验证。

复现命令：

```bash
lake build TuranUniversality.StructuralSuspension
lake env lean V5StructuralAxioms.lean
python scripts/check-lean-sources.py
```

环境固定为：

```text
Lean: leanprover/lean4:v4.35.0-rc2
Lean official commit: 11acb17ec6b07a8f9e9173e6845197929540936b
mathlib: 065356127b1dc0016f66b7283ce0ce2c4055aa55
V4 repository baseline: 173becc4c553aaa344e7890b31d088533cd36db8
V5 manuscript SHA256: 9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291
```

构建日志、公理日志、声明清单和机器可读检查结果见
`docs/verification/structural-suspension-2026-12-09/`。

## 6. 现在离新版 Theorem 1.3 还差什么

旧 `turan-universality-lean` 已在实际证明中广泛复用，包括图与同态定义、密度理论、
支持压缩、稳定性框架、极限空间、有限多重集模板与取整工具。此次工作不是脱离旧工程另造一套抽象结论。

但旧公开结构定理的量词是

\[
\exists R\ge4,\ \forall r\ge R,
\]

它的实际结构族具有均匀度 \(t+3\,\mathrm{blockCount}+4\)。
取 \(t=0\) 仍不是三图。悬挂只能升高均匀度，不能从这个旧结论推出新版的三均匀起点。

新版 Theorem 1.3 还需要：

1. 实际三均匀结构基族及其局部合法性和有限禁形构造；
2. 新权重多项式 \(\Phi\)、基准 \(B\)、正增益和完成态唯一性的证明；
3. 三均匀情形的极值分类、两相结构及实际编辑稳定性；
4. 基准的代数性与新构造的编码级有效性，然后与本次悬挂定理组装。

`DensityBounds.outputFamily_density_isAlgebraic` 已证明“内层密度代数，则悬挂后仍代数”；
它没有替代新基准 \(B\) 的代数性证明。

`singleton-transfer-lean` 的已登记桥接定理是后续单禁图转移的可复用资源。
本次这条悬挂证明链尚未调用它，不能说已经把该库集成进了新的三均匀构造。

**Theorem 1.4 的 ZFC 独立性继续排除在本次工作范围之外。**
本次没有向 GitHub 推送，也没有改写旧 PALOMAR 入口来冒充新版 Theorem 1.3 已完成。

## 7. 本轮继续落实的三均匀基础

悬挂定理完成后，本轮还实际新增并验证了两个三均匀基础模块：

| 模块 | 已完成内容 |
| --- | --- |
| `StructuralThree/CodeCandidates.lean` | 从实际观测到的根对 link 定义全部候选类型；证明码补全不改变候选集合；构造只含已出现边的有限证书；将补全实现为实际 rooted 三图，并证明原边和其余三种边形状保持 |
| `StructuralThree/RootScalar.lean` | 从实际缺失完美匹配、根块和模块两侧类型集合定义新版 \(\Phi\)；证明单码及歧义码上界、根方差界，以及正文的精确中心化展开 |

正证书满足更统一的上界

\[
|J|\le m-|\operatorname{candidates}(I)|,\qquad
J\subseteq I,\qquad
\operatorname{candidates}(J)=\operatorname{candidates}(I).
\]

因此确定一个类型只需至多 \(m-1\) 条现有边，证明无合法类型只需至多 \(m\) 条现有边。
“加边后原声明持续成立”的结论保留必要条件：扩展 link 的候选集合非空。
若候选变为空，代码证明的是非法性持续成立，不会错误地继续宣称唯一类型。

多项式模块的 `phi_centered_expansion` 只要求根权在实际块内相等、根数为正及总质量为一。
其系数由真正的匹配补码求和推出，没有把期望恒等式设为输入假设。
本轮尚未把它等同于完整新计算构造的图分数，也没有证明 localization、全局唯一最大值或代数性。

这两个模块合计 **43 条定理、63 个公开声明**。主证明提交为：

```text
a492ecbc349e7503ef654a99414f7e755a76ceb8
```

最终联合构建同时导入悬挂与三均匀基础，**3293 项构建任务通过**；
两个公理审计合计覆盖 **510 个公开声明**，均只依赖标准公理或不依赖任何公理。
最终源码检查覆盖 486 个 Lean 文件，仅允许原 Challenge 的三个陈述占位符。

完整复现增加以下命令：

```bash
lake build TuranUniversality.StructuralSuspension TuranUniversality.StructuralThree
lake env lean V5StructuralAxioms.lean
lake env lean V5ThreeAxioms.lean
python scripts/check-lean-sources.py
```

为了复用旧的 `Weighted.CodeSystem`，本轮收窄了旧 `Weighted/Baseline.lean`
的 Mathlib 导入，并为 `Weighted/Symmetric.lean` 补上精确依赖。
两个旧文件的全部数学定义和证明正文保持原样；相关七个旧模块已经实际重新编译通过。

### 后续工程的两个具体缺口

除了优化与稳定性，新稿的唯一有限计算历史还使用了有限区间的同步机制。
旧 reset/permutation torus 的实现不能自动提供新稿所需的唯一宽度、固定验证时长及终止可达性结论；
这部分需要真实构造和证明，不能用一个带有所需性质的抽象“自动机”假设替代。

基准 \(B\) 的代数性也仍需新证明。当前 mathlib 没有可直接调用的实闭域量词消去接口。
已经整理了“先消除线性约束，再用非退化 Hessian 与多项式系统证明代数性”的替代路线，
以及用有理格点近似实现有效计算的方案。具体 API 与证明边界见
[v5-three-uniform-algebraicity-notes.md](v5-three-uniform-algebraicity-notes.md)。
该文档明确是后续实施设计，不是已通过 Lean 的代数性定理。

最终联合检查记录位于 `docs/verification/v5-final-2026-12-09/`。


