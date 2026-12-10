# V5 加强版 Theorem 1.3：独立陈述与本轮数学范围审查

日期：2026-12-10（北京时间）。接续提交为 `1cb677a87cb4806f36169f5bf32f9e971f281f2d`，并恢复其后的时间能量模块。原稿为 [turan_universality_V5.tex](../source/turan_universality_V5.tex)。本审查重点核对完整数学目标、已消除的输入条件、仍然保留的证明义务，以及本轮对升阶结论的实际连接。

## 1. 完整目标必须与旧 V4 入口区分

原稿 Theorem 1.3 对每个固定 `r ≥ 3` 要求：

1. 选择独立于输入 `β` 的代数阈值 `θ_r ∈ (0,1)`、一个固定有限 profile 及其固定比例、两个固定普通 `r`-graph 测试。
2. 不停机时，普通 Turán 密度恰为 `θ_r`，整个 ordinary extremal limit space 恰为该有限 profile 的单点，两项测试密度分别为零；每个普通近极值 free 序列在原顶点集上经过 `o(n^r)` 条边的修改接近这个固定 profile。
3. 停机时，普通密度严格大于 `θ_r`；整个极值空间恰为两个不交、非空、紧相位之并。两项测试密度在两相分别为 `(c_{r,β},0)` 与 `(0,c_{r,β})`，且 `c_{r,β}>0`。每一相同胚于同一个内层 `P_β` 的整个普通极值空间。
4. 编译关于 `β` 在每个固定有效秩上原始递归，关于 `(r,β)` 联合全可计算。

[RegistryStructuralStatement.lean](../TuranUniversality/RegistryStructuralStatement.lean) 明确陈述的是 V4：有一个 `R ≥ 4` 后仅对 `r ≥ R` 作出结构结论；分离性质表述为两个测试密度的差。这个文件不能直接充当新版全 `r ≥ 3` 的独立验收标准。

本轮新增 [RegistryStructuralV5Statement.lean](../TuranUniversality/RegistryStructuralV5Statement.lean)，给出：

- `ExactTwoPhases`：单独指定两个实际测试坐标，同时保留完整紧相位与整个内层极值空间的同胚要求。
- `FamilyRankSpecification`：对实际有限族给出完整固定秩数学结论。
- `RankSpecification`：将上述结论应用于实际解码后的代码输出。
- `StatementFor`：规定所有 `r ≥ 3`，固定秩 `Primrec` 与联合 `Computable₂`。
- `structuralV5Statement`：与同一个有效内层 singleton 问题合并的最终目标。

这里必须区分两个阈值：原稿 Theorem 1.1 的内层 `τ₃` 是有理数，Theorem 1.3 的外层 `θ_r` 是代数数。最终 `InnerDichotomy` 保留 `τ : ℚ` 及内图非空边，没有将内层条件放宽为任意代数阈值。联合可计算性与固定秩原始递归性也分别保留，未擅自把原稿改成联合 `Primrec₂`。

这些是独立目标定义，不是其存在性证明。代码没有声明一个已证明的 `structuralV5Statement`。文件中的三个小定理只证明精确相位定义的分离后果、非单点后果和全秩目标确实涵盖 `r=3`。

## 2. 恢复的时间能量工作已解决了什么

接续工作树比最后一次保存的 physical-grammar-phase 报告多出真实时间星、route 计费和正增益接口。这些模块的实际陈述已不再要求调用者提供竖直六倍比较或总八倍比较。

`StructuralTimeEnergy.vertical_defect_le_six` 的对象是从实际根标记局部避免性提取的匹配与时间星，完整包含缺失 source 和 target incidence 的平方。其六倍估计与既有水平、attachment 估计合并，得到 `formalDefect_le_eight`；随后分别控制完整具名网络和用于终止路径的较小 causal network。

这些结论不会自动消除以下前提：

- 对给定 support 的 covered/root-shadow 条件；
- 任意普通 free 图到全 declared、两两 covered 载体的完整归一化连接；
- 原图内层项的实际 `κa³` 上界；
- 宏观优化给出的 `Φ≤B`、根块质量下界、参数选择；
- 输入的状态类型、机器表和刚性代码已经是论文所需对象。

`StructuralPositiveGain.phase_and_terminal_of_score_bound` 本身仍保留 score/宏观条件。本轮新增的 `StructuralActualScore` 已在全 declared、两两 covered 载体上证明原图 score 上界，见下节。这个进展仍不能简称为“任意超过阈值的普通 free 图已经推出 WordHalts”：实际 seed、四点相位和 terminal 状态路径还需指定机器语义，才能把 terminal 与 `WordHalts` 联系起来。

## 3. 本轮从真实禁图到有限圆柱及原图分数的连接

### 3.1 真实交换方块与水平边界旗标

`CausalCommutationGrammar` 与 `CausalCommutationSemantics` 把交换方块展开成真实 master/port 位置和根块关系边，允许所有兼容的逻辑位置识别。因此窗口重叠、短水平循环等不会被错误地排除在语义之外。`StructuralCausalRules` 将交换规则、水平 initial/terminal 旗标同步规则与已有物理局部语法合并，再接入实际 rooted 和 ordinary 有限禁图编译器。

`StructuralCausalRules.commute` 从该具体 family 的避免性推出实际提取的水平、竖直关系交换；调用者不用再单独提供一个抽象交换假设。这里尚没有指定机器的运行表。

### 3.2 正增益预算补全实际端口和有限圆柱

`MatchingPortBounds` 给出缺陷很小时真实匹配端口的质量下界。`StructuralBudgetCompletion` 将已证明的八倍物理能量比较接到它：预算下的可达 master 质量超过 payload 质量的一半，相应的实际水平端口、非终端输出端口质量超过其四分之一。缺失的 incidence 由原图匹配缺陷中的 grounded 平方项排除。

`FiniteHorizontalCycles`、`CommutingHorizontalRows`、`FiniteCausalCylinder` 证明有限关系层的循环行与逐行几何；`StructuralCausalCylinder` 将这些结论应用于同一原图提取的 H/V 关系。得到的行具有相同有限宽度，行间逐个位置有真实竖直箭头，各行互不相交，全部 cell 在原图中单射实现；第一行具有 initial 旗标，最后一行具有 terminal 旗标。

这已是实际原图中的有限几何圆柱。规范宽度、唯一机器历史、primitive cylinder 和 `WordHalts` 仍不由几何本身推出。

### 3.3 有限运行表的通用禁图编译与逐坐标读取

`CausalWindowGrammar` 与 `CausalWindowSemantics` 为任意给定有限 H/V 图窗及 allowed 状态表生成有限禁图，并证明精确的实际状态表语义。`StructuralWindowCompiler` 合并有限列表的这些规则，给出 rooted/ordinary 有限输出及原有密度转移接口。

`StructuralLegalCylinder.window_legal_of_free` 把该语义读到实际圆柱坐标上：水平坐标按已证明的行宽取模，竖直坐标沿相邻时间行前进。跨接缝、窗口位置重合和行宽短于窗口长度的情形均包含在定理中。

这些通用定理验证“给定的表确实被实际禁图执行”。它们没有给出 V5 指定机器的具体状态表、输入前缀或同步器正确性，也没有证明规则代码关于输入原始递归。

### 3.4 原图四类边的完整上界

`StructuralModuleCores` 与 `ActualModuleLinkBounds` 从实际局部避免性提取七个 module core。每条原图单根边属于对应的 completed link；其加权恒等式恰好扣除同一原图的七项物理缺陷。这是上界所需的边包含关系，不要求把全部 completed links 同时加回图后仍然 free。

[ActualDeclaredScore.lean](../TuranUniversality/StructuralThree/ActualDeclaredScore.lean) 另行证明实际 root triple 项不超过 `e₃(z)`，实际 root pair 项不超过按 singleton 声明类型聚合的 code coefficient。这里允许任意有限 code family `E`；matching-complement code 的特例与既有 `codeCoefficient` 完全一致。

`StructuralActualScore.edgePolynomial_le` 组合以上事实。若整个有限 Data 载体的每个顶点都有 singleton 声明，且任意两个不同顶点在实际 root-shadow 中相邻，记实际类型质量为 `y_A`、根块质量为 `Z_e`、实际缺陷为 `D_e`，则原图本身满足

\[
\lambda(H;z,x)\leq
\Phi_E(z,y)-\frac12\sum_e Z_eD_e(x)+I_H(x),
\]

其中

\[
I_H(x)=\sum_{p\in(\operatorname{ofRGraph}H).\mathrm{dataTriples}}\prod_{a\in p}x_a
\]

是原图未改动的 data-only 三边项。代码里的 `rawMacro` 就是上述 `Φ_E`；`macro_eq_phi` 证明对实际 matching code 和相同 module 数据，它等于已有 V5 宏多项式 `phi`。

`budget_of_positive_score` 因此不再把独立的原图 score 上界作为假设。它从 `Φ_E≤B`、`Z_e≥2γ>0`、`I_H≤κa³`、`κ≤u` 及真实正增益 `B<λ(H;z,x)` 推出

\[
\sum_eD_e(x)<\frac{ua^3}{\gamma}.
\]

这里的全声明、两两 covered、宏观上界、根块质量与内层立方上界都仍明确保留。任意普通 free 图到这些条件的完整归一化连接和论文参数实例尚待完成；但在这些条件下，旧接口中的独立 `hscore` 已被真实原图定理消除。

## 4. 本轮独立补齐的升阶连接

### 4.1 从实际编辑稳定性识别整个普通极值空间

[StabilityProfileUniqueness.lean](../TuranUniversality/StructuralSuspension/StabilityProfileUniqueness.lean) 证明两个一般结论。

`extremalProfile_eq_of_stableWithPattern` 从公共 `StableWithPattern` 出发，对任意普通极值 profile `W` 推出 `W=P.profile z`。证明取真正的有限 hom-free 实现序列，应用原顶点集上的编辑结论，以平衡整数类大小得到固定比例极限，再用边编辑的 hom-density 耦合估计逐个识别所有测试坐标。

`extremalProfiles_singleton_of_stableWithPattern` 使用标准非空性定理，将逐点识别升级为整个普通极值空间恰为 `{P.profile z}`。它不假设这个单点结论，也没有将编辑稳定性改成更弱的 profile 收敛假设。

### 4.2 精确相位坐标与固定有限 profile 的升阶

[ExactPhaseTransfer.lean](../TuranUniversality/StructuralSuspension/ExactPhaseTransfer.lean) 使用实际有限输出 `outputFamily F s`。

`exactTwoPhases_suspension` 保留完整 compact 相位分解，每相保留与整个原内层极值空间的同胚，且逐项测试密度仍是 `(c',0)`、`(0,c')`。这里

\[
c'=\frac{s!}{(s+3)^s}\left(\frac3{s+3}\right)^{v(T)}c>0.
\]

两项测试等阶、无孤立点、无 exact transversal 是此转移的明确输入条件；最终三均匀测试构造仍须证明这些条件。

`stableProfile_suspension_identification` 证明升阶稳定性定理使用的编号有限 profile 恰好等于真实 `profileMap` 的像。证明比较两种已证的 ordinary extremal space 描述，因此不需要假设 profile 识别公式。`stableProfile_zero_coordinates_suspension` 再将两个零测试坐标分别读到该编号 profile 上。

### 4.3 一次性得到所有语义结论

[V5SemanticTransfer.lean](../TuranUniversality/StructuralSuspension/V5SemanticTransfer.lean) 的 `familyRankSpecification_suspension` 输入三均匀基例数据，并为真实输出 `outputFamily (F β) s` 证明 `FamilyRankSpecification (s+3)`。

转移同时提供：固定代数阈值、固定编号 profile 和比例、固定测试、普通密度等式/严格不等式、原顶点编辑稳定性、完整两相及精确测试坐标。阈值为

\[
\theta_{s+3}=\frac{27(s+3)!}{6(s+3)^{s+3}}\theta_3.
\]

三均匀阈值大于 `3/4`、三均匀不停机编辑稳定性、三均匀停机精确相位、测试刚性条件仍是输入。它们不是本文件已完成的构造。输出秩的上述结论均由证明推出，没有作为相同结论的假设传入。编码层原始递归性质仍是另一个义务。

这四个新增模块已分别通过固定 Lean 工具链编译，`lake build TuranUniversality.StructuralSuspension.V5SemanticTransfer` 成功；全部工程的最终入口、公理审计和保留性核对以本轮统一验证记录为准。

## 5. 尚缺的核心数学对象及证明

### 5.1 指定机器及因果表

现有 `Computation.Interpreter` 等模块证明数值版本的局部 reset 模型与 `WordHalts` 等价；其机器为已形式化的双向 tape/reset 系统。V5 原稿采用 clock、initial/running/verification/terminal 四阶段和 firing-squad 同步，要求固定的规范宽度与唯一完整历史。两者不能仅通过名称替换相互使用。

V5 原稿在这里引用 Mazoyer 有限 firing-squad 自动机。当前恢复代码尚未给出该具体表及其正确性，也未给出替代同步器的完整证明。将同步器正确性放进一个结构字段只能得到条件性结论，不能算此项完成。

通用有限图窗到普通禁图的编译、表语义读取已经实现。仍需实际生成并验证指定机器的完整转换窗口、输入前缀、状态与行同步表，实例化这些通用接口，并证明得到的有限圆柱确实是指定机器的合法计算。

### 5.2 规范圆柱与可数零缺陷分类

有限 H-cycle、有限 V-path、真实交换方块与完整有限圆柱几何已连接到原图预算；但规范宽度、机器运行唯一性、primitive cylinder 以及停机等价还需状态表证明。

原稿的可数零缺陷分类还有独立内容：有限总质量使正水平轨道有限，前向加倍排除无限前链；反向链须利用有限 labeled-row 图的 R1 性质排除可到达 terminal 的周期。有限 support 版本不能直接代替此可数结论。

### 5.3 精确数值、极限分类及三均匀编辑稳定性

既有宏观严格凹性、代数性、歧义删除均有工具，本轮又补齐全声明 covered 原图的物理 score 上界。但尚未把任意普通 free 图的完整归一化链、论文指定根码及宏参数、实际内层系数连接起来，也尚未把指定机器/根码实例的完整模型上确界识别为 `F_β(ℓ_β)`，未证明三均匀全部极值与近极值对象的穷尽分类。

特别是，普通 finite forbidden-family 的密度等于一个 supplied-grammar model supremum，不等于该 supremum 已识别为原稿精确值。两个有限零缺陷相位模板也不等于整个 extremal limit space 已经证明恰有这两相。

固定比例的三均匀原顶点编辑稳定性仍须完成。一般稳定性蕴含极值空间单点的新引理能在该步完成后直接使用，但没有反过来假装已证明编辑稳定性。

### 5.4 有效构造

刚性根码、论文指定有限字表、完整有限目录的输入编码，以及各编译操作的 `Primrec`/`Computable₂` 连接尚需闭合。集合层定义出一个有限输出族，不能自动推出代码层原始递归性质。

## 6. 本审查采用的完成判据

最终验收应出现一个不以机器模拟、最终数值、极值分类或稳定性本身为额外前提的定理，其类型为 `Registry.structuralV5Statement`，并经实际 Lean 构建和公理依赖审计。

条件转移定理是可复用的已证数学步骤；独立目标定义是防止遗漏结论的验收接口。它们都不应报告为整个加强版 Theorem 1.3 已完成。本轮没有引入新的数学公理，也不恢复已排除的 Theorem 1.4。
