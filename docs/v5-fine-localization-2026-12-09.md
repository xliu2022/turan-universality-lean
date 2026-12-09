# V5 三均匀形式化：精细局部化与宏观最大点正性

日期：2026-12-09。分支：`v5-common-frame-continuation`。

本轮起点：`b3c3901a79b5b4f3056867ff2df9bdf446ce0ea9`。

## 本轮完成了什么

本轮将前一阶段的粗局部化推进到稿件中 `lem:macro-localization` 的精细尺度，并接到了包含模糊顶点的实际有限三图上。对接近真实宏观最大值的分数，Lean 已证明数据总质量为 $O(q^{-1})$，质量偏差平方、根方差、类型方差和实际总缺陷均为 $O(q^{-3})$。所有常数和足够大的根数条件都有明确公式。

进一步，实际宏观多项式的每一个最大点，都在明确的根／类型坐标窗口内，因而每个根权重和类型总权重严格为正。结合已经完成的根权平均化，得到正的、根块内等权的宏观最大点。

**最大点唯一性、曲率、代数性和有效计算尚未证明，因此这不是完整的 V5 Theorem 1.3。Theorem 1.4 仍排除；已经完成的 Theorem 9.1 没有修改。**

## 1. 真实组合对象中的模糊顶点

此前实际图的分数公式已覆盖完全声明的顶点；本轮加入独立的模糊顶点载体 `Amb`。实际三图的载体是

```lean
Roots ⊕ (Declared ⊕ Amb)
```

声明顶点仍按真实类型纤维求和；模糊顶点保留自己的权重和候选码集合。设

\[
y_A=\sum_{d:\,\mathrm{kind}(d)=A}x_d,
\qquad v=\sum_Ay_A,\quad w=\sum_ba_b,\quad t=v+w.
\]

`AmbiguousPairs` 构造声明—模糊、模糊—模糊的实际二元边集，证明其权重恰好等于

\[
vw+\frac12\left(w^2-\sum_ba_b^2\right).
\]

因此，将模糊项写成论文中的弥散上界时，不能遗漏原子对角项。对实际兼容图 $M$，`AmbiguousScore` 证明

\[
p_M(z,x,a)=\Phi^{\mathrm a}(z,y,a)-Q+p_J(x,a),
\]

其中

\[
Q=\frac12\sum_e Z_eD_e(x)
  +\frac{s}{2}\sum_ba_b^2
  +\sum_{f\in E(M_{\mathrm{sat}})\setminus E(M)}\prod_{v\in f}\omega_v.
\]

三项分别是实际物理模块缺陷、模糊原子对角损失和实际缺边损失。恒等式允许带符号权重；用于不等式时，非负权重保证 $Q\ge0$。构造没有合并同类型的原顶点。

实际图接口要求声明顶点与其完整码兼容，模糊候选集大小至少为 2，原图单根链接包含于构造链接，内层边包含于指定实际三图 $J$。这些包含关系是明确的结构输入；本轮没有声称已经从完整 V5 计算语法自动提取它们。

## 2. 内层奖励和真正的宏观最大值

本项目的 Lagrangian 含有 $3!=6$ 的归一化因子。因此实际图的输入条件是

\[
\lambda(J)\le1-6\varepsilon,\qquad \varepsilon>0,
\]

而未乘 $3!$ 的边多项式满足

\[
p_J(x,a)\le(1/6-\varepsilon)t^3.
\]

这一转换使用之前已经证明的实际有限图归一化，不把奖励界作为未经证明的分数公式字段。

`MacroMaximum` 将 $B$ 定义为实际有限宏观多项式在概率单纯形上的最大值：

\[
B=\max\{\Phi(z,y):z_i,y_A\ge0,\ \sum_i z_i+\sum_Ay_A=1\}.
\]

最大值存在来自已经证明的有限单纯形紧性和多项式连续性。`maximumWeights` 从该存在定理选择一个真正最大点；概率约束和最大性是已证性质，不是额外公理。

## 3. 明确的参考点、常数和阈值

记根数为 $q$，类型数为 $m>0$，物理模块数为 $k$，每个索引根块的大小至多为 $L$。取

\[
y_A^{\mathrm{ref}}=\frac1{2q},\qquad
z_i^{\mathrm{ref}}=\frac{1-m/(2q)}q,
\qquad A_q=\frac{(q-1)(q-2)}{6q^2}.
\]

`ReferenceTrial` 已证明这些具体坐标满足概率约束，并计算实际 $\Phi$ 的参考值。使用以下保守常数：

\[
C_{\mathrm{ref}}=m^3+m^2+m+kLm^2,
\quad C_0=C_{\mathrm{ref}}+1,
\quad C_1=2+kL,
\]

\[
H=1+\frac{2(C_0+C_1)}\varepsilon,
\qquad D=C_0+C_1H^2.
\]

参考值满足

\[
\left|\Phi(z^{\mathrm{ref}},y^{\mathrm{ref}})
       -\left(A_q+\frac m{8q^2}\right)\right|
\le\frac{C_{\mathrm{ref}}}{q^3}.
\]

精细局部化采用以下明确充分条件：

\[
\varepsilon m\ge2,\qquad
q\ge16C_{\mathrm{ref}},\qquad
\varepsilon q\ge3456,\qquad
\varepsilon^3q\ge6144(kL)^4.
\]

常数只依赖固定的 $m,k,L,\varepsilon$，不依赖根数 $q$。这些公式没有尝试优化常数。对任意实数参数 $\varepsilon$ 写出阈值，不等于已经提取原始递归的码族或编译器。

## 4. 已证明的精细局部化

设实际非负权重满足 $s+v+w=1$。记

\[
V=\sum_i(z_i-s/q)^2,
\qquad W=\sum_A(y_A-v/m)^2.
\]

在上述结构输入和阈值下，如果实际边多项式满足

\[
p_M\ge B-q^{-3},
\]

则 `AmbiguousModel.fine_localization_near_maximum` 证明

\[
t\le\frac Hq,
\qquad
\frac{(v-m/(2q))^2}{2m}+\frac{V+W}{32}+Q
\le\frac D{q^3}.
\]

这立即给出四个分别的界：

\[
Q\le\frac D{q^3},\quad
V\le\frac{32D}{q^3},\quad
W\le\frac{32D}{q^3},\quad
\left(v-\frac m{2q}\right)^2\le\frac{2mD}{q^3}.
\]

还有更一般的标量版本，允许任意分数低于已经证明的 `cappedScore`，以及以实际参考点分数减去 $q^{-3}$ 为高度的版本。实际图入口内部证明所需 cap 上界和 $Q\ge0$，调用者不需要假定局部化结论。

### 证明怎样从粗估计走到精细估计

首先，参考点保证这一分数区间高于 $A_q$。单码上界给出 $t^2\le3/(2\varepsilon q)$，两个数值阈值进一步推出

\[
t\le1/48,\qquad 64(kL)^2t\le\varepsilon.
\]

然后保留较强的模糊码惩罚及类型方差。对实际模块校正 $E$，已证明

\[
|E|\le\frac{kL}{q}v^2+\frac V{64}+16(kL)^2v^4.
\]

吸收方差项和四次项，配平方后得到

\[
\frac{(v-m/(2q))^2}{2m}+\frac{V+W}{32}+Q
 +\frac\varepsilon2t^3
\le A_q+\frac m{8q^2}-p_M+C_1\frac{t^2}{q}.
\]

令 $T=qt$，三次项压过固定的二次项，得到 $T\le H$，再回代得到误差界。整个链条是从独立的参考点和粗估计推导精细结论，没有把“已经接近均匀权重”放进前提。

## 5. 坐标窗口与宏观最大点的正性

`LocalizationCoordinates` 从上述实际联合误差推出

\[
\left(z_i-\frac1q\right)^2\le\frac{64D+2H^2}{q^3},
\qquad
\left(y_A-\frac1{2q}\right)^2\le\frac{64D+4D/m}{q^3}.
\]

再要求

\[
256(64D+2H^2)<q,\qquad
256(64D+4D/m)<q,
\]

便得到稿件使用的严格窗口：

\[
\frac{15}{16q}<z_i<\frac{17}{16q},\qquad
\frac7{16q}<y_A<\frac9{16q}.
\]

`PhysicalLocalization` 已将窗口接到原图中的实际根权及实际声明类型质量。

对宏观最大点本身，取模糊质量和缺陷均为零。补充 $0<\varepsilon\le1/6$，宏观值便确实低于零缺陷 cap。`FineLocalization` 中的 `ScalarData.maximizer_positive` 由此证明所有宏观最大点的每个坐标严格正。`exists_positive_blockConstant_maximizer` 再结合根权平均化，在每个非空根块至少有 8 个根时，给出实际存在的正的块内等权最大点。

这里的 $y_A$ 是一类数据顶点的总权重。其正性不意味着每个单独的数据顶点都具有正权重。另一个稿件结论 $Z_e\ge L/(2q)$ 还需每块大小等于 $L$ 或相应下界；当前假设只有大小至多 $L$，本轮没有把该结论混入接口。

## 6. 源码入口

| 文件 | 已证明的内容 |
| --- | --- |
| `AmbiguousPairs.lean`、`AmbiguousModel.lean` | 实际模糊链接、原子对角计数、构造模型与候选码 |
| `AmbiguousScore.lean` | 兼容实际图的精确分数和完整缺陷，实际内层间隙到 cap 的桥 |
| `AmbiguityEnvelope.lean`、`CappedCoarse.lean` | 两个码上界、粗 cap、保留类型方差的精细 cap |
| `CorrectionBounds.lean` | 实际模块校正的平方和界、方差界及可吸收误差界 |
| `ReferenceTrial.lean`、`MacroMaximum.lean` | 实际参考点及误差，实际取得的宏观最大值 |
| `LocalizationArithmetic.lean`、`LocalizationBootstrap.lean` | 配平方、吸收和明确常数的三次项估计 |
| `CappedFineLocalization.lean` | 从真实 cap 到精细质量／误差界 |
| `LocalizationCoordinates.lean` | 各项误差界、逐坐标平方界及严格窗口 |
| `FineLocalization.lean` | 实际宏观最大点的严格窗口与正性 |
| `PhysicalLocalization.lean` | 实际原图的近最大值局部化和坐标窗口 |

公开入口仍是 `TuranUniversality.StructuralThree`。Theorem 9.1 的独立入口是 `TuranUniversality.StructuralSuspension`。

## 7. 验证和可复现性

本轮新增 **14 个模块、118 条公开定理、142 个公开声明**。三均匀部分累计为
**33 个模块、322 条公开定理、401 个公开声明**。全部 401 个公开声明均重新
核查公理依赖；每个声明仅依赖标准公理集合
`propext`、`Classical.choice`、`Quot.sound` 的子集。此前的 259 个公开声明
全部包含在本轮清单中。

三均匀入口与已完成的升阶入口联合构建成功（3327 个 Lake jobs，包括缓存重放）。
源码策略检查覆盖 517 个 Lean 文件。此前 19 个三均匀源码文件的 SHA-256
全部保持不变；升阶源码、V4 比较陈述、工具链和依赖锁定文件也没有改动。

本轮的完整统计、源码哈希、编译结果和逐声明公理核查见
`docs/verification/v5-fine-localization-2026-12-09/v5-fine-localization-verification.json`。
逐声明清单为同目录中的 `v5-fine-localization-audit-expected.json`，核查入口为仓库根目录的 `V5ThreeAxioms.lean`。

使用现有固定版本：Lean `v4.35.0-rc2`，Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`。

```sh
lake exe cache get
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
lake env lean V5ThreeAxioms.lean
python3 scripts/check-lean-sources.py
```

构建会重放部分旧依赖的既有 linter 警告；本轮新模块没有新增警告。新证明没有占位、没有自定义公理，也没有使用 `native_decide`。旧 `Challenge.lean` 中用于 V4 陈述比较的三个占位保持原样，不能把这一点误报成整个仓库没有任何占位。

本轮验证是 Lean 编译及依赖公理核查；没有重新运行 Palomar Comparator，也没有新的 NanoDa 或 con-ron 独立重放记录。代码在本地分支提交；未推送远端仓库。

数学依据为所提供的 V5 稿件，主要对应
`eq:raw-score-budget`、`eq:macro-reference-trial`、`lem:macro-localization`
和 `eq:high-score-margins`，以及 `thm:v8-gain-macro` 的正性部分。所读源文件
`turan_universality_V5.tex` 的 SHA-256 为
`9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。

## 8. 完整 Theorem 1.3 还缺什么

下一步可以从已经证明的“所有最大点都落在同一个正坐标窗口”出发，在根块内等权的子空间上证明曲率界，再用严格凹性推出唯一性。随后才能处理代数性和有效计算。

三均匀结构部分还需构造具体根码族与七个物理模块，完成计算语法、因果窗口、相位和锚点条件，将任意目标合法图归约成满足当前接口的实际图，并从指定禁图性质推出统一内层间隙。还需排除模糊质量、处理零缺陷的计算结构、完成两相分类与稳定性，最后连接已完成的升阶定理。

当前 $Q=O(q^{-3})$ 不等于 $Q=0$；宏观最大点为正也不等于唯一。这些区分保留在代码接口、验证清单和当前进度中。
