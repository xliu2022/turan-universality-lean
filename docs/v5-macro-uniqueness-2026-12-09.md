# V5 三均匀形式化：唯一正最大点、真实曲率与最大值估计

日期：2026-12-09。分支：`v5-common-frame-continuation`。

本轮起点：`06e973e4ff40f601cf0f17ebd9a5a9ed4cf2053f`。

## 本轮结论

在前一轮实际分数公式、精细局部化和正性的基础上，本轮完成宏观最优概率权重的唯一性。该结论针对已经定义的实际有限多项式 `jointPhi`，在全部概率权重中比较；根块内等权和处于局部窗口这两个性质，均由此前证明推出。

本轮还证明了真正的沿直线二阶导数界、包含高分配置的相对开凸邻域、最大值的明确误差估计，以及宏观分数损失对权重距离的定量控制。它们对应 V5 `thm:v8-gain-macro` 的分析部分。

**该定理中的代数性和有效计算仍未完成，完整 Theorem 1.3 也仍未完成。** 具体根码族、计算语法、模糊质量消除、统一内层间隙及最终结构分类需要继续连接。Theorem 1.4 保持排除；已经完成的 Theorem 9.1 保持不变。

## 1. 使用的实际对象与参数

`ScalarData Roots Kinds Modules` 包含实际有限根集、类型集、码的缺失完美匹配、根块指派和有限模块左右域。宏观多项式为

\[
\Phi(z,y)=e_3(z)+\sum_A\ell_A(z)y_A
  +s\sum_{A<B}y_Ay_B+E(z,y),
\qquad E(z,y)=\sum_eZ_eR_e(y).
\]

记根数为 $q$，类型数为 $m$，模块数为 $k$。实际模块根块的大小至多为 $L$。根总质量为 $s$，类型总质量为 $v$；在概率超平面上 $s+v=1$。

实际最大值

\[
B=\max\{\Phi(z,y):z_i,y_A\ge0,\ s+v=1\}
\]

已由有限单纯形上的紧性证明存在。`macroMaximum` 和 `maximumWeights` 使用这一真实存在定理，未把最大性或唯一性放进数据结构。

为了复用既有局部化，沿用 $0<\varepsilon\le1/6$、$\varepsilon m\ge2$ 及以下常数：

\[
C_{\mathrm{ref}}=m^3+m^2+m+kLm^2,\quad
C_0=C_{\mathrm{ref}}+1,\quad C_1=2+kL,
\]

\[
H=1+\frac{2(C_0+C_1)}\varepsilon,\qquad
D=C_0+C_1H^2.
\]

前一轮的充分阈值为

\[
q\ge16C_{\mathrm{ref}},\quad
\varepsilon q\ge3456,\quad
\varepsilon^3q\ge6144(kL)^4,
\]

\[
256(64D+2H^2)<q,\qquad
256(64D+4D/m)<q.
\]

本轮额外使用的曲率阈值仅为

\[
q\ge64m+16,\qquad
q\ge4k(m+1)(5L+m).
\]

要从全部最大点推出根块内等权，还使用此前已证的充分条件：每个非空根块至少有 8 个根。所有这些都是明确的数值或有限块大小条件。当前定理以给定的有限 `ScalarData` 为输入；尚未构造随 $q$ 变化的完整 V5 根码族。

## 2. 把实际宏观多项式化成便于计算的形式

当根权在每个实际根块上恒定时，已经证明所有完整码系数相同：

\[
\ell_A(z)=s^2/2-\sum_i z_i^2.
\]

结合三阶和二阶基本对称多项式的恒等式，以及 $s=1-v$，本轮证明

\[
\Phi(z,y)=F(z,y)+E(z,y),
\]

其中

\[
F(z,y)=\frac16-\frac{v^3}{6}
-\frac{1+v}{2}\sum_i z_i^2
+\frac13\sum_i z_i^3
-\frac{1-v}{2}\sum_Ay_A^2.
\]

这是 `phi_eq_base_add_correction` 的结论。它不要求权重非负，也不要求局部化；只需块内等权和总质量为 1。因此后面可以合法地把它用于整条保持质量的仿射直线。

## 3. 实际二次变分与模块误差

令根方向为 $dz$、类型方向为 $dy$，并记

\[
d=\sum_A dy_A,\qquad
Y=\sum_A(dy_A)^2,\qquad Z=\sum_i(dz_i)^2.
\]

主体多项式的二阶变分恰为

\[
\begin{aligned}
F''={}&-vd^2-(1+v)Z-2d\sum_i z_i dz_i
       +2\sum_i z_i(dz_i)^2\\
     &-(1-v)Y+2d\sum_A y_A dy_A.
\end{aligned}
\]

在 $0\le z_i\le2/q$、$0\le y_A\le1/q$、$s\le1$ 的区域内，实际有限求和的加权 Young 不等式给出

\[
\left|2d\sum_i z_i dz_i\right|\le Y/8+(16m/q)Z,
\qquad
\left|2d\sum_A y_A dy_A\right|\le(2m/q)Y.
\]

由于 $v\le m/q$，当 $q\ge64m+16$ 时有

\[
F''\le-\frac34(Y+Z).
\]

对每个实际模块，定义真实二次型 $R_e$ 的极化项 $B_e(y,dy)$，并证明

\[
R_e(y+t\,dy)=R_e(y)+tB_e(y,dy)+t^2R_e(dy).
\]

由此得到实际校正项的二阶变分

\[
E''=\sum_e\bigl(2Z_eR_e(dy)+2Z_e(dz)B_e(y,dy)\bigr).
\]

方向可以带符号；证明使用真实的模块左右域、根纤维和大小上限，而不是假定某个抽象误差界。最终得到

\[
|E''|\le\frac{k(m+1)}q(5LY+mZ).
\]

当 $q\ge4k(m+1)(5L+m)$ 时，这至多为 $(Y+Z)/4$。因此

\[
F''+E''\le-\frac12(Y+Z).
\]

## 4. 与真正二阶导数、相对开凸邻域的连接

`MacroLineDerivatives` 实际计算了沿仿射直线

\[
f(t)=\Phi(z+t\,dz,y+t\,dy)
\]

的两次普通导数。接口明确要求 $z,dz$ 在根块内恒定，以及

\[
\sum_i z_i+\sum_Ay_A=1,\qquad
\sum_i dz_i+\sum_A dy_A=0.
\]

这些条件保证整条直线都位于同一个块内等权的概率仿射超平面上。`phi_second_derivative_zero` 证明 `deriv (deriv f) 0` 恰好等于上述主体和校正项的二次变分。

中心化根方向的平方范数为

\[
V(dz)=\sum_i\left(dz_i-\frac{\sum_jdz_j}{q}\right)^2\le Z.
\]

结合前述更强估计，`phi_curvature_bound` 得到稿件中使用的常数：

\[
f''(0)\le-\frac14\bigl(Y+V(dz)\bigr).
\]

这里没有把二阶导数、负定性或凹性当作假设。

实际区域定义为：总质量为 1、根权在实际根块内相等，并且

\[
0<z_i<2/q,\qquad 0<y_A<1/q.
\]

`MacroRegion` 证明该区域凸，并且在块内等权的质量仿射超平面的子空间拓扑中开；对区域中每个点，它确实是一个相对邻域。这里不将相对开误称为整个坐标空间中的开集。

前一轮严格坐标窗口落在该区域内部。`mem_region_of_near_maximum` 已将近最大分数的零模糊质量 cap 与区域成员关系相连；允许非负缺陷，不要求点本身已经最大。`phi_curvature_bound_on_region` 则对区域内每个点、每个合法切向方向给出真实曲率界。

## 5. 唯一性通过中点恒等式闭合

因为 $\Phi$ 在该仿射超平面上是三次多项式，中点两侧的三次奇项恰好抵消。本轮逐项证明了实际恒等式

\[
\Phi\!\left(\frac{p_0+p_1}{2}\right)
-\frac{\Phi(p_0)+\Phi(p_1)}2
=-\frac18\Phi''\!\left(\frac{p_0+p_1}{2};p_1-p_0\right).
\]

这里方向是完整的端点差，所以系数为 $1/8$。代入负曲率得到定量中点增益

\[
\Phi\!\left(\frac{p_0+p_1}{2}\right)
\ge\frac{\Phi(p_0)+\Phi(p_1)}2
+\frac1{16}\left(
\sum_i(z_{1,i}-z_{0,i})^2+
\sum_A(y_{1,A}-y_{0,A})^2\right).
\]

如果两个不同点都达到最大值 $B$，右侧会严格大于 $B$，而中点仍是概率权重，产生矛盾。因此两点必须相等。

`maximizers_eq` 的输入没有“最大点已在局部盒中”或“已根块内等权”的假设：前者由精细局部化推出，后者由实际根权平均化推出。最终接口包括

```lean
ScalarData.existsUnique_phi_maximizer
ScalarData.existsUnique_positive_phi_maximizer
ScalarData.macro_optimizer_and_value
```

它们证明实际宏观多项式恰有一个最大概率权重，并且该点每个坐标严格为正、根块内等权。

## 6. 最大值和定量稳定性

`MacroMaximumBounds` 不依赖唯一性证明，直接由参考点下界和实际 cap 的配平方估计得到

\[
\left|B-\left(A_q+\frac m{8q^2}\right)\right|\le\frac D{q^3},
\qquad 6B>\frac34.
\]

这里 $D$ 就是前一轮的 `localizationBudget`，没有另引入未知常数。

进一步，令 $p^*$ 是实际最大点。对局部区域内根块内等权的概率点 $p$，中点增益给出

\[
\sum_i(z_i-z_i^*)^2+\sum_A(y_A-y_A^*)^2
\le8\bigl(B-\Phi(p)\bigr).
\]

`distance_sq_le_gap_near_maximum` 直接接收 $\Phi(p)\ge B-q^{-3}$，用已经证明的局部化取得坐标范围，保留右侧实际分数损失。此结论控制宏观权重距离；它尚不是最终原顶点集上的超图编辑稳定性。

## 7. 源码与验证

本轮新增 **12 个模块、83 条公开定理、97 个公开声明**。三均匀部分累计为
**45 个模块、405 条公开定理、498 个公开声明**。本轮重新检查全部 498 个
公开声明，覆盖上一轮的全部 401 个；每个声明仅依赖标准三公理的子集。

三均匀和升阶入口联合构建成功，记录为 3403 个 Lake jobs（包含缓存重放）。
源码策略检查覆盖 529 个 Lean 文件，新模块没有新增警告。此前的 33 个
三均匀源码文件、53 个升阶模块以及工具链和依赖锁定版本保持不变。

| 文件 | 内容 |
| --- | --- |
| `MacroPolarization.lean` | 实际多项式的主体化简和精确中点恒等式 |
| `CorrectionCurvature.lean` | 实际模块极化、二阶变分和明确误差界 |
| `CurvatureFiniteSums.lean`、`CurvatureArithmetic.lean` | 有限求和交叉项及数值吸收 |
| `MacroCurvature.lean` | 实际宏观变分的统一负上界和实际中点恒等式 |
| `MacroWindow.lean`、`MacroRegion.lean` | 局部化窗口、中点闭合、相对开凸邻域 |
| `MacroUniqueness.lean` | 实际全局最大点唯一性及唯一正最大点 |
| `MacroLineDerivatives.lean` | 实际仿射直线的一阶、二阶导数 |
| `MacroMaximumBounds.lean` | 真实最大值的双边误差和 $6B>3/4$ |
| `MacroStability.lean` | 平方权重距离不超过 8 倍分数损失 |
| `MacroOptimization.lean` | 真正曲率界、区域内统一界及分析结论入口 |

完整计数、源码哈希、聚合构建和公理检查见
`docs/verification/v5-macro-uniqueness-2026-12-09/v5-macro-uniqueness-verification.json`。

工具链仍为 Lean `v4.35.0-rc2`，Mathlib revision
`065356127b1dc0016f66b7283ce0ce2c4055aa55`。

```sh
lake exe cache get
lake build TuranUniversality.StructuralThree TuranUniversality.StructuralSuspension
lake env lean V5ThreeAxioms.lean
python3 scripts/check-lean-sources.py
```

本轮的新证明不含占位、自定义公理或 `native_decide`。旧 V4 `Challenge.lean` 的三处陈述比较占位保持原样。新增声明逐一检查公理依赖；未重新运行 Palomar Comparator 或独立内核重放，旧登记记录仍对应 V4 主定理。

## 8. 后续缺口与代数性路线

现在稿件宏观优化定理的唯一性、正性、曲率、最大值估计已有代码。其“坐标和值是实代数数，且有效可计算”这一句仍需要实际证明，不能从 `noncomputable def maximumWeights` 或唯一性直接推出。

本轮检索当前锁定的 mathlib，没有找到可直接套用的实闭域量词消去、或“有理多项式唯一最优点的坐标代数”的完整接口。一个较窄的后续方向是：在根块内等权的概率超平面上构造有理仿射坐标，把实际 $\Phi$ 编码为有理系数多项式；再证明正最大点是非退化驻点，建立“有理多项式方程组的非退化实解具有代数坐标”的通用桥。有限型代数、导子和 Kähler 微分方面已有部分库工具，但该主桥及与当前曲率的连接尚未实现。

有效近似可以另走有理网格搜索、显式连续性误差，以及本轮证明的平方距离／分数损失界。这也仍是待实现的算法和正确性证明。

在组合主线，还需构造具体码族和因果语法，从目标合法图提取当前接口的实际兼容数据，导出统一内层间隙，消除模糊质量并分析零缺陷结构，完成两相分类和原顶点编辑稳定性，最后与已完成的 Theorem 9.1 连接。
