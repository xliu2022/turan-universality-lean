# V5 形式化续作：replacement sampling 与 profile 权重扰动

> 历史阶段记录：后续已完成 Theorem 9.1 四项结论的 Lean 证明。最新状态及验证范围见 [结构悬挂总报告](v5-structural-suspension-2026-12-09.md)。下文的“待完成”仅描述当时状态。

日期：2026-12-09（Asia/Shanghai）

## 1. 本轮完成情况

本轮新增两个 Lean 模块，合计 354 行，包含 **13 个公开定理、1 个私有辅助定理**。
两个模块均已在固定的 Lean 4.35.0-rc2 上通过编译。统一审计入口
`V5ContinuationAxioms.lean` 同时导入二者，13 个公开定理的传递公理依赖均仅为
`propext`、`Classical.choice`、`Quot.sound`。

| 工作项 | 状态 | 范围 |
| --- | --- | --- |
| 指定顶点替换与指定集合回避的联合采样 | 已编译 | 任意实际有限宿主、任意 defect graph、概率权 |
| pair-covered 测试的嵌入版本 | 已编译 | 由源测试覆盖每一对顶点推出整个映射单射 |
| 均匀采样与 completion 差集特化 | 已编译 | 回避预算精确为 `|V(J)|·|Y|/|V(G)|` |
| 合法 completion 替换转回原图 | 已编译 | 使用真实差集非成员，不需要额外 `G ⊆ H` 假设 |
| 有限 product weights 与 hom density 的 L1 扰动界 | 已编译 | 常数只依赖测试图顶点数，允许孤点 |
| replacement 的显式有限计数与 witness 上界 | 数学证明与独立复核完成 | 详细附录；尚未整体转写为 Lean |
| canonical 全 profile 误差与极值空间分类 | 完整数学证明设计 | 详细附录；尚未完成对应 Lean 模块 |
| Theorem 9.1 的 vertex extendability 与全部外层极值空间满射性 | 待接续 | 不能由本轮通用辅助定理单独宣称完成 |

## 2. 当前源码基线与恢复限制

当前运行环境已经重置。上一轮记录的 stage2 提交是
`b278830a1444db2eb772118c0f9c5e7df6a09e07`，分支是
`v5-structural-upgrade`。本轮尚未拿到该提交的源码归档，不能声称已经重编译
stage2 的 `V5Progress` 或完成了对该版本的集成。

实际恢复并编译的旧基线来自用户仓库
`https://github.com/xliu2022/turan-universality-lean.git`，精确提交为
`173becc4c553aaa344e7890b31d088533cd36db8`。本轮使用独立分支
`v5-replacement-sampling-recovery`，仅新增文件，不修改旧证明、Lake 配置或锁定版本。

已找回 V5 手稿，其 SHA256 为
`9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`，
与上一轮记录一致。所需的 stage2 归档名为 `turan-v5-structural-stage2.bundle`；
此前记录的 SHA256 为
`7fc065f3ae841649f409371b6aa9de5c376580fb0e8efbe36356d0aea035680a`。

本轮补丁只增加独立通用文件，便于拿回 stage2 后检查并接入。它不是完整 stage2
源码的替代品，也没有用旧 main 冒充上一轮的 V5 工程。

用户提供的 [PALOMAR 登记](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000051&version=1)
也已核查。[公开记录 JSON](https://data.palomar-registry.org/entries/PALOMAR-2026-12-08-000051-v1.json)
保存的是 `xliu2022/singleton-transfer-lean`，固定提交为
`c425fe4dbb47504170dacc565177cc22900f43bb`，登记定理是
`SingletonTransfer.StructureRegistry.structural_transfer` 和 `stability_spectrum`。
记录中的保全镜像 tag 已通过只读 Git 请求核对，可恢复这项外部依赖。
它不包含本项目缺失的 V5 主工程提交；这不影响它作为 structural transfer
依赖的价值，但它不能替代 stage2 源码归档。

## 3. 已形式化的 replacement sampling

记 `J` 为有限 r-均匀测试图，`G` 为实际采样宿主，`D` 为任意缺陷图，`S` 为
指定替换顶点集合，`Y` 为必须避开的集合。二者无需相同或不交。设 `x` 为概率权，
`m=|V(J)|`、`q=|E(J)|`。新定理假设

\[
 \operatorname{link}_D(x,y)\le\varepsilon\quad(y\in S)
\]

以及严格预算

\[
 m\sum_{y\in Y}x_y+|S|mq(r-1)!\,\varepsilon<t_x(J,G).
\]

结论给出同一个实际映射 `f : V(J) → V(G)`，同时满足：

1. `f` 是 `J → G` 的同态；
2. 所有 `f(a)` 均不属于 `Y`，包括测试图的孤立顶点；
3. 对每个 `y∈S`、每个源坐标 `a`，所有经过 `a` 的测试边在单点替换
   `Function.update f a y` 后都不属于 `D.edges`。

证明把旧 `pinnedFailureCost` 与新的

\[
 \operatorname{sampleHitCost}_Y(f)=\sum_a\mathbf 1[f(a)\in Y]
\]

相加。新的坐标边际恒等式给出该回避代价的期望正好是
`m·∑_{y∈Y} x_y`。若没有满足全部条件的同态，每个同态至少贡献一次坏事件，
则其密度不超过总坏事件期望，与严格预算矛盾。没有假设坏事件互相独立。

`CoversPairs.hom_injective` 进一步给出普通嵌入。所有替换共用同一个 `f`；
这里并未要求一次同时替换多个根，符合手稿逐个指定根替换的规格。

对 V5 取 `J = (K₄³).suspension s`、`r=s+3`、`D=Ĝ\G`、均匀权，即得预算

\[
 (s+4)\frac{|Y|}{n}
 +4|S|(s+4)(r-1)!\,\varepsilon
 <t(J,G).
\]

这补齐了旧 sampler 没有明确给出的 “outside Y”。接入完整 replacement lemma
仍需 frame 正密度、角色刚性及同角色替换在 completion 中合法；这些结构输入
没有被悄悄放进新采样定理的假设。

代码：`TuranUniversality/Density/PinnedSamplingAvoidance.lean`。

## 4. 已形式化的权重扰动界

新模块证明对任意有限测试图 `A`、实际有限宿主 `H` 和两组概率权 `x,y`，

\[
 \boxed{|t_x(A,H)-t_y(A,H)|
 \le |V(A)|\sum_v|x_v-y_v|.}
\]

其基础是更一般的 product-law L1 界和绝对值至多 1 的测试函数期望界。
证明取公共子权 `z_v=min(x_v,y_v)`，令 `c=∑z_v`。顶点权的 L1 距离等于
`2(1-c)`，乘积采样权的 L1 距离至多 `2(1-c^m)`；由
`1-c^m≤m(1-c)` 得到结论。

常数不依赖宿主顶点数，因此可直接用于载集随 n 改变的序列；测试图有孤点
也不影响证明。不需要最大原子质量趋零或额外碰撞误差。

代码：`TuranUniversality/Density/WeightedHomWeightDistance.lean`。

## 5. canonical profile 分类如何接续

令 `J` 是 canonical `G` 的真实 projected data graph，`Ĝ` 为同一 presentation
的补全图，`y_i` 为根类质量，`t` 为 data 质量，`a` 为 data 上归一化权。设

\[
 \Delta=\sum_i|y_i-1/r|+|t-3/r|,
 \qquad \epsilon=\lambda_x(\widehat G)-\lambda_x(G).
\]

将根类 collapse 为单个根点后，完成图的 profile 等于 `S*J` 在权
`(y_i,ta_v)` 下的 profile。该权与平衡权 `(1/r,(3/r)a_v)` 的 L1 距离
精确等于 `Δ`。结合本轮新引理和旧 completion coupling，得到数学上的比较式

\[
 \boxed{|t_x(A,G)-\Sigma_s(\operatorname{weightedProfile}(J,a))(A)|
 \le |V(A)|\Delta+r!|E(A)|\epsilon.}
\]

这条组合后的 suspension-specific 不等式尚待写入 Lean；已经编译的是其中
通用的 L1 部分。完整说明见 `v5-canonical-profile-classification.md`。

对于任意概率权的 canonical 近最优序列，应调用 stage2 的
`suspension_near_optimal` 与 actual completion factorization，不能错误地用仅
适用于均匀权的 `canonical_finite_recovery`。当 `μ=π(F)>0` 时，data 质量最终
正且趋于 `3/r`，`Δ,epsilon→0`，实际 data edge coordinate 趋于 `μ`。

在内层自由 profile 紧空间取子列并使用 `Σ_s` 连续性，就能给出 canonical
加权极值层的等式 `E_can=Σ_s(E(F))`。正向包含必须直接进入 canonical 加权闭包，
不能只引用包含在更大的 `canonicalFamily`-free 极值空间中的结果。

这仍区别于整个外层极值空间的满射性；后者需要先证明 arbitrary-free 近极值图
可通过删除少量顶点、补全等步骤约化到 canonical 序列。

## 6. 验证范围与复现

固定环境：

- Lean：`leanprover/lean4:v4.35.0-rc2`。
- mathlib：`065356127b1dc0016f66b7283ce0ce2c4055aa55`。
- 原 `lake-manifest.json` 的全部依赖版本保持不变。

复现命令（在已应用本轮新增文件的工程根目录执行）：

```bash
lake build TuranUniversality.Density.PinnedSamplingAvoidance TuranUniversality.Density.WeightedHomWeightDistance
lake env lean V5ContinuationAxioms.lean
python3 scripts/check-lean-sources.py
```

本轮两个模块已分别通过编译，统一导入与 13 项 `#print axioms` 查询通过。
源码检查覆盖当前恢复分支的 427 个 Lean 文件；除旧 Challenge 中原有的 3 个
声明占位以外，没有 proof holes。本轮新增源码没有 `sorry`、`admit` 或新公理。

这些结果是 Lean 编译与公理依赖检查，不是新增 PALOMAR 认证，也不是一次新的
独立 kernel export/comparator 验证。没有声称缺失的 stage2 全工程已通过构建。

## 7. 拿回 stage2 后的实施顺序

1. 核对归档与 `b278830`，在原 V5 分支检查应用本轮新增文件，再导入原统一入口。
2. 将 positive frame density、角色刚性和 same-role completion update 与本轮
   sampler 接上，闭合手稿 replacement lemma。
3. 实现所有可能新顶点角色的失败见证，保留投影禁图所有 triples 的实际 outer
   lifts；使用公共框架锁定旧顶点角色，证明 `rh+s+5` 大小的反证见证。
4. 调用旧通用 degree stability 和 low-degree deletion，从 canonical 扩展至任意
   近极值自由序列。
5. 写出 canonical profile coupling/classification，再证明整个外层极值空间等号
   和相应同胚的满射性。

有限计数和顶点见证细节见 `v5-replacement-finite-counting.md`。目前继续整合所缺的
是 stage2 实际源码归档，而不是用户对这些本地证明工作的再次授权。
