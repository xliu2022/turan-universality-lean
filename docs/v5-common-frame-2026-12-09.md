# V5 形式化进展：共同替换框架与实际分部收敛

> 历史阶段记录：后续已完成 Theorem 9.1 四项结论的 Lean 证明。最新状态及验证范围见 [结构悬挂总报告](v5-structural-suspension-2026-12-09.md)。下文的“待完成”仅描述当时状态。

日期：2026-12-09（Asia/Shanghai）

## 已完成的数学内容

本批工作的中心结果是 V5 手稿 `lem:ss-replacement` 的共同替换框架结论。
证明从实际 canonical presentation 和实际最小度条件出发，不把“存在正密度框架”、
“补全图误差趋零”或“根类比例已经平衡”作为额外假设。

令 `s = r - 3`、`μ = familyTuranDensity F`，并记

\[
\Lambda=\frac{27}{r^r}\frac{\mu}{6}.
\]

给定每个有限图 `Gₙ` 的实际分部 `θₙ`，`Presents F Gₙ θₙ` 包含两个可检查的数学条件：

1. 原图经分部 collapse 后确实映入其实际 projected data graph 的 suspension；
2. 该实际 projected graph 是 `F`-hom-free。

projected graph 的每一条边都来自原图某条实际边的数据三元组，没有另行指定
一个缺少边来源证明的“内层图”。完成图在同一个顶点集上构造，并已经证明：
原图包含于完成图；补全不改变实际投影；补全操作幂等。

## 共同替换框架

主接口在 `StructuralSuspension/NearOptimalFrames.lean`：

```lean
Partition.eventually_commonFrame_of_minimum_links
Partition.eventually_commonFrame_of_minimum_degree
Partition.eventually_commonFrame_of_minimum_degree_growing
```

最后一个接口位于 `UniformFrames.lean`，只要求顶点数趋于无穷，允许有限多个初始空图。
它通过有限尾移调用已验证的非空版本，没有重复或替换原证明。

加权版本要求实际概率权 `xₙ`，以及对每个 `ε > 0` 最终有

\[
\operatorname{link}_{G_n}(x_n,v)\ge r\Lambda-\varepsilon
\quad\text{对所有顶点 }v.
\]

另给定 `μ ≥ μ₀ > 3/4`，指定替换集合 `Sₙ` 的大小一致有界，回避集合 `Yₙ`
的总概率质量趋零。结论给出同一个实际映射

```lean
f : Fin s ⊕ Fin 4 → V n
```

使得：

- `f` 是悬挂四面体到原图的普通嵌入；
- `f` 的整个像避开 `Yₙ`；
- 源根与原图根类按某个置换匹配，四个数据点进入数据类；
- 每个 `y ∈ Sₙ` 若属于第 `i` 个根类，就可以替换匹配的那个根代表；
  替换后的整个框架仍是原图中的普通嵌入；
- 所有这些单点替换共用相同的数据四点和其余根代表。

`Sₙ` 与 `Yₙ` 可以不同，也可以相交。这里不要求把多个指定根顶点一次同时替换。
均匀版本把条件直接写成

\[
d_{G_n}(v)\ge(r\Lambda-\varepsilon)|V_n|^{r-1}.
\]

### 关键证明链

1. Euler 恒等式把最小 link 下界转为实际边多项式趋于 `Λ`。
2. 真实投影的 hom-freeness 给出内层上界 `6 λ(J,a) ≤ μ`。
3. 全局悬挂乘积上界和旧 AM–GM 唯一极值点定理给出各根质量趋于 `1/r`、
   数据质量趋于 `3/r`、归一化内层多项式趋于 `μ/6`，并给出完成误差趋零。
4. 对真实有限加权三图证明
   `t(K₄³,J) ≥ 4 · (6 λ(J,a)) - 3`。
5. 固定源根标签的同态贡献给出悬挂框架下界；仅需要下界，故无需乘上根排列数 `s!`。
6. 有限权重扰动界和完成图缺边界把该正密度下界转回原图。
7. 全权重完成图上界与最小 link 条件推出缺失 link 一致趋零。
8. 一次联合抽样避开指定顶点和所有指定替换的缺边；根刚性证明同角色替换
   在完成图合法，再转回原图。源框架覆盖所有顶点对，因而同态必为嵌入。

可用于抽样的正下界只依赖 `s` 与给定的 `μ₀`。具体定义是

\[
c(s,\mu_0)=\frac12r^{-s}(3/r)^4
\left(4\frac{\mu_0+3/4}{2}-3\right)>0.
\]

证明无需输入精确的 `μ`，也不要求预先给定各极限的收敛速度。

## 实际 canonical 序列的全部测试坐标

在 `PartitionConvergence.lean` 中还证明：对于任意固定有限测试图 `A`，
接近最优值的 canonical 加权序列满足

\[
t_{x_n}(A,G_n)
-t_{\mathrm{balanced}}\left(A,(\operatorname{projected}(G_n,\theta_n))^{+s}\right)
\longrightarrow0.
\]

右侧使用该序列自己的实际 projected graph 和由原概率权计算出的归一化数据权。
测试图允许有孤立点，有限载集允许随指标变化；此收敛接口支持任意 filter。

其有限误差估计为

\[
|t_x(A,G)-t_{\mathrm{balanced}}(A,J^{+s})|
\le |V(A)|\left(\sum_i|y_i-1/r|+|t-3/r|\right)
+r!|E(A)|\bigl(\lambda_x(\widehat G)-\lambda_x(G)\bigr).
\]

数据质量为零的早期情形已在多项式分解中处理；没有把全程数据质量正性
加为假设。归一化数据权最终是概率权，是由 `t → 3/r > 0` 推出的结论。

## 顶点角色识别

`ExactTransversal.lean` 与 `FrameRigidity.lean` 直接复用旧 `RGraph.suspension`。
若源三图没有精确横截集，任意悬挂同态都会置换根，并把非孤立数据顶点送入数据部。
已经证明 `K₄³` 满足该条件。

`RootPinning.lean` 进一步证明：在任何第二个实际 suspension presentation 中，
共同框架的全部指定根顶点都会按同一个置换保留原角色。这个结论来自已经存在的
替换框架，不把“角色被固定”作为输入。它为后续的小型反例见证提供了所需接口。

`DataPinning.lean` 再用一个实际 incident edge 证明：该边的根顶点一旦固定，
原有数据顶点就不能进入任何根类。`WitnessSupport.lean` 用真实 incident edges
构造支持集 `Y`，并证明精确界 `|Y| ≤ r|X|`，保留手稿所需的 `rh`，而非较弱的
`(r+1)h`。这些局部接口尚未被冒充为完整的 vertex extendability 定理。

## 对整篇手稿的状态判断

本批已经闭合共同替换框架及上述 canonical 近极值坐标结论。
**这还不是整个 Theorem 9.1 的形式化完成声明。** 尚需把各可能新顶点角色的失败见证
及其实际边 lifts 拼接，证明 vertex extendability，再调用旧 degree stability/
low-degree deletion。之后才能覆盖任意外层自由近极值序列，并建立全部外层极值空间
与内层空间之间的同胚及稳定性传递。

尤其不能把“已经给定 canonical presentation 的序列具有正确极限”误写成
“任意外层自由近极值序列已经被证明 canonical”，或误写成完整外层极值空间的满射性。

按用户决定，Theorem 1.4 的 ZFC 独立性形式化不在本批工作范围内。
V5 Theorem 1.3 的全部高均匀度结构结论仍需上述 Theorem 9.1 总定理完成后接入。

## 实际代码基线与复用

源码基线来自用户的 `xliu2022/turan-universality-lean`，上游固定提交：

```text
173becc4c553aaa344e7890b31d088533cd36db8
```

本批接在已保存的 replacement sampling/L1 扰动提交之后：

```text
2767b1010581c24adee6cd38c413ca3055527f5d
```

实际复用了旧 suspension、加权同态密度、pushforward/inverse image、family density
上界、AM–GM 收敛、完成图缺失 link 等实现。本批没有改动旧 Lean 证明、工具链版本
或 `lake-manifest.json`。

`singleton-transfer-lean` 的固定版本及 PALOMAR 登记仍是后续结构传递的外部依赖信息。
本批悬挂局部证明不需要调用其 structural transfer 定理；没有声称已经恢复此前
缺失的 V5 bridge/stage2 源码，也没有以旧基线冒充该丢失提交。

## 复现与验证范围

工具链为 `leanprover/lean4:v4.35.0-rc2`，mathlib 固定于
`065356127b1dc0016f66b7283ce0ce2c4055aa55`。

统一入口、完整公理审计和源码检查命令：

```bash
lake build TuranUniversality.StructuralSuspension
lake env lean V5StructuralAxioms.lean
python3 scripts/check-lean-sources.py
```

最终检查结果、源码哈希、提交哈希及文件清单见随包的验证记录。
这里的验证是实际 Lean 编译、公理依赖与源码策略检查，不是新增 PALOMAR 认证。

### 本批最终验收

- 新增证明模块：18 个，合计 2410 行（不含聚合入口、公理查询文件和文档）。
- 公开定理：128 个，统一 `#print axioms` 全部通过，只含
  `propext`、`Classical.choice`、`Quot.sound` 中的公理。
- 聚合构建：exit 0，3163 项依赖构建/复用完成；新模块没有 warning。
- 源码策略检查：447 个 Lean 源文件，通过。旧 `Challenge.lean` 的三个既有
  声明占位仍按原策略保留；本批新证明没有 proof holes，亦不依赖这些占位。
- 固定依赖未变；旧源文件未改；本批主目标不包含 Theorem 1.4。

复现时应构建本批聚合入口。上述结果不声称本轮重新构建了旧项目的全部默认目标，
也不声称重建了此前缺失的 stage2 提交。
