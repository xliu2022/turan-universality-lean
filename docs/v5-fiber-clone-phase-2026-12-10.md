# V5 形式化续作：真实行复制的分数桥接与四端口 phase 刚性

日期：2026-12-10。起点：`be96d7e6db4882554c5838f381288fc38e9b68e6`。

**验证状态：新 Lean 源码待编译。** 当前隔离容器没有 `lean`、`lake` 或 mathlib `.olean`，网络 DNS 不可用。下述程序用准确的有理数做了有限测试，并通过源码策略检查；这不能代替 Lean 内核验证。之前 `3a3270b` 已编译证明仍保留，但 `59e0fd7` 和 `be96d7e` 加上的 19 个模块也仍未在本环境通过编译。

## 1. 这轮究竟连接了什么

此前 `GuardedRowCloneScore.cloned_outer_score_pushforward` 证明了把外层图 `G` 按顶点映射 `f` 取逆像后，新的边多项式等于旧图以纤维权重 `f_* x` 求值。但终点采样使用的是 `RandomClone.weights`，因此还有关键的 **`f_* x = RandomClone.weights`** 缺口，只以参数 `hweights` 的形式存在。

这轮新增 `GuardedFiberWeights.lean`，逐坐标证明当 `picked ∈ U` 时：

- 所有根 `r` 的纤维权重不变；
- 被选中的数据端点 `picked` 得到整组端点总质量 `a = Σ_{u∈U}x_u`；
- 其余 `U` 内端点的纤维权重为零；
- 所有 `U` 外数据端点的纤维权重不变。

因此得出完整函数恒等式

\[
 (\operatorname{collapse}_{U,p})_*x
 =\operatorname{RandomClone.weights}(x,U,p),
\]

并得到真正按图操作的精确边得分等式

\[
 P_{G^{(p)}}(x)=P_G(x^{(p)}),
\]

其中 `G^(p)` 是真实行复制后的超图，`x^(p)` 是旧图上集中到 `p` 的权重。

`GuardedCloneExpectation.lean` 结合已有 `RandomClone.expected_edgePolynomial`，在实际根影独立时进一步证明

\[
 \sum_{p\in U}\frac{x_p}{a}P_{G^{(p)}}(x)=P_G(x).
\]

之前随机期望证书只能直接得到右边旧图的**集中权重**形式；这一桥接把它变成了真正的新超图形式。

## 2. 保留完整内层分数和禁图自由性

令 `J⁺` 为 `J` 中所有顶点权重严格正的边组成的内层图，`U⁺` 为它的实际端点集。已存在的源码引理给出 `P_{J⁺}(x)=P_J(x)` 和 `U⁺⊆U`。本轮将它们组合为：

\[
 \sum_{p\in U^+}\frac{x_p}{\sum_{u\in U^+}x_u}
 \left(P_{G^{(p)}}(x)+P_{J^+}(x)\right)
 =P_G(x)+P_J(x).
\]

更进一步，`actual_cloned_union_score_expectation` 还证明上述等式**直接对每个叶子的真实单一超图** `ProtectedPayloadGraph.union G^(p) J⁺` 成立，而不只是把两个形式多项式相加；这一点使用已验证的外层—内层边不交引理。

这里的假设是：`G` 为实际外层三图，`J` 的边全部位于原数据端点集 `U`，`U` 在根影中独立，非负权重，以及 `U⁺` 有非零总质量。

还添加了 `P.HomFree J → P.HomFree J⁺` 的真实内层图同态禁图自由性证明源码。此前的 `PositiveDataEndpointSet.positive_clone_legal` 可用于每个被抽中端点的 positive outer/mixed grammar 合法性；本轮 `cleaned_clone_legal_and_expected` 一次提供这些逐端点合法性与期望得分公式。

**范围限制：** positive outer/mixed grammar 的有限禁形清单尚未被证明完全等于 V5 的 STAR、phase、causal-window、overlap quotient、输入前缀等完整规则。因此这里不是整个 guarded-reduction 合法性定理，更不是 Theorem 1.3 的结束。

## 3. 四端口 phase 的真实有限局部证明

正式 V5 的 phase 模板为

\[
 J=\{pb_0,cb_1\},\quad F=\{pb_1,cb_0\},\quad
 G\in\{J,F\}.
\]

用 `Bool` 的两侧各两个端口建立 `CompleteMatching R`，要求每个左端点有唯一右邻居，并且不同左端点不能共用一个右端点。`FourPortPhase.lean` 给出有限定理：

- 这种 `2×2` 完全匹配只能是同位匹配 `J` 或交换匹配 `F`；
- 两种模板确实都是完全匹配；
- 两个这样完成的 phase 模板若在指定 payload 端点上共用一条相同边，则两者的整个 phase 匹配完全一致。

这些是有限局部相位判别与重叠刚性的实际代码接口，不是“所有极值图恰好两相”的全局结构分类。尤其还需由匹配亏损小及 anchor 规则证明物理 G 在四个实际顶点上确实完成。

## 4. 运行的检查

- `python3 scripts/check-lean-sources.py`：618 个 Lean 源文件通过，无新证明占位（旧 Challenge 的三处不变）。
- `python3 scripts/check-v5-clone-fiber-and-phase.py`：使用 `Fraction` 进行准确计算；10,011 个纤维等式、10,011 个实际复制得分等式、2,342 个期望等式、6,000 个清理得分等式、1,076 个真实并图期望等式、枚举全部 `2×2` 完全匹配，全部通过。
- 固定的 V5 TeX 和基线 Git 历史均已检查；没有改动以前已经编译的辅助定理。
- **未成功运行：** `lake build TuranUniversality.StructuralThree` 和 `lake env lean V5FiberPhaseAxioms.lean`，原因是工具链与缓存均不在本容器中，网络无法获取。没有新公理审计结果。

新审计入口 `V5FiberPhaseAxioms.lean` 预列本轮 19 个待检查定理；需在固定 Lean 4.35.0-rc2、Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` 下逐项编译后执行。由于之前的 19 个模块也未编译，**应先修复 `59e0fd7` 与 `be96d7e` 的全部接口错误，再进行本轮审计**。

## 5. 下一阶段优先级

1. 获取对应 Lean/Mathlib 环境，编译这两轮守卫合法性源码及本轮新模块，修复报错，并逐声明检查公理。
2. 将 STAR、phase、causal-window、重叠商图和输入前缀的实际正向失败模式枚举成完整 grammar，严格验证每个模式的保留及与正向见证接口的等价性。
3. 建立从真实合法 guarded 图到归约终点的同态及粗细表示合法性，完成 terminal-only 上界，而不是假设所有可能权重都满足上界。
4. 恢复正增益产生的闭合原始计算核心，证明两相极值空间分类与原顶点编辑稳定性。

此阶段只推进加强版 Theorem 1.3，Theorem 1.4 继续排除。此前 Theorem 9.1 的四项形式化结论未修改。
