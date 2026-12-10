# 加强版 Theorem 1.3：普通密度基线检查点

日期：2026-12-10。此文件记录已经通过 Lean 核验的中间成果；完整加强版 Theorem 1.3 尚未完成，工作仍在继续。

## 已得到的实际数学结论

现在已经构造了一个固定的代数数 θ，满足 3/4 < θ < 1，以及依赖输入字 β 的有限普通 3-均匀禁族 F(β)，并证明：

- 每个 β 都有 π(F(β)) ≥ θ；
- β 不停机时，π(F(β)) = θ；
- 因而若 π(F(β)) > θ，则 β 停机。

主声明是 `TuranUniversality.StructuralThree.FixedOrdinaryDensity.actual_nonhalting_baseline`。其中没有把机器正确性、根编码存在、参数存在、普通图正规化、覆盖条件、局部质量界或内层密度上界作为额外假设。这些条件已经分别由实际构造和证明给出。

这还不是不可判定性的完整新证明，也不是加强版 Theorem 1.3：目前尚未把“β 停机 ⇒ π(F(β)) > θ”以及极值空间、稳定性和编译有效性全部接上。这里的禁族使用已证明语义正确的基础因果机器；最终规范时钟乘积还在接入。

## 本检查点完成的关键工作

### 普通超图到实际停机语义

证明从普通禁族自由的有限超图出发，经保护式约化、实际候选类型分析、歧义删除和宏观定位，得到实际的有限因果圆柱，再读出固定通用机器的停机计算。没有假定原始内层图已满足不适用的全覆盖条件。

`EndpointCoverageObstruction` 证明了一个必须规避的障碍：对原始内层图直接要求旧式覆盖会迫使其边集为空。新的 `ProtectedReducedBridge`、`OrdinaryDecoratedSupport` 与 `OrdinaryMachineGain` 保留整个内层图，并只在合适的粗支撑上做覆盖与圆柱提取。

### 参数和下界均已实际构造

`StatePadding` 用不可达状态补齐类型数，并证明机器语义保持不变。`StructuralFixedParameters` 真正选择一次固定参数；阈值与 β 无关。`FiniteReservoirModel`、`FiniteReservoirLegality`、`FiniteReservoirDensity` 用实际合法的有限超图序列实现宏观基线下界。`FixedOrdinaryUpper` 给出严格 θ < 1。

### 同步器已是真正 Lean 证明

Mazoyer 同步器的 216 项六状态转移表、有限列更新、几何归纳链、有限列与半无限列对应，以及首次同时触发已经完成。`Mazoyer.synchronizes` 对 2 < N 证明 N+1 个位置在时刻 2N 首次同时触发；两位置的失败情形另外明确证明，没有虚报小宽度。

12 个 `Mazoyer*` 模块包含 205 个公共声明、166 个定理。本项目实际移植并由 Lean 验证了证明；没有把外部 Coq 正确性当作 Lean 公理。来源材料及 LGPL 2.1 许可保存在 `docs/reference/mazoyer-duprat-firing-squad/`，固定来源提交为 821676dce0353798b0651d058ffb22b65fb09097。

`FunctionalTrace`、`ClockedWindow`、`PositionTrack` 进一步处理首停机时刻、规范窗口和局部位置轨道。把这些部件组合为实际有限乘积表仍在继续。

### 根编码和有限完成单纯形

`MarkedCatalogueRigidity.exists_rigid_catalogue` 已实际构造单块刚性匹配目录：Hamilton 圆周、其余匹配对的四圈、三个指定短弦及标记刚性全部证明，不再以刚性目录存在作为输入。多块的整体刚性正在接入。

`CompletedProfile` 对实际有限物理核心及每种类型的储备坐标定义完整得分，证明最大值存在，并证明正零缺陷核心可插入正宏观极值点得到严格增益。它尚未宣称实际停机核心的完整合法性或完成极值点唯一性。

## 核验与保留

| 部分 | 模块数 | 显式公共声明 | 定理/引理 |
| --- | ---: | ---: | ---: |
| StructuralThree | 305 | 3667 | 2838 |
| StructuralSuspension | 56 | 453 | 376 |
| Computation | 51 | 787 | 542 |
| V5 目标陈述 | 1 | 9 | 3 |
| 合计 | 413 | 4916 | 3759 |

4,916 个声明逐项运行 `#print axioms`：全部恰好覆盖一次，无缺失、重复或额外声明；所有依赖都在 `propext`、`Classical.choice`、`Quot.sound` 内。目标陈述的公理审计只审计定义及已证明的辅助声明，不表示已经证明目标。

- 三均匀聚合模块编译成功：3817 jobs。
- 旧 `TuranUniversality` 与 `Solution` 入口兼容编译成功：3576 jobs。
- 源码政策检查通过；只有原有独立 `Challenge.lean` 中三个明确声明的题面占位。新证明没有 `sorry`、自定义公理或 `native_decide`。
- 除聚合入口外，旧证明唯一改动是 `Weighted/Grounded.lean` 的 import：将总 Mathlib 导入换为四个具体导入；证明正文逐字节不变。
- Lean、mathlib、V4/V5 稿件与原有比较器/检查脚本保持固定。

## 仍须完成的主链

1. 将规范时钟和验证同步器接成实际有限局部系统，证明任意合法圆柱的 R1/R2 及停机时的合法有限核心构造。
2. 完成多根块整体刚性，换入最终固定根编码。
3. 接上停机严格密度下界。
4. 完成两个相位各自的唯一极值权重、近极值收敛及所有原始模型的分类。
5. 完成固定普通测试、两相紧性/不交性、与整个内层极值空间的同胚，以及原顶点集上的编辑稳定性。
6. 完成实际外层有限禁族编译的原始递归性。
7. 汇总精确的 `Registry.structuralV5Statement` 并应用已证明的升阶传递至每个 r ≥ 3。

本检查点不提供没有依据的完成百分比。密度上界主链已经贯通；完整结构结论仍需要以上真实证明，而非调整定理陈述或增加正确性假设。
