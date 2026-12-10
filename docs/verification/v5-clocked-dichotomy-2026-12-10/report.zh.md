# 加强版 Theorem 1.3：普通密度双向等价与规范核心里程碑

**本存档仍不是完整加强版 Theorem 1.3。** 独立目标 `TuranUniversality.Registry.structuralV5Statement` 保持原样，尚未给出其证明。当前任务继续进行。

## 本轮已闭合的主结论

在不依赖输入 β 的固定有限参数、真实刚性根编码和固定时钟化通用机上，已经构造普通有限 3-超图禁图族 Fβ 与固定代数数 θ，满足 3/4 < θ < 1，且对每个 β：

- π(Fβ) = θ 当且仅当 β 不停机。
- π(Fβ) > θ 当且仅当 β 停机。

Lean 主入口为 `StructuralThree.ClockedHaltingLower.actual_density_dichotomy`；两个方向分别为 `density_eq_iff` 和 `density_strict_iff`。这里 π 是项目原有的普通 Turán 密度，不是另行定义的抽象分数。

这条证明的正向构造经过：真实停机 → 含墙、同步器、位置时钟和精确输入前缀的接受轨迹 → 两个实际物理相位核心 → 有限剩余顶点 → 实际 Pβ-hom-free 内层超图替换 → 普通禁图族的 hom-free 有限超图 → 严格密度下界。每一连接均已形式化；没有将局部语法正确性、构造合法性或密度下界作为未证假设。

## 结构方面已完成的工作

1. **接受历史唯一。** `Computation.ClockedAcceptingHistory` 定义由真实有限行、局部转移和输入有效性组成的历史，证明存在性与停机等价，并证明这个历史类型至多有一个元素。
2. **实际圆柱是规范基本圆柱。** `StructuralClockedPrimitive.primitive_history_of_budget` 从实际禁图避免、真实图中的证书和已有能量预算导出唯一种子、实际宽度等于基本宽度、宽度不超过高度，以及整条轨迹的逐点标签等式。`StructuralClockedCanonical` 将其精确对应到唯一接受历史。
3. **完整物理核心真正嵌入。** `StructuralCylinderPorts`、`StructuralCylinderEmbedding` 证明实际主点、水平端口、输出端口、payload 和两个相位端口的注入及单例物理类型声明。尚需继续完成所有关系的分数比较。
4. **有限完成问题的最优点唯一且可稳定恢复。** `CompletedStructuralOptimizer`、`CompletedConvergence` 给出唯一最优点和逼近最优时的权重收敛。`CompletedPhaseOptimizers` 证明两相位最大值相等，最优权重通过指定根块及端口交换对应，核心权重严格为正。
5. **普通测试图识别根和类型。** `ClockedFramePinning` 从实际 rooted 禁图避免导出普通 frame 的根固定性和 P/B/N 三种类型固定性。`ClockedPhaseTests` 给出固定的两个普通测试图，证明其覆盖所有顶点对，并从普通同态中读取所需 J/F/G 关系。
6. **编译后端。** 固定有限语法的 primitive-recursive 编译后端已证明。输入相关前缀的完整前端仍在开发，不能由后端完成推断整个编译器已完成。

## 核验

- 整体构建：`TuranUniversality`、`Solution`、V5 聚合模块和本存档全部 592 个审计模块，4230 个构建任务，成功。
- 逐个公开声明核验：**6800/6800 个声明**均以其完整实际导出名称调用 `#print axioms`，每个恰好出现一次。
- 公理依赖仅有 `propext`、`Classical.choice`、`Quot.sound`。没有 `sorryAx` 或自定义公理。
- 相对上一存档 `5f02013fc52af33d5593d0bee086524601950a70`，核对 829 个原有源文件及控制文件；原证明文件逐字节保持不变。唯一集成改动是 `StructuralThree.lean` 增加导入。
- Lean 4.35.0-rc2，Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`。证据和重现脚本位于本目录，源码包附 Git 恢复 bundle。

`Challenge.lean` 的三个原有占位是早先独立声明比较器的规定输入，并未进入本轮已证明结果的依赖；逐声明公理审计已检查实际证明依赖。

## 尚未闭合的加强版结论

完整目标还要求证明：每一个普通极值极限都来自规定构造；不停机时唯一的固定有限角色模式与原顶点集上的 o(n³) 编辑稳定性；停机时恰好两相位、两个测试分别给出 (cβ,0) 与 (0,cβ)，且每个相位与整个内层极值空间同胚；完整输入相关有效编译，以及所有 r≥3 的最终组合。

因此，本轮证明了核心密度双向等价和大量必要的结构定理，但**不能把有限最优点的唯一性等同于整个普通极值空间的分类**。本存档保留这个区别，后续继续完成上述连接。
