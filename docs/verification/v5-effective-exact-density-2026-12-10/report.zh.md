# 加强版 Theorem 1.3：有效编译与精确密度检查点

日期：2026-12-10。**加强版 Theorem 1.3 尚未完成，本检查点不声称其已完成。**

## 本轮已完成的数学内容

首先，实际依赖输入词的外层禁图族编译器已证明为原始递归，并已接到实际有限普通三图禁图族。其语义正确性不是一个额外假设：根图自由性、合法呈现、旧族包含、新族下界构造均有证明。因此，固定代数阈值 θ∈(3/4,1) 与停机/不停机的普通密度二分，现已用于这个真正的原始递归编译器。

核心声明为 `Effective.ClockedOrdinaryCompiler.primitive_recursive_density_dichotomy`。

其次，停机情形的普通密度已精确算出。对真实接受历史、真实内层系数 κ=π(inner)/6，两个实际完成多项式有共同最大值 F，并且旧禁图族和有效编译器输出族的普通 Turán 密度都等于 6F。上界覆盖任意普通无禁图图及其任意概率权重；下界来自实际内层变分上确界和有限可实现模型，并未假设存在有限内层极值图。

核心声明为 `StructuralThree.ClockedExactDensity.halting_optimizers_exact_density`，依赖 `ClockedCompletedUpper`、`ClockedGlobalUpper` 和 `CompletedDensityCoefficient` 中的实际上下界。

再次，两个实际测试图在有限完成模型和任意合法内层替换后的密度已分别计算：选中相的密度为正振幅，另一相严格为零。实际根/端口交换保持同一正振幅。这一步验证的是每个坐标，不仅是两坐标之差。

本轮还构造了通用有限多重集角色替换的连续 profile 映射，证明有限模型中的碰撞误差趋零，并将真实有限自由模型序列提升为普通自由极限。实际原图上的有限随机化简律、原权重的代码补全损失界也已建立。这些为后续结构分类提供工具，尚不能单独宣称已经分类全部极值空间。

## 仍未完成的实质内容

- 证明所有普通极值 profile 都来自两个实际相，而不仅构造一些达到正确密度的模型。
- 完成实际有限角色模式、与模型的等价及平衡整数取整。
- 证明内层结构可从外层读回，取得每个完整相与整个内层极值空间的同胚。
- 从原图近极值性得到原顶点上的 o(n³) 编辑稳定性。
- 将三阶结果接入已形式化的悬挂转移，并证明所有 r≥3 的完整 `Registry.structuralV5Statement`。

## 验证范围

编译通过：主工程、Solution、StructuralThree 导入汇总及全部 646 个冻结审计模块，共 4284 个构建任务。

逐个声明审计覆盖 7177 个公有声明，每个恰出现一次；公理集合仅含 `propext`、`Classical.choice`、`Quot.sound` 的子集，没有 `sorryAx`。定理、定义分别保留类型；对目标定义打印公理不等于证明目标。

源代码策略检查仅保留既有的三个独立 Challenge 占位，它们不进入上述已证明结果的依赖。相较基线提交 5e1d8c39213e32f052f35cb1adec06ff169e0e4d，原有证明文件及工程控制文件逐字节不变，唯一既有源码变动为 StructuralThree 导入汇总。

环境固定为 Lean 4.35.0-rc2（11acb17ec6b07a8f9e9173e6845197929540936b）及 mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55。完整命令日志、逐声明清单、SHA-256 及保留检查在 `docs/verification/v5-effective-exact-density-2026-12-10/`。

## 复核

```sh
lake build TuranUniversality Solution TuranUniversality.StructuralThree
lake env lean docs/verification/v5-effective-exact-density-2026-12-10/three-axioms.lean
lake env lean docs/verification/v5-effective-exact-density-2026-12-10/effective-axioms.lean
python3 scripts/check-lean-sources.py
python3 docs/verification/v5-effective-exact-density-2026-12-10/prepare-audit.py check
```

检查脚本还复核已保存的 computation、suspension、target 审计日志。需要重新生成这些日志时，以相应 `*-axioms.lean` 为驱动运行 Lean，并写入同名 `*-axioms.log`。

归档只包含已提交的冻结版本；正在推进的后续文件不混入本快照。恢复目录含 git bundle、相对本轮基线的补丁以及逐文件校验表。
