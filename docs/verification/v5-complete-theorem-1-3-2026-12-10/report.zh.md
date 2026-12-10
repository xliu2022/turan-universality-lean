# 加强版 Theorem 1.3：完成报告

日期：2026-12-10。

## 1. 完成结论

**加强版 V5 Theorem 1.3 已完成 Lean 形式化。** 最终结果直接证明此前独立声明的完整目标，没有剩余的逆向包含、模板逼近、抽样覆盖或结构正确性假设。

```lean
TuranUniversality.Registry.structural_v5_main_theorem :
  TuranUniversality.Registry.structuralV5Statement
```

公开入口：`TuranUniversality/RegistryStructuralV5.lean`。
最后的数学证明：`TuranUniversality/StructuralThree/ClockedFiniteTemplateApproximation.lean`。
独立目标定义：`TuranUniversality/RegistryStructuralV5Statement.lean`，保持原文不变。

原有 Theorem 1.1、1.2、V4 Theorem 1.3 证明保留。Theorem 1.4 的理论独立性结论不在本次完成范围。

## 2. 完整结论的范围

| 要求 | 当前结果 |
|---|---|
| 秩的范围 | 每个 `r ≥ 3`，包括 `r = 3` |
| 编码的有效性 | 每个固定 r 的输出编译器为 primitive recursive；关于 r 与输入词联合可计算 |
| 同一个内层问题 | 所有秩使用同一个实际 primitive-recursive 内层 singleton 编译器 |
| 阈值 | 内层阈值为固定有理数；外层阈值为固定代数数，均位于 (0,1) |
| 固定数据的量词顺序 | 模板、比例、平衡取整、两个测试图及阈值都在输入词之前选定 |
| 不停机 | 密度等于基准阈值；整个普通极值空间只有一个轮廓；两个测试密度均为零 |
| 不停机的稳定性 | 原顶点上的 `StableWithPattern`，含固定平衡取整的模板修改结论 |
| 停机 | 密度严格超过基准；整个普通极值空间恰等于两个非空、不交紧相位的并 |
| 每个相位的内容 | 与整个内层普通极值空间同胚 |
| 两个测试坐标 | 分别为 `(c,0)` 和 `(0,c)`，其中 c>0 |

“整个极值空间”是对 `SetFamily.extremalProfiles` 的等式。此前已经构造出两个相位；本轮最终补齐任意原始普通极值轮廓必属于这两个相位之一的方向。

## 3. 最后的缺口怎样补上

### 3.1 从真实原图得到独立抽样

输入是任意实际合法的有限带根图 H、原概率权重 x，以及实际密度接近极值这一条件。原类分区由 H,x 确定。抽样前只在外部顶点上进行必要的小残余截断，得到基础权重 y；根权重、整个内层的归一化权重和内层系数精确保留，y 与 x 的 L1 距离有定量控制。

`ClockedUniformSampling.exists_uniform` 构造真正的有限乘积概率律，并证明“有支撑、被覆盖、分数足够高”这一好事件的失败概率可任意小。这些性质由输入推出，不作为最终定理的假设。

### 3.2 从未经条件化的乘积律选定一个参考模板

宏观类在抽样前固定。每个好样本的宏观类恰好对应一个有限核心加一个中性角色，并能读回真实的类型与全部七种关联信息。`ClockedGoodReferenceSelection.exists_reference` 在完整乘积律上选出一个真实的好参考样本。

若宏观类数为 k，则阵列不匹配概率由 `(2k+21k²)q` 控制，其中 q 是好事件失败率。这里没有对好事件条件化以后再假定独立。模板由这一次参考选择固定，随后才对其他样本取期望。

### 3.3 回到原图、原权重和整个内层

对数组一致的好样本，固定参考模板与其完整实际样本的修改代价至多 2a。宏观同类内部的模板核为零；其他类的质量由 `max(τ,a+sqrt(a))` 控制。

精确的二次期望恒等式将样本编辑代价传回同一原载体。权重扰动的代价另外计入，使最后的编辑量在原权重 x 下计算。payload 角色恰好对应原内层的 endpoint 集，因此模板保留原来的整个 `inner H`。

取 δ≤1 并合并类内损失、残余槽损失、权重扰动及规范化损失后，得到统一上界

\[
2a+(C+1)q+\frac12\max\left\{\frac{q^2}{256}+\frac q{32},\ a+\sqrt a\right\}+\frac q8,
\qquad C=2k+21k^2.
\]

这个表达式随 a,q→0 趋于零。因而对每个 ε>0，可选择统一的原分数容差，使任意实际原图都能在原顶点上改成保留完整内层的角色模板，修改代价小于 ε。形式化结论为 `ClockedFiniteTemplateApproximation.finiteTemplateApprox`。

### 3.4 从有限模板逼近得到整个普通极值空间的分类

任意普通极值轮廓都有实际原始均匀图的逼近序列。规范化只合并根类，数据顶点仍逐个保留，权重精确为 1/N，且 N→∞。因此所需的 reservoir 碰撞平方质量自动趋零。

固定相位的子列和有限维概率单纯形的紧致性给出角色质量极限；实际边密度达到极值，再结合已证明的最优解唯一性，将它强制为该相位的唯一最优质量。整个内层的极值轮廓通过先前的读回定理保留。

由此证明 `ClockedFiniteTemplateApproximation.reverseInclusion`。结合已经完成的两个相位的实现、同胚和所有秩的 suspension，以及不停机分支，即得到上述无条件公开入口。

## 4. 验证结果

- 最终总构建：**4532 jobs，通过**。
- 自上一检查点 `766252e6c59a886ab574149cee1cf2c13fc1e83c` 新增 **54 个 Lean 模块**。
- 新增 **368 个显式公开声明**，其中 **278 个 theorem/lemma**。
- 对全部 368 个新声明执行 `#print axioms`；数量与清单逐项吻合。
- 最终公开定理及所有新声明只出现标准公理 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx` 或自定义数学公理。
- 新源扫描通过，无 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`ofReduceBool` 等证明或信任绕过命令。
- 全项目扫描 **1257 个 Lean 源文件**，仅有原独立 `Challenge.lean` 的三个故意声明占位。该文件不在 V5 证明依赖链中。
- **1548 个既有文件逐字节保留**。聚合入口只追加 import；两份 README 只在开头添加完成通知，其旧文本逐字保留。独立 V5 目标、旧证明源码、旧注册配置与历史审计记录没有改写。

公理输出的关键行是：

```text
'TuranUniversality.Registry.structural_v5_main_theorem' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

上述结论是本地 Lean 编译及依赖审计的结果。本轮没有发起新的 Palomar 提交，也没有把本地验证称为平台正式注册。

## 5. 复现

固定依赖：

- Lean：`leanprover/lean4:v4.35.0-rc2`。
- mathlib：`065356127b1dc0016f66b7283ce0ce2c4055aa55`。

在源码目录中运行：

```sh
lake exe cache get
lake build TuranUniversality.RegistryStructuralV5 TuranUniversality.StructuralThree
lake env lean docs/verification/v5-complete-theorem-1-3-2026-12-10/axioms.lean
```

完整总构建命令为：

```sh
lake build TuranUniversality Solution TuranUniversality.StructuralThree TuranUniversality.RegistryStructuralV5
```

验证目录包含源清单及哈希、368 个声明的审计驱动、公理输出、构建输出、源策略检查、验证 JSON 和本报告。交付源码包包含当前完整源码、历史恢复 bundle 和相对上一检查点的补丁；可按包内恢复说明重建 Git 历史。

旧报告记录的是各阶段尚未完成时的状态。本报告、顶部 README 通知、公开 V5 入口及本次验证目录共同给出当前状态。
