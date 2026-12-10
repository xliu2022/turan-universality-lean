# V5 实际根标记禁图编译：范围与原稿忠实性核对

日期：2026-12-10（北京时间）。

核对来源为 [V5 原稿](../source/turan_universality_V5.tex)，SHA-256 为 `9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291`。重点标签为 `def:v12-root-codes`、`sec:v8-gain-grammar-interface`、`prop:v8-finite-gain-grammar`、`lem:v12-protected-cloning`、`prop:v12-protected-reduction` 和 `prop:v12-root-elimination`。本文核对陈述的数学范围；构建、公理依赖与源码策略的验证记录由本轮主报告分别提供。

## 核对结论

本轮已经把**给定的有限正规则列表**编译成实际有限的根标记三图族。编译器组合了核心位置的相容识别、每次关联的独立根见证、类型声明的正边证书和内层端点的私有伙伴。总图族还加入空候选代码、端点代码不相容和端点根影相邻的实际禁止图。

统一入口 `RootedGuardedCompiler` 因而能够从“避开这一实际图族”推出全局代码合法性、输入规则的合法性、端点载荷代码相容性和端点根影独立性，再接入保持整个内层图的有限补全归约。此前只把这些端点条件作为输入的 `CompiledGuardedReduction` 仍是较基础的桥接层。

**这里得到的是保留命名根和根／数据划分的编译器。** 完整机器规则列表的生成、内层禁图条件的总图族编译、根消去以及加强版 Theorem 1.3 的极值与极限结论，不能由本轮结果直接读出。

## 1. 与原稿逐项对应

| 原稿要求 | 实际代码接口 | 核对结果 |
| --- | --- | --- |
| 枚举保留指定不等式与声明类型的核心识别 | `DecodedIdentifications.identifications`、`DecodedIdentificationFamilies.quotients` | 枚举全部 `Fin n → Fin k` 满射，`k ≤ n`，过滤被压缩的不等式／关系端点及不一致的声明类型。`weakOccurs_iff_identification` 和 `weakOccurs_iff_quotient` 给出双向等价。 |
| 独立根选择和声明证书 | `DecodedPositiveCertificates.admissibleChoices`、`DecodedRootedCompiler.family` | 每个保护边和关系关联独立选择根；声明由实际存在的两根边证明。输出是实际三图，而非只有语义谓词的记录。 |
| 排除非法代码 | `RootedIllegalCodes.free_iff_code_legal` | 有限实际图族的缺席恰好强制每个数据点的候选集合非空。总编译器的最终等价不再额外假定这一条件。 |
| 内层端点用私有伙伴见证 | `RootedPositivePatterns.Pattern.realizes_iff` | 每个标记端点增加两个形式上的私有数据位置，实际同态要求对应的内层三边存在；伙伴不加入完全受保护的外层核心。 |
| 端点载荷代码相容、端点根影独立 | `RootedEndpointCertificates` | `codeFamily` 与 `independenceFamily` 分别给出精确的 `Free`、`UnionFree` 等价，随后并入 `RootedGuardedCompiler.family`。 |
| 一套实际图测试同时表达以上条件 | `RootedGuardedCompiler.unionFree_family_iff` | 在外层图含根、内层图仅含数据边以及规则正性的前提下，准确等价于代码合法、`WeakFree`、端点相容和端点独立四项条件。 |
| 删除及逆向同态闭包 | `RootedPatternFamilies.free_of_subgraph`、`RootedPatternTransport` | 实际见证通过同态复合传递，因此禁图性质可沿固定根的数据映射拉回；包括有限数据限制和空数据集合。 |
| 保护克隆、块内取并、代码补全和有限归约 | `RootedGuardedCompiler.clone`、`normalize`、`exists_normalized_reduction` | 保持同一个已编译图族和整个实际内层图；所有端点质量情形均由现有有限归约接入。 |

输入模式必须真实列出全部物理核心位置及其约束。通用编译器不会自动补出遗漏的端口、中间相位位置、完整因果箭头或声明类型条件。原始 `Relation` 仍是块内关联并；要表达原稿的已声明定义域关系，输入规则必须列出相应声明原子。

## 2. 旧的完全不同核心与允许角色重合的语义已明确分开

`DecodedGuardedPatterns.Occurs` 为任意两个不同核心索引要求根影边，因此其数据赋值自动单射。`WeakOccurs` 只在两个角色的目标数据点不同时要求保护边，允许原稿所需的相容角色识别。

这两者不能直接替换。例如，旧匹配分叉的两个叶子原本由完整核心保护保证不同；直接改用其裸 `WeakOccurs` 会允许合并两个叶子，使一条关联也成为分叉见证。

现有桥接对此给出精确处理：

```text
WeakOccurs (separateAll P) ↔ Occurs P
UnionFree (RootedStrictCompiler.strictFamily E block L)
  ↔ 全局代码合法 ∧ 原来的 DecodedGuardedPatterns.Free E block L
```

第二个等价保留外层／内层形状及输入规则正性前提。旧模式应使用 `strictFamily`，或先把 `L` 换成 `L.image separateAll` 后接入统一编译器；原始逻辑角色方案则使用明确写出的不等式和类型约束。

`DecodedMatchingCatalogue` 已覆盖同型及异型邻居的分叉；`RootedStrictCompiler.matchingFamily` 将两个方向的目录一并编译。它在归约后的正权支持上推出左右唯一邻居，结论没有额外假定语义规则合法性或代码合法性。它仍不是任意未归约图上的无条件全局匹配结论，也不是全部机器与相位规则的目录。

## 3. 正性、声明和私有伙伴的关键边界

`DecodedPositiveCertificates.Positive` 排除 `candidate` 原子。候选成员关系要求实际根代码包含于允许代码，删除边可能使候选增加；因此，含这种原子的任意失败规则不能自动解释为正边禁止模式。声明原子通过排除其他类型的存在边证书编译，但从证书读回单点声明需要代码合法性。总族加入非法代码图，正是为了保证这个读回步骤。

端点必须与载荷代码相容并不造成冲突：`codeFamily` 禁止的是“实际端点上存在一个不允许的根对边”，这是正的失败见证。它允许尚有多个候选、但仍与载荷类型相容的端点，没有给含糊点随意指派类型。

私有位置在源图中分别列出，但目标同态不要求所有私有伙伴全局互异。不同证书的伙伴可以重合，也可以在边允许的情况下与其他核心位置重合；每条目标三边内部必需的不同性由三均匀性保证。只有完整核心的保护边强制核心单射。这与原稿把伙伴排除在外层受保护核心之外的做法一致。

核心有限像分解、私有伙伴见证和根选择均没有假定存在默认数据点或默认根。空核心、空数据类型、空根类型以及空证书目录通过相应的空函数／不存在见证情形处理。边见证也不要求其顶点具有正权重。

## 4. 已证明的有限界及其有效性含义

设根数为 `q`，输入模式 `P` 的核心数、原子数分别为 `n_P,a_P`。相容识别数量满足

\[
|\operatorname{identifications}(P)|\le (n_P+1)n_P^{n_P}.
\]

独立根选择与声明证书的统一界为

\[
C(q,n,a)=\max(1,q)^{n^2+a}\bigl(2^{\binom q2}\bigr)^a.
\]

若输入列表中所有 `n_P ≤ N`、`a_P ≤ M`，`RootedGuardedCompiler.family_order_le` 给出总族每个实际源图的阶数界

\[
q+\max\{6,N+2M\}.
\]

记已枚举的非法代码证书族为 `I_E`，总图族数量满足

\[
|I_E|+\sum_{P\in L}(n_P+1)n_P^{n_P}C(q,n_P,a_P)+q^2+q.
\]

其中端点代码族的每个图恰有 `q+3` 个顶点、数量至多 `q²`；端点独立族的每个图恰有 `q+6` 个顶点、数量至多 `q`。严格语义先添加不等式时，已有接口使用 `a_P+n_P²` 的保守原子数界。

这些图族通过实际有限枚举、过滤、有限像和有限并构造。存在性证明中使用有限像编号或经典选择，不意味着枚举定义依赖一个未给出的选择函数。这里的界依赖**已提供的有限输入**；没有据此证明从机器输入 `β` 生成完整规则目录的函数，也没有证明该完整流程的 `Primrec` 编码或运行时间界。不能把上述通用界直接称作原稿的 `w_β` 或根消去界 `N_β`。

## 5. 最终归约入口仍需什么输入

`RootedGuardedCompiler.model_iff` 和 `exists_normalized_reduction` 仍明确要求：实际内层图 `J` 满足 `P.HomFree J`；外层 `G` 的每条边含根；`U` 精确等于 `J` 的数据端点；给定代码族、根块划分、载荷类型以及有限正规则列表。端点相容和根影独立已由总禁止族推出，不能继续把这两项说成统一入口尚未处理的假设。

结论保留完整 `J`、各根权重及存活内层载荷的归一化权重；实际联合图分数不下降，所得外层图是块内取并与代码补全的公共不动点。保护载荷分支的 reduced 性质作用于汇总内层质量后的粗权重，没有声称展开的内层端点两两被外边覆盖。

`score_le_of_normalized_reduced_bound` 传递的是**另行证明的终态上界**。它没有证明原稿的尖锐值 `F_β(ℓ)`、非停机时 `F=B`、停机时 `F>B`，也没有完成两种极值相位及任意内层极限的有限逼近。

## 6. 单图测试之后尚未消去根

`RootedPatternUnion` 把两种边角色合成一个实际源三图。其成立依赖外层边含根、内层边只含数据，允许的映射始终形如 `Sum.map id f`：每个命名根固定，数据位置仍映到数据。

因此，单图的 `UnionFree` 尚非对任意顶点映射的普通无标号 `HomFree`。`RootedPatternTransport` 的逆向同态闭包也保留这一限制。原稿 `prop:v12-root-elimination` 所需的部分根指定、失败见证延续、有界障碍提取和普通无标号禁止族，还需单独连接；删除边颜色本身不会完成根消去。

接到加强版 Theorem 1.3 的剩余实质工作仍包括：实例化所需有效根码族并生成全部物理机器规则；把内层 `P_β`-hom-free 条件纳入最终普通禁止族；把已有根团、根类与纤维操作的结果接到本编译接口；完成普通根消去；证明正增益／相位补全、尖锐极值、全内层极值空间的两相分类及原顶点集上的编辑稳定性。本轮没有改变 Theorem 1.4 的排除范围。
