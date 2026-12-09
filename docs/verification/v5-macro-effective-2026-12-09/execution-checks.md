# 实际执行检查

日期：2026-12-09。以下是已执行的 Lean 输入及原始输出。两个命令均退出 0；普通定义的执行只用有限输入及自然数、有理数运算。这些例子不替代通用定理证明。

## 有限网格的精确有理最大化

将以下内容保存到临时文件 `simplex-grid-eval.lean`，在项目目录运行 `lake env lean <临时文件路径>`。

```lean
import TuranUniversality.StructuralThree.SimplexGrid

open TuranUniversality.StructuralThree

private def sampleTerms : RationalPolynomialData (Fin 2) :=
  {(1, ({0, 0, 1} : Multiset (Fin 2)))}

private theorem sampleCover : ∀ i : Fin 2, i ∈ [0, 1] := by decide

private def sampleWinner : Fin 2 → ℚ :=
  SimplexGrid.maximizer [0, 1] sampleCover 0 sampleTerms 6

#eval (SimplexGrid.points [0, 1] sampleCover 6).length
#eval List.ofFn sampleWinner
#eval sampleTerms.evalRat sampleWinner
```

输出：

```text
7
[2 / 3, 1 / 3]
4 / 27
```

执行源码 SHA256：`fcf7f10be3544460b8a30d1243a5d4fcda5835c6fef147441a25485dc55ca1dc`。原始输出 SHA256：`80287d6ae6c90876667e3bf39e733ff290e99cf6acbec1ed3455b1e93112ec03`。

## 显式精度分母

将以下内容保存到临时文件 `precision-budget-eval.lean`，在项目目录运行 `lake env lean <临时文件路径>`。

```lean
import TuranUniversality.StructuralThree.PrecisionBudget

#eval TuranUniversality.StructuralThree.PrecisionBudget.denominator (1 / 3) 12 3
```

输出：

```text
748
```

执行源码 SHA256：`18c3691f34d8566270c543930635f2f3713e757e4de62f2afa2ce978d5217da7`。原始输出 SHA256：`8ba48da128a05fc906b023153699a1d100fbb0325bd7ec13c024b1792a98a058`。
