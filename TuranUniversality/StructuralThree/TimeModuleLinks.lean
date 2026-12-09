module

public import TuranUniversality.StructuralThree.ModuleDomains
public import TuranUniversality.StructuralThree.TimeStars

/-! # Actual time-module links and their exact defect budget

The time-star core is inserted into the actual different-type baseline outside
the module domain.  Its weighted identity is proved from the finite pair set
and the already proved star identity, rather than supplied as structure data.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ModuleData

open scoped BigOperators
open Weighted

universe u v w

variable {Data : Type u} {Kinds : Type v} {Components : Type w}
  [DecidableEq Data] [Fintype Kinds] [DecidableEq Kinds] [Fintype Components]
  {I : Finset Data}

def timeLink (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (S : StarForest (M.leftVertices P) (M.rightVertices P) Components) :
    Finset (Finset Data) := M.link P S.pairs

theorem timeLink_subset (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (S : StarForest (M.leftVertices P) (M.rightVertices P) Components) :
    M.timeLink P S ⊆ I.powersetCard 2 :=
  M.link_subset P S.pairs S.pairs_subset

theorem timeLink_uniform (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (S : StarForest (M.leftVertices P) (M.rightVertices P) Components)
    (p : Finset Data) (hp : p ∈ M.timeLink P S) : p.card = 2 :=
  M.link_uniform P S.pairs S.pairs_subset p hp

/-- The exact time-module identity, for arbitrary signed vertex weights. -/
theorem timeLink_weight (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (S : StarForest (M.leftVertices P) (M.rightVertices P) Components) (x : Data → ℝ) :
    (∑ p ∈ M.timeLink P S, ∏ a ∈ p, x a) =
      elementary Finset.univ (P.mass x) 2 + M.correction (P.mass x) - S.defect x / 2 :=
  M.link_weight_of_core_weight P S.pairs S.pairs_subset x (S.defect x) (S.pairs_weight x)

theorem timeLink_weight_le (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (S : StarForest (M.leftVertices P) (M.rightVertices P) Components) (x : Data → ℝ) :
    (∑ p ∈ M.timeLink P S, ∏ a ∈ p, x a) ≤
      elementary Finset.univ (P.mass x) 2 + M.correction (P.mass x) := by
  rw [M.timeLink_weight P S x]
  exact sub_le_self _ (div_nonneg (S.defect_nonneg x) (by norm_num))

end TuranUniversality.StructuralThree.ModuleData
