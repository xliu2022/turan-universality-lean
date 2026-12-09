module

public import TuranUniversality.StructuralThree.ModuleLinks
public import TuranUniversality.StructuralThree.TimeModuleLinks

@[expose] public section

/-! # Concrete ordinary and time relations in a module

The two alternatives contain actual finite relations. Their link budgets are
theorems about those relations, not assumptions stored in a presentation.
-/

namespace TuranUniversality.StructuralThree

open scoped BigOperators
open Weighted

universe u v w

variable {Data : Type u} {Kinds : Type v} [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds] {I : Finset Data}

/-- An ordinary partial matching or a time star forest on the actual module domain. -/
inductive ModuleRelation (M : ModuleData Kinds) (P : TypePartition I Kinds)
    (Components : Type w) [Fintype Components] where
  | matching (D : PartialMatching (M.leftVertices P) (M.rightVertices P))
  | time (S : StarForest (M.leftVertices P) (M.rightVertices P) Components)

namespace ModuleRelation

variable {M : ModuleData Kinds} {P : TypePartition I Kinds}
  {Components : Type w} [Fintype Components]

def link (R : ModuleRelation M P Components) : Finset (Finset Data) :=
  match R with
  | .matching D => M.matchedLink P D
  | .time S => M.timeLink P S

noncomputable def defect (R : ModuleRelation M P Components) (x : Data → ℝ) : ℝ :=
  match R with
  | .matching D => D.defect x x
  | .time S => S.defect x

theorem link_uniform (R : ModuleRelation M P Components) (p : Finset Data)
    (hp : p ∈ R.link) : p.card = 2 := by
  cases R with
  | matching D => exact M.matchedLink_uniform P D p hp
  | time S => exact M.timeLink_uniform P S p hp

theorem link_subset (R : ModuleRelation M P Components) : R.link ⊆ I.powersetCard 2 := by
  cases R with
  | matching D => exact M.matchedLink_subset P D
  | time S => exact M.timeLink_subset P S

theorem defect_nonneg (R : ModuleRelation M P Components) (x : Data → ℝ) :
    0 ≤ R.defect x := by
  cases R with
  | matching D => exact D.defect_nonneg x x
  | time S => exact S.defect_nonneg x

/-- The same exact budget for either actual physical relation. -/
theorem link_weight (R : ModuleRelation M P Components) (x : Data → ℝ) :
    (∑ p ∈ R.link, ∏ d ∈ p, x d) =
      elementary Finset.univ (P.mass x) 2 + M.correction (P.mass x) - R.defect x / 2 := by
  cases R with
  | matching D => exact M.matchedLink_weight P D x
  | time S => exact M.timeLink_weight P S x

end ModuleRelation

end TuranUniversality.StructuralThree
