module

public import TuranUniversality.StructuralThree.StructuralActualScore
public import TuranUniversality.StructuralThree.MacroMaximum

@[expose] public section

/-! # The actual macro cap after aggregation

Aggregating the original probability weights by physical type preserves
the whole simplex constraint. Consequently the actual macro polynomial
is bounded by its proved, attained maximum. The cap is not a hypothesis
about a particular graph or a particular weighting.
-/

namespace TuranUniversality.StructuralThree.StructuralMacroCap

open scoped BigOperators
open Weighted StructuralPhysicalTypes StructuralActualScore

universe u v w
variable {Roots : Type u} {Data : Type v} {Kinds : Type w}
  [Fintype Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kinds] [DecidableEq Kinds]

/-- Type aggregation preserves the original probability distribution,
including its root coordinates. -/
theorem probability (kind : Data → Kinds) (z : Roots → ℝ) (x : Data → ℝ)
    (hp : ProbabilityWeights (Sum.elim z x)) :
    ProbabilityWeights (Sum.elim z ((typePartition kind).mass x)) := by
  constructor
  · intro a
    cases a with
    | inl r => exact hp.1 (Sum.inl r)
    | inr A => exact mass_nonneg kind x (fun d => hp.1 (Sum.inr d)) A
  · have hm := hp.2
    rw [Fintype.sum_sum_type] at hm ⊢
    change (∑ r, z r) + typeMass ((typePartition kind).mass x) = 1
    rw [typeMass_mass]
    exact hm

variable [DecidableEq Roots] {State : Type w} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  (S : ScalarData Roots (Kind State terminal) Module)
  [Nonempty (Roots ⊕ Kind State terminal)]

/-- The cap for the literal finite code, with no per-weighting macro-bound
assumption. It holds for any original finite data carrier. -/
theorem rawMacro_le_maximum
    (hmodules : ∀ e, S.modules e = modules terminal initial seed e)
    (kind : Data → Kind State terminal) (z : Roots → ℝ) (x : Data → ℝ)
    (hp : ProbabilityWeights (Sum.elim z x)) :
    rawMacro terminal initial seed (codePairs S.codes) S.rootBlock z
      ((typePartition kind).mass x) ≤ S.macroMaximum := by
  rw [macro_eq_phi terminal initial seed S hmodules]
  exact S.jointPhi_le_macroMaximum _ (probability kind z x hp)

end TuranUniversality.StructuralThree.StructuralMacroCap
