module

public import TuranUniversality.StructuralThree.StructuralTimeExtraction

@[expose] public section

/-! # The seven actual physical defects of a compiled local graph

Every term is extracted from the original graph: the three computational
matchings, the constructed time star forest, and the three phase matchings.
The root-weighted penalty is the actual weighted sum of these seven terms.
Its lower bound and the positive-score budget keep the macro/score
comparison explicit; neither a machine simulation nor a global extremal
formula is built into these definitions.
-/

namespace TuranUniversality.StructuralThree.StructuralPhysicalDefect

open scoped BigOperators
open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler Weighted

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {n : ℕ} (P : RGraph (Fin n) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free (rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)

noncomputable def moduleDefect (x : Data → ℝ) : Module → ℝ :=
  ![(jcMatching terminal initial seed P E block H hH S hcover).defect x x,
    (rcMatching terminal initial seed P E block H hH S hcover).defect x x,
    (kcMatching terminal initial seed P E block H hH S hcover).defect x x,
    (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect x,
    (phaseSystem terminal initial seed P E block H hH S hcover).J.defect x x,
    (phaseSystem terminal initial seed P E block H hH S hcover).F.defect x x,
    (phaseSystem terminal initial seed P E block H hH S hcover).G.defect x x]

noncomputable def totalDefect (x : Data → ℝ) : ℝ :=
  (jcMatching terminal initial seed P E block H hH S hcover).defect x x +
  (rcMatching terminal initial seed P E block H hH S hcover).defect x x +
  (kcMatching terminal initial seed P E block H hH S hcover).defect x x +
  (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect x +
  (phaseSystem terminal initial seed P E block H hH S hcover).defect x

theorem moduleDefect_nonneg (x : Data → ℝ) (e : Module) :
    0 ≤ moduleDefect terminal initial seed P E block H hH S hcover x e := by
  fin_cases e
  all_goals first
    | exact PartialMatching.defect_nonneg _ _ _
    | exact StarForest.defect_nonneg _ _

theorem sum_moduleDefect (x : Data → ℝ) :
    (∑ e, moduleDefect terminal initial seed P E block H hH S hcover x e) =
      totalDefect terminal initial seed P E block H hH S hcover x := by
  simp [moduleDefect, totalDefect, PhaseRelations.System.defect, Fin.sum_univ_succ]
  ring

theorem totalDefect_nonneg (x : Data → ℝ) :
    0 ≤ totalDefect terminal initial seed P E block H hH S hcover x := by
  rw [← sum_moduleDefect]
  exact Finset.sum_nonneg fun e _ => moduleDefect_nonneg terminal initial seed P E block H hH S hcover x e

theorem phaseDefect_le_total (x : Data → ℝ) :
    (phaseSystem terminal initial seed P E block H hH S hcover).defect x ≤
      totalDefect terminal initial seed P E block H hH S hcover x := by
  have hJ := (jcMatching terminal initial seed P E block H hH S hcover).defect_nonneg x x
  have hR := (rcMatching terminal initial seed P E block H hH S hcover).defect_nonneg x x
  have hK := (kcMatching terminal initial seed P E block H hH S hcover).defect_nonneg x x
  have hT := (timeSystem terminal initial seed P E block H hH S hcover).toStarForest.defect_nonneg x
  unfold totalDefect
  linarith

noncomputable def weightedPenalty (Z : Module → ℝ) (x : Data → ℝ) : ℝ :=
  (∑ e, Z e * moduleDefect terminal initial seed P E block H hH S hcover x e) / 2

/-- A lower bound on every root-block coefficient controls the exact
sum of all seven actual physical defects. -/
theorem weightedPenalty_ge (Z : Module → ℝ) (x : Data → ℝ) (γ : ℝ)
    (hZ : ∀ e, 2*γ ≤ Z e) :
    γ * totalDefect terminal initial seed P E block H hH S hcover x ≤
      weightedPenalty terminal initial seed P E block H hH S hcover Z x := by
  have hs : (∑ e, (2*γ) * moduleDefect terminal initial seed P E block H hH S hcover x e) ≤
      ∑ e, Z e * moduleDefect terminal initial seed P E block H hH S hcover x e := by
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right (hZ e)
      (moduleDefect_nonneg terminal initial seed P E block H hH S hcover x e)
  rw [← Finset.mul_sum, sum_moduleDefect] at hs
  unfold weightedPenalty
  linarith

/-- Positive gain over a macro upper bound yields the physical cubic
budget. The score comparison and root-block lower bounds are explicit. -/
theorem budget_of_score_bound (Z : Module → ℝ) (x : Data → ℝ) (p : Data)
    (score Φ B κ u γ : ℝ) (ha : 0 ≤ x p) (hγ : 0 < γ)
    (hZ : ∀ e, 2*γ ≤ Z e) (hmacro : Φ ≤ B) (hκ : κ ≤ u)
    (hscore : score ≤ Φ - weightedPenalty terminal initial seed P E block H hH S hcover Z x +
      κ*(x p)^3) (hgain : B < score) :
    totalDefect terminal initial seed P E block H hH S hcover x < u*(x p)^3/γ := by
  have hpen := weightedPenalty_ge terminal initial seed P E block H hH S hcover Z x γ hZ
  have hk := mul_le_mul_of_nonneg_right hκ (pow_nonneg ha 3)
  apply (lt_div_iff₀ hγ).mpr
  nlinarith

end TuranUniversality.StructuralThree.StructuralPhysicalDefect
