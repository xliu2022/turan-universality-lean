module

public import TuranUniversality.StructuralThree.ActiveFirstCompletion
public import TuranUniversality.StructuralThree.ActiveFirstRigidity
public import TuranUniversality.StructuralThree.ProtectedActiveNonneighbors
public import TuranUniversality.StructuralThree.InnerEndpoints

@[expose] public section

/-! # Active-first rigidity from the constructed finite reductions

The expected-score inequality is derived here from endpoint sampling, the
actual active-first merge process, and its exterior-only completion. The only
optimization input is an explicit common upper bound on all reduced terminal
coarse states at coefficient `ℓ`. No expected-score inequality is assumed.

The final wrappers start with the actual union of the original outer and
inner graphs, with the actual normalized coefficient. They remain finite
statements: supplying the manuscript's guarded legality, its reduced upper
bound, and its limit approximation is a separate task.
-/

namespace TuranUniversality.StructuralThree.ProtectedActiveRigidity

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {r : ℕ}

open ProtectedActiveNonneighbors

/-- A common terminal bound controls the actual mean gain after selecting an
endpoint, performing all active-first merges, and reducing the exterior. -/
theorem expected_gain_upper (G : RGraph V r) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ha : 0 < RandomClone.mass x U)
    (κ ℓ F : ℝ)
    (hbound : ∀ u ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y → DecoratedMerge.score G u ℓ y ≤ F) :
    G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 +
      ActiveFirstRigidity.expectedGain (RandomClone.endpointLaw x U (fun v _ => hx.1 v) ha)
        (exteriorMass G D U x) (RandomClone.mass x U) κ ℓ ≤ F := by
  let a := RandomClone.mass x U
  let b := exteriorMass G D U x
  let μ := RandomClone.endpointLaw x U (fun v _ => hx.1 v) ha
  have hpoint : μ.All (fun u =>
      (G.edgePolynomial (RandomClone.weights x U u) + κ * a ^ 3) +
        (ℓ - κ) * a ^ 3 + ℓ * a * b u * (2 * a + b u) ≤ F) := by
    apply (RandomClone.endpointLaw_all x U (fun v _ => hx.1 v) ha).imp
    intro u hu
    have hactive : 0 < RandomClone.weights x U u u := by
      rw [RandomClone.weights_self x U u hu.1]
      exact ha
    obtain ⟨C⟩ := ActiveFirstCompletion.exists_canonical_certificate G D u
      (RandomClone.weights x U u) (RandomClone.probabilityWeights x U u hu.1 hx)
      hactive (hUD hu.1)
    have hterminal : C.law.All (fun y => G.edgePolynomial y + ℓ * (y u) ^ 3 ≤ F) :=
      (C.probability.and C.reduced).imp fun y hy => hbound u hu.1 y hy.1 hy.2
    have h := FiniteLaw.expect_le hterminal
    rw [C.mean_upgraded_score κ ℓ, RandomClone.weights_self x U u hu.1,
      nonneighbor_mass_pool G D U x u hu.1 hx.1] at h
    exact h
  have hmean := FiniteLaw.expect_le hpoint
  simp only [FiniteLaw.expect_add, FiniteLaw.expect_const] at hmean
  have houter : μ.expect (fun u => G.edgePolynomial (RandomClone.weights x U u)) =
      G.edgePolynomial x :=
    RandomClone.endpointLaw_expected_outer G x U (fun v _ => hx.1 v) ha hG
  rw [houter] at hmean
  change G.edgePolynomial x + κ * a ^ 3 +
    ((ℓ - κ) * a ^ 3 + μ.expect (fun u => ℓ * a * b u * (2 * a + b u))) ≤ F
  linarith

/-- Quantitative coefficient saturation and original weighted nonadjacency
follow from actual finite operations and the reduced terminal bound. -/
theorem coefficient_and_nonneighbor_deficit (G : RGraph V r) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ha : 0 < RandomClone.mass x U)
    (κ ℓ F : ℝ) (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (hbound : ∀ u ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y → DecoratedMerge.score G u ℓ y ≤ F) :
    ℓ - κ ≤ (F - (G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3)) /
        (RandomClone.mass x U) ^ 3 ∧
      weightedNonadjacency G D U x ≤
        (F - (G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3)) /
          (2 * ℓ * RandomClone.mass x U) := by
  let μ := RandomClone.endpointLaw x U (fun v _ => hx.1 v) ha
  have hb : μ.All (fun u => 0 ≤ exteriorMass G D U x u) :=
    μ.all_of_forall fun u => exteriorMass_nonneg G D U x u hx.1
  have hs := expected_gain_upper G D U hUD hG x hx ha κ ℓ F hbound
  have hcoef := (ActiveFirstRigidity.active_first_deficit μ (exteriorMass G D U x)
    (RandomClone.mass x U) κ ℓ _ F ha hb hℓ hκ hs).1
  have hnon := ActiveFirstRigidity.active_first_weighted_nonneighbor_deficit μ
    (exteriorMass G D U x) (RandomClone.mass x U) κ ℓ _ F ha hb hℓ hκ hs
  rw [mass_mul_endpointLaw_expected_exteriorMass G D U x (fun v _ => hx.1 v) ha] at hnon
  exact ⟨hcoef, hnon⟩

theorem coefficient_and_nonneighbor_rigidity (G : RGraph V r) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ha : 0 < RandomClone.mass x U)
    (κ ℓ F : ℝ) (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (heq : G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 = F)
    (hbound : ∀ u ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y → DecoratedMerge.score G u ℓ y ≤ F) :
    κ = ℓ ∧ weightedNonadjacency G D U x = 0 := by
  have h := coefficient_and_nonneighbor_deficit G D U hUD hG x hx ha κ ℓ F hℓ hκ hbound
  rw [heq, sub_self, zero_div, zero_div] at h
  have hnon := weightedNonadjacency_nonneg G D U x hx.1
  constructor <;> linarith

/-- At finite equality every positive original endpoint has zero exterior
nonneighbor mass, not merely zero average after choosing an endpoint. -/
theorem endpoint_nonneighbor_mass_zero (G : RGraph V r) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (x : V → ℝ) (hx : ProbabilityWeights x) (ha : 0 < RandomClone.mass x U)
    (κ ℓ F : ℝ) (hℓ : 0 < ℓ) (hκ : κ ≤ ℓ)
    (heq : G.edgePolynomial x + κ * (RandomClone.mass x U) ^ 3 = F)
    (hbound : ∀ u ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y → DecoratedMerge.score G u ℓ y ≤ F) :
    ∀ u ∈ U, 0 < x u → exteriorMass G D U x u = 0 :=
  (weightedNonadjacency_eq_zero_iff G D U x hx.1).mp
    (coefficient_and_nonneighbor_rigidity G D U hUD hG x hx ha κ ℓ F hℓ hκ heq hbound).2

/-- The same quantitative estimate starts with the score of one actual graph,
the union of the original outer and inner edge sets. -/
theorem actual_coefficient_and_nonneighbor_deficit (G J : RGraph V 3) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U) (ℓ F : ℝ) (hℓ : 0 < ℓ)
    (hκ : innerCoefficient J U x ≤ ℓ)
    (hbound : ∀ u ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y → DecoratedMerge.score G u ℓ y ≤ F) :
    ℓ - innerCoefficient J U x ≤
        (F - (ProtectedPayloadGraph.union G J).edgePolynomial x) / (RandomClone.mass x U) ^ 3 ∧
      weightedNonadjacency G D U x ≤
        (F - (ProtectedPayloadGraph.union G J).edgePolynomial x) / (2 * ℓ * RandomClone.mass x U) := by
  have h := coefficient_and_nonneighbor_deficit G D U hUD hG x hx ha
    (innerCoefficient J U x) ℓ F hℓ hκ hbound
  rw [← ProtectedPayloadGraph.actual_score_factorization G J U hG hJ x
    (fun v _ => hx.1 v)] at h
  exact h

theorem actual_coefficient_and_nonneighbor_rigidity (G J : RGraph V 3) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < RandomClone.mass x U) (ℓ F : ℝ) (hℓ : 0 < ℓ)
    (hκ : innerCoefficient J U x ≤ ℓ)
    (heq : (ProtectedPayloadGraph.union G J).edgePolynomial x = F)
    (hbound : ∀ u ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y → DecoratedMerge.score G u ℓ y ≤ F) :
    innerCoefficient J U x = ℓ ∧ weightedNonadjacency G D U x = 0 := by
  apply coefficient_and_nonneighbor_rigidity G D U hUD hG x hx ha
    (innerCoefficient J U x) ℓ F hℓ hκ _ hbound
  rw [← ProtectedPayloadGraph.actual_score_factorization G J U hG hJ x
    (fun v _ => hx.1 v)]
  exact heq

/-- A score strictly above a valid outer bound forces positive actual inner mass. -/
theorem mass_pos_of_actual_gain (G J : RGraph V 3) (U : Finset V)
    (hG : RandomClone.AtMostOne G U) (hJ : ∀ e ∈ J.edges, e ⊆ U)
    (x : V → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (B : ℝ)
    (houter : G.edgePolynomial x ≤ B)
    (hgain : B < (ProtectedPayloadGraph.union G J).edgePolynomial x) :
    0 < RandomClone.mass x U := by
  apply lt_of_le_of_ne (RandomClone.mass_nonneg x U hx)
  intro ha
  have hfactor := ProtectedPayloadGraph.actual_score_factorization G J U hG hJ x hx
  rw [← ha, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at hfactor
  linarith

/-- Finite active-first rigidity with all three conclusions, including
positivity of the inner mass, under the explicit reduced upper bound. -/
theorem actual_rigidity_of_positive_gain (G J : RGraph V 3) (D U : Finset V)
    (hUD : U ⊆ D) (hG : RandomClone.AtMostOne G U)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) (x : V → ℝ) (hx : ProbabilityWeights x)
    (B ℓ F : ℝ) (hℓ : 0 < ℓ) (hκ : innerCoefficient J U x ≤ ℓ)
    (houter : G.edgePolynomial x ≤ B) (hBF : B < F)
    (heq : (ProtectedPayloadGraph.union G J).edgePolynomial x = F)
    (hbound : ∀ u ∈ U, ∀ y, ProbabilityWeights y →
      FiniteDecoratedReduction.Reduced G D y → DecoratedMerge.score G u ℓ y ≤ F) :
    0 < RandomClone.mass x U ∧ innerCoefficient J U x = ℓ ∧
      weightedNonadjacency G D U x = 0 := by
  have ha := mass_pos_of_actual_gain G J U hG hJ x (fun v _ => hx.1 v) B houter
    (by rwa [heq])
  exact ⟨ha, actual_coefficient_and_nonneighbor_rigidity G J D U hUD hG hJ x hx
    ha ℓ F hℓ hκ heq hbound⟩

end TuranUniversality.StructuralThree.ProtectedActiveRigidity
