module

public import TuranUniversality.StructuralThree.MacroStability
public import TuranUniversality.StructuralThree.MacroMaximumBounds
public import TuranUniversality.StructuralThree.MacroRegion
public import TuranUniversality.StructuralThree.MacroLineDerivatives

@[expose] public section

/-! # The analytic part of actual macro optimization

This entry assembles uniqueness, positivity, and the explicit maximum-value
estimate, and proves the manuscript's genuine second-derivative bound on a
relatively open convex region. Algebraicity and effective computation of the
optimizer are separate remaining obligations.
-/

namespace TuranUniversality.StructuralThree.ScalarData

open scoped BigOperators
open Weighted MacroLineDerivatives

universe u v w

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]

/-- The true second derivative on a block-constant mass-preserving line
satisfies the manuscript's one-quarter centered curvature bound. -/
theorem phi_curvature_bound (S : ScalarData Roots Kinds Modules)
    (z : Roots → ℝ) (y : Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hzblock : S.BlockConstant z) (hdzblock : S.BlockConstant dz)
    (hmass : rootMass z + typeMass y = 1) (htangent : rootMass dz + typeMass dy = 0)
    (hz : ∀ i, 0 ≤ z i) (hzq : ∀ i, z i ≤ 2 / (Fintype.card Roots : ℝ))
    (hy : ∀ A, 0 ≤ y A) (hyq : ∀ A, y A ≤ 1 / (Fintype.card Roots : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    deriv (deriv (fun t => S.phi (affine z dz t) (affine y dy t))) 0 ≤
      -(1 / 4 : ℝ) * ((∑ A, (dy A) ^ 2) + rootVariance Finset.univ dz) := by
  have hv : 0 ≤ typeMass y := Finset.sum_nonneg fun A _ => hy A
  have hs : rootMass z ≤ 1 := by linarith
  have hc := S.macroSecondVariation_le_centered z y dz dy L hq hz hzq hy hyq hs hL hbase hcorr
  rw [S.phi_second_derivative_zero z y dz dy hzblock hdzblock hmass htangent]
  change S.macroSecondVariation z y dz dy ≤ _
  have hY : 0 ≤ ∑ A, (dy A) ^ 2 := Finset.sum_nonneg fun A _ => sq_nonneg _
  have hV := rootVariance_univ_nonneg dz
  linarith

/-- The same genuine derivative estimate holds at every point of the
explicit relatively open convex macro region, in every affine tangent direction. -/
theorem phi_curvature_bound_on_region (S : ScalarData Roots Kinds Modules)
    (p : Roots ⊕ Kinds → ℝ) (dz : Roots → ℝ) (dy : Kinds → ℝ) (L : ℕ)
    (hq : 0 < Fintype.card Roots)
    (hp : p ∈ MacroRegion.region S (Fintype.card Roots : ℝ))
    (hdz : S.BlockConstant dz) (htangent : rootMass dz + typeMass dy = 0)
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    deriv (deriv (fun t => S.phi (affine (fun r => p (.inl r)) dz t)
      (affine (fun A => p (.inr A)) dy t))) 0 ≤
      -(1 / 4 : ℝ) * ((∑ A, (dy A) ^ 2) + rootVariance Finset.univ dz) := by
  have hb := MacroRegion.inBox_of_mem_region S (Fintype.card Roots : ℝ) p hp
  exact S.phi_curvature_bound (fun r => p (.inl r)) (fun A => p (.inr A)) dz dy L
    hq hp.1.2 hdz (MacroRegion.mass_of_mem_affineDomain S p hp.1) htangent
    (fun r => (hb.1 r).1) (fun r => (hb.1 r).2)
    (fun A => (hb.2 A).1) (fun A => (hb.2 A).2) hL hbase hcorr

variable [Nonempty (Roots ⊕ Kinds)]

/-- The proved optimizer and value conclusions at explicit thresholds.
The chosen actual optimizer is positive and block constant; no algebraicity
or computability conclusion is included in this analytic theorem. -/
theorem macro_optimizer_and_value (S : ScalarData Roots Kinds Modules)
    (ε : ℝ) (L : ℕ)
    (hm : 0 < Fintype.card Kinds) (hε : 0 < ε) (hεupper : ε ≤ 1 / 6)
    (hεm : 2 ≤ ε * (Fintype.card Kinds : ℝ))
    (hL : ∀ e, (S.moduleRoots e).card ≤ L)
    (hlarge : 16 * referenceErrorConstant (Fintype.card Kinds) (Fintype.card Modules) L ≤
      Fintype.card Roots)
    (hsize : 3456 ≤ ε * (Fintype.card Roots : ℝ))
    (hquartic : 6144 * ((Fintype.card Modules : ℝ) * L) ^ 4 ≤
      ε ^ 3 * (Fintype.card Roots : ℝ))
    (hrootSize : 256 * (64 * S.localizationBudget L ε +
      2 * (S.localizationRadius L ε) ^ 2) < (Fintype.card Roots : ℝ))
    (htypeSize : 256 * (64 * S.localizationBudget L ε +
      4 * S.localizationBudget L ε / (Fintype.card Kinds : ℝ)) < (Fintype.card Roots : ℝ))
    (hblocks : ∀ b, (S.rootFiber b).Nonempty → 8 ≤ (S.rootFiber b).card)
    (hbase : 64 * (Fintype.card Kinds : ℝ) + 16 ≤ (Fintype.card Roots : ℝ))
    (hcorr : 4 * (Fintype.card Modules : ℝ) * ((Fintype.card Kinds : ℝ) + 1) *
      (5 * L + (Fintype.card Kinds : ℝ)) ≤ (Fintype.card Roots : ℝ)) :
    (∃! p : Roots ⊕ Kinds → ℝ, ProbabilityWeights p ∧ S.jointPhi p = S.macroMaximum) ∧
      (∀ a, 0 < S.maximumWeights a) ∧ S.BlockConstant (fun r => S.maximumWeights (.inl r)) ∧
      |S.macroMaximum - (coeffA (Fintype.card Roots) +
        (Fintype.card Kinds : ℝ) / (8 * (Fintype.card Roots : ℝ) ^ 2))| ≤
          S.localizationBudget L ε / (Fintype.card Roots : ℝ) ^ 3 ∧
      (3 : ℝ) / 4 < 6 * S.macroMaximum := by
  refine ⟨S.existsUnique_phi_maximizer ε L hm hε hεupper hεm hL hlarge hsize hquartic
    hrootSize htypeSize hblocks hbase hcorr, ?_, ?_, ?_, ?_⟩
  · exact S.maximizer_positive S.maximumWeights ε L S.maximumWeights_probability rfl
      hm hε hεupper hεm hL hlarge hsize hquartic hrootSize htypeSize
  · exact S.blockConstant_of_eq_macroMaximum S.maximumWeights S.maximumWeights_probability rfl hblocks
  · exact S.macroMaximum_abs_reference_le ε L hm hε hεupper hεm hL hlarge hsize hquartic
  · exact S.three_quarters_lt_six_macroMaximum L hm hL hlarge

end TuranUniversality.StructuralThree.ScalarData
