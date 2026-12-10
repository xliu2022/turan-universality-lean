module

public import TuranUniversality.StructuralThree.ClockedUniformSampling
public import TuranUniversality.StructuralThree.WeightedPairPerturbation

@[expose] public section

/-! # Returning actual sampler estimates to the original weights

The original classes remain fixed.  Their unselected masses and
within-class kernel error change only by the proved L1 perturbation.
Every actual three-graph edit polynomial changes by half that amount.
The chosen class cutoff also tends to zero quantitatively with the
failure tolerance, directly from the already constructed settings.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedUniformSampling

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  WeightedPairPerturbation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u
variable {p : Parameters} {β : BinaryWord} {Data : Type u} [Fintype Data] [DecidableEq Data]
  {H : RGraph (p.Roots ⊕ Data) 3} {x : p.Roots ⊕ Data → ℝ}
  {N : ℕ} {τ δ ε η : ℝ} (Q : Sampler p β H x N τ δ ε η)

local notation "c" => ActualExteriorClusters.fullClass H x
local notation "C" => classMap p H c
local notation "K" => ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (Sum.inl r))

theorem Sampler.data_l1_le :
    (∑ a : Data, |Q.baseWeights (.inr a) - x (.inr a)|) ≤ δ * ε / 32 :=
  (WeightedPairPerturbation.data_l1_le x Q.baseWeights).trans Q.l1_small

theorem Sampler.unselected_mass_le (j : Option Data) (hj : j ∉ selected p H x τ) :
    mass (cell C (dataWeights p Q.baseWeights) j) ≤ τ + δ * ε / 32 := by
  have h := cell_mass_le C (dataWeights p x) (dataWeights p Q.baseWeights) j
  have hsmall := unselected_light p H x τ j hj
  have hl := Q.data_l1_le
  change (∑ a : Data, |dataWeights p Q.baseWeights a - dataWeights p x a|) ≤ δ * ε / 32 at hl
  linarith

theorem Sampler.within_le (hx : ProbabilityWeights x) :
    withinQuadratic C
      (ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => Q.baseWeights (.inl r)))
      (dataWeights p Q.baseWeights) ≤ ClockedJoinedClassErrors.withinLoss p H x + δ * ε / 32 := by
  have hK₀ := ActualShadowKernel.kernel_nonneg (ClockedRawLaw.outerGraph p H)
    (fun r => x (.inl r)) (fun r => hx.1 (.inl r))
  have hprob : ProbabilityWeights (Sum.elim (fun r => x (.inl r)) (dataWeights p x)) := by
    rwa [ClockedSamplingExpectation.reassemble]
  have hK₁ := ActualClusterErrors.kernel_le_one_probability (ClockedRawLaw.outerGraph p H)
    (fun r => x (.inl r)) (dataWeights p x) hprob
  have h := WeightedPairPerturbation.within_le C K hK₀ hK₁
    (dataWeights p x) (dataWeights p Q.baseWeights)
    (fun a => hx.1 (.inr a)) (fun a => Q.probability.1 (.inr a))
    (data_mass_le_one x hx) (data_mass_le_one Q.baseWeights Q.probability)
  have hz : (fun r => Q.baseWeights (.inl r)) = (fun r => x (.inl r)) := funext Q.roots_fixed
  rw [hz]
  change withinQuadratic C K (dataWeights p Q.baseWeights) ≤
    withinQuadratic C K (dataWeights p x) + δ * ε / 32
  have hl := Q.data_l1_le
  change (∑ a : Data, |dataWeights p Q.baseWeights a - dataWeights p x a|) ≤ δ * ε / 32 at hl
  linarith

theorem Sampler.polynomial_change_le (hx : ProbabilityWeights x) (G : RGraph (p.Roots ⊕ Data) 3) :
    |G.edgePolynomial Q.baseWeights - G.edgePolynomial x| ≤ δ * ε / 64 := by
  have h := G.edgePolynomial_weight_change_le x Q.baseWeights hx Q.probability
  have hl := Q.l1_small
  linarith

theorem Sampler.edit_change_le (hx : ProbabilityWeights x) (G T : RGraph (p.Roots ⊕ Data) 3) :
    |(G.edgeSymmDifference T).edgePolynomial Q.baseWeights -
      (G.edgeSymmDifference T).edgePolynomial x| ≤ δ * ε / 64 :=
  Q.polynomial_change_le hx (G.edgeSymmDifference T)

theorem Sampler.original_edit_le (hx : ProbabilityWeights x) (G T : RGraph (p.Roots ⊕ Data) 3) :
    (G.edgeSymmDifference T).edgePolynomial x ≤
      (G.edgeSymmDifference T).edgePolynomial Q.baseWeights + δ * ε / 64 := by
  have h := (abs_le.mp (Q.edit_change_le hx G T)).1
  linarith

end TuranUniversality.StructuralThree.ClockedUniformSampling

namespace TuranUniversality.StructuralThree.ClockedSamplingSettings

open TuranUniversality.Computation ClockedFixedParameters

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {p : Parameters} {β : BinaryWord} {F δ ε η : ℝ}

theorem Settings.cutoff_le (R : Settings p β F δ ε η) (hε : 0 ≤ ε) :
    R.cutoff ≤ δ * ε^2 / 256 := by
  have hN : (1 : ℝ) ≤ R.count := by exact_mod_cast R.count_pos
  have hN₂ : (1 : ℝ) ≤ (R.count : ℝ)^2 := by nlinarith
  have hq : 0 ≤ coefficient R.count R.cutoff R.smallResidual :=
    (coefficient_pos _ _ _ R.cutoff_pos R.smallResidual_pos).le
  have hprod := mul_nonneg hq R.classError_pos.le
  have hlarge := R.coverage_large
  have hres : (R.count : ℝ)^2 * R.cutoff / R.smallResidual ≤ ε / 4 := by linarith
  have hmul := (div_le_iff₀ R.smallResidual_pos).mp hres
  have hsmall := mul_le_mul_of_nonneg_left R.smallResidual_score (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 4))
  have hcut := mul_le_mul_of_nonneg_right hN₂ R.cutoff_pos.le
  nlinarith

end TuranUniversality.StructuralThree.ClockedSamplingSettings
