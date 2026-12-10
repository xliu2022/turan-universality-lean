module

public import TuranUniversality.StructuralThree.ClassSamplingGoodEdit
public import TuranUniversality.StructuralThree.ClockedSamplerPerturbation

@[expose] public section

/-! # A fixed original outer-template edit bound from the actual sampler

The reference template and array value are fixed before taking the
expectation.  The actual sampler supplies the good-event probability,
and its proved perturbation estimates return the resulting edit bound
to the unchanged original weights.  The only template inputs are its
finite outer property, zero kernel inside its macroscopic classes, and
the explicit bound on every remaining class mass.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedUniformSampling

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  FiniteCoupling ActualShadowKernel

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

universe u v
variable {p : Parameters} {β : BinaryWord} {Data : Type u} [Fintype Data] [DecidableEq Data]
  {H : RGraph (p.Roots ⊕ Data) 3} {x : p.Roots ⊕ Data → ℝ}
  {N : ℕ} {τ δ ε η : ℝ} (Q : Sampler p β H x N τ δ ε η)
  (a₀ : Data)

local notation "c" => ActualExteriorClusters.fullClass H x
local notation "C" => classMap p H c
local notation "S" => selected p H x τ
local notation "G" => ClockedRawLaw.outerGraph p H
local notation "z" => (fun r => Sampler.baseWeights Q (Sum.inl r))
local notation "d" => dataWeights p (Sampler.baseWeights Q)
local notation "μ" => distribution p H (Sampler.baseWeights Q) c S N (Sampler.probability Q) a₀
local notation "P" => ClockedSamplingEvents.Good p β H (Sampler.baseWeights Q) c S N a₀ δ
local notation "w" => weights p H (Sampler.baseWeights Q) c S N

theorem Sampler.expected_edit_le_reference {Value : Type v}
    (T : RGraph (p.Roots ⊕ Data) 3)
    (value : (Slot S N → Data) → Value) (reference : Value)
    (a factor : ℝ) (ha : 0 ≤ a)
    (hmismatch : mismatch μ value reference ≤ factor * ε)
    (hgood : (μ).All (fun ω => P ω → value ω = reference →
      ((G).edgeSymmDifference T).edgePolynomial (w ω) ≤ 2 * a)) :
    (μ).expect (fun ω => ((G).edgeSymmDifference T).edgePolynomial (w ω)) ≤
      2 * a + (factor + 1) * ε := by
  have hp : ProbabilityWeights (Sum.elim z d) := by
    simpa only [ClockedSamplingExpectation.reassemble] using Q.probability
  exact ClassSamplingGoodEdit.expected_edit_le G T z d hp C S N a₀ Q.count_pos
    P value reference a factor ε ha (Q.good_failure a₀) hmismatch hgood

/-- The fixed normalized outer graph is compared at the original
weights.  Normalization loss, if needed, is a separate original-graph
loss already controlled by `ClockedCompletionLoss`. -/
theorem Sampler.original_outer_edit_le_reference {Value : Type v}
    (hx : ProbabilityWeights x) (T : RGraph (p.Roots ⊕ Data) 3) (hT : RootShadow.IsOuter T)
    (value : (Slot S N → Data) → Value) (reference : Value)
    (a factor : ℝ) (ha : 0 ≤ a)
    (hmismatch : mismatch μ value reference ≤ factor * ε)
    (hgood : (μ).All (fun ω => P ω → value ω = reference →
      ((G).edgeSymmDifference T).edgePolynomial (w ω) ≤ 2 * a))
    (M : Finset (Option Data)) (ω : ℝ) (hω : 0 ≤ ω)
    (hzero : ∀ a b, C a = C b → C a ∈ M → kernel T z a b = 0)
    (hsmall : ∀ j, j ∉ M → mass (cell C d j) ≤ ω) :
    ((G).edgeSymmDifference T).edgePolynomial x ≤
      2 * a + (factor + 1) * ε + ClockedJoinedClassErrors.withinLoss p H x +
        ω / 2 + (1 / 2 : ℝ) / N + δ * ε / 32 + δ * ε / 64 := by
  have hp : ProbabilityWeights (Sum.elim z d) := by
    simpa only [ClockedSamplingExpectation.reassemble] using Q.probability
  have h := ClassSamplingGoodEdit.original_edit_le_small_classes G T z d hp C S N a₀
    (ClockedSamplingExpectation.outer_isOuter p H) hT Q.count_pos P value reference a factor ε ha
    (Q.good_failure a₀) hmismatch hgood M ω hω hzero hsmall
  rw [ClockedSamplingExpectation.reassemble] at h
  have hw := Q.within_le hx
  have he := Q.original_edit_le hx G T
  linarith

end TuranUniversality.StructuralThree.ClockedUniformSampling
