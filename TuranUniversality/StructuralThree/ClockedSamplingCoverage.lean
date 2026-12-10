module

public import TuranUniversality.StructuralThree.ClockedSamplingGoodProbability
public import TuranUniversality.StructuralThree.ClassSamplingCoverage

@[expose] public section

/-! # Coverage probability for actual compiled class samples

The class map is the zero-shadow clustering of the original graph.  The
cross-class quantity in the independent-sampling estimate is exactly the
actual `crossLoss`, including pairs between the unchanged payload and the
exterior.  Both positive and zero residual mass are treated explicitly.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingCoverage

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples IndependentVectorSampling ClassRepresentativeSampling

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  (S : Finset (Option Data)) (N : ℕ)

local notation "c" => ActualExteriorClusters.fullClass H x
local notation "d" => dataWeights p x
local notation "A" => RootShadow.Adjacent (ClockedRawLaw.outerGraph p H)

def residualMass : ℝ := mass (residual (classMap p H c) d S)

def failure (ω : Slot S N → Data) : ℝ := if Covered p H x c S N ω then 0 else 1

theorem crossMass_eq :
    ClassSamplingPairBounds.crossMass (classMap p H c) A d =
      ClockedJoinedClassErrors.crossLoss p H x := by
  rw [ClassSamplingPairBounds.crossMass_eq]
  rfl

theorem residualMass_nonneg (hx : ProbabilityWeights x) : 0 ≤ residualMass p H x S :=
  IndependentVectorSampling.mass_nonneg _
    (ClassRepresentativeSampling.residual_nonneg _ _ (fun a => hx.1 (.inr a)) S)

theorem residualMass_le_one (hx : ProbabilityWeights x) : residualMass p H x S ≤ 1 := by
  have hd : (∑ a : Data, d a) ≤ 1 := by
    have hs : (∑ r, x (.inl r)) + (∑ a : Data, d a) = 1 := by
      simpa only [Fintype.sum_sum_type, dataWeights] using hx.2
    have hr : 0 ≤ ∑ r, x (.inl r) := Finset.sum_nonneg (fun r _ => hx.1 (.inl r))
    linarith
  apply le_trans _ hd
  apply Finset.sum_le_sum
  intro a _
  unfold ClassRepresentativeSampling.residual
  split_ifs
  · exact hx.1 (.inr a)
  · exact le_rfl

def coverageBound (τ : ℝ) : ℝ :=
  ClockedJoinedClassErrors.crossLoss p H x / τ^2 +
    2 * N * ClockedJoinedClassErrors.crossLoss p H x / (τ * residualMass p H x S) +
    (N : ℝ)^2 * (ClockedJoinedClassErrors.crossLoss p H x + τ * residualMass p H x S) /
      (residualMass p H x S)^2

theorem pairBudget_le (hx : ProbabilityWeights x) (hN : 0 < N) (a₀ : Data)
    (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S, τ ≤ mass (cell (classMap p H c) d j))
    (hlight : ∀ j, j ∉ S → mass (cell (classMap p H c) d j) ≤ τ)
    (hb : 0 < residualMass p H x S) :
    IndependentSampleCoverage.pairBudget A
      (slotProbability (vectors p H x c S N) a₀) (slotMass (vectors p H x c S N)) ≤
      coverageBound p H x S N τ := by
  have h := ClassSamplingCoverage.pairBudget_le (classMap p H c) A d
    (fun a => hx.1 (.inr a)) S N hN a₀ τ hτ hheavy hlight hb
  rw [crossMass_eq p H x] at h
  exact h

theorem expected_failure_le (hx : ProbabilityWeights x) (hN : 0 < N) (a₀ : Data)
    (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S, τ ≤ mass (cell (classMap p H c) d j))
    (hlight : ∀ j, j ∉ S → mass (cell (classMap p H c) d j) ≤ τ)
    (hb : 0 < residualMass p H x S) :
    (distribution p H x c S N hx a₀).expect (failure p H x S N) ≤
      coverageBound p H x S N τ := by
  have h := ClassSamplingCoverage.expected_failure_le (classMap p H c) A d
    (fun a => hx.1 (.inr a)) S N hN a₀ τ hτ hheavy hlight hb
  rw [crossMass_eq p H x] at h
  exact h

theorem pairBudget_zero_residual_le (hx : ProbabilityWeights x) (hN : 0 < N)
    (a₀ : Data) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S, τ ≤ mass (cell (classMap p H c) d j))
    (hb : residualMass p H x S = 0) :
    IndependentSampleCoverage.pairBudget A
      (slotProbability (vectors p H x c S N) a₀) (slotMass (vectors p H x c S N)) ≤
      ClockedJoinedClassErrors.crossLoss p H x / τ^2 := by
  have h := ClassSamplingCoverage.pairBudget_zero_residual_le (classMap p H c) A d
    (fun a => hx.1 (.inr a)) S N hN a₀ τ hτ hheavy hb
  rw [crossMass_eq p H x] at h
  exact h

theorem expected_failure_zero_residual_le (hx : ProbabilityWeights x) (hN : 0 < N)
    (a₀ : Data) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S, τ ≤ mass (cell (classMap p H c) d j))
    (hb : residualMass p H x S = 0) :
    (distribution p H x c S N hx a₀).expect (failure p H x S N) ≤
      ClockedJoinedClassErrors.crossLoss p H x / τ^2 := by
  have h := ClassSamplingCoverage.expected_failure_zero_residual_le (classMap p H c) A d
    (fun a => hx.1 (.inr a)) S N hN a₀ τ hτ hheavy hb
  rw [crossMass_eq p H x] at h
  exact h

theorem residual_slot_le (hx : ProbabilityWeights x) (hN : 0 < N) (i : Fin N) :
    slotMass (vectors p H x c S N) (.inr i) ≤ 1 / N := by
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  change mass ((N : ℝ)⁻¹ • residual (classMap p H c) d S) ≤ _
  simp only [mass, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  change (N : ℝ)⁻¹ * residualMass p H x S ≤ 1 / N
  simpa only [mul_one, one_div] using mul_le_mul_of_nonneg_left
    (residualMass_le_one p H x S hx) (inv_nonneg.mpr hNreal.le)

end TuranUniversality.StructuralThree.ClockedSamplingCoverage
