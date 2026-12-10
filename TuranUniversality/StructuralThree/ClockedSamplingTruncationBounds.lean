module

public import TuranUniversality.StructuralThree.ClockedSamplingTruncation

@[expose] public section

/-! # Error and expectation bounds after exterior truncation

The original class map is used throughout.  If at most half the exterior
mass is discarded, both quadratic class errors grow by at most four.
Thus the genuine independent sampler after truncation loses at most the
discarded mass, four times the original within-class error, and `1/(2N)`.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedSamplingTruncationBounds

open scoped BigOperators Classical
open TuranUniversality.Computation ClockedFixedParameters ClockedCompletedUpper
  ClockedIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ClockedSamplingTruncation

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

universe u v
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)
  {Label : Type v} [DecidableEq Label] (c : Data → Label) (S : Finset (Option Label))

local notation "y" => truncated p H x c S
local notation "C" => classMap p H c
local notation "K" => ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => x (Sum.inl r))
local notation "A" => RootShadow.Adjacent (ClockedRawLaw.outerGraph p H)
local notation "t" => scale p H x c S

theorem pair_le_scale (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (a b : Data) : y (.inr a) * y (.inr b) ≤ t^2 * (x (.inr a) * x (.inr b)) := by
  have ht : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1).trans (scale_ge_one p H x c S hx hT)
  have hy := ClockedSamplingTruncation.probability p H x c S hx hT
  calc
    _ ≤ (t * x (.inr a)) * (t * x (.inr b)) :=
      mul_le_mul (coordinate_le_scale p H x c S hx hT (.inr a))
        (coordinate_le_scale p H x c S hx hT (.inr b)) (hy.1 (.inr b))
        (mul_nonneg ht (hx.1 (.inr a)))
    _ = _ := by ring

theorem kernel_pair_le_scale (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (a b : Data) :
    y (.inr a) * K a b * y (.inr b) ≤ t^2 * (x (.inr a) * K a b * x (.inr b)) := by
  have hK := ActualShadowKernel.kernel_nonneg (ClockedRawLaw.outerGraph p H)
    (fun r => x (.inl r)) (fun r => hx.1 (.inl r)) a b
  have h := mul_le_mul_of_nonneg_left (pair_le_scale p H x c S hx hT a b) hK
  convert h using 1 <;> ring

theorem within_le_scale (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S) :
    withinQuadratic C
      (ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => y (.inl r)))
      (dataWeights p y) ≤ t^2 * withinQuadratic C K (dataWeights p x) := by
  simp only [root_unchanged]
  unfold withinQuadratic
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ a, ∑ b,
        t^2 * (if C a = C b then x (.inr a) * K a b * x (.inr b) else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      by_cases hab : C a = C b
      · simpa only [ite_eq_left hab, dataWeights] using kernel_pair_le_scale p H x c S hx hT a b
      · simp only [ite_eq_right hab, mul_zero, le_refl]
    _ = _ := by simp only [← Finset.mul_sum, dataWeights]; ring

theorem cross_le_scale (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S) :
    ClassSamplingPairBounds.crossMass C A (dataWeights p y) ≤
      t^2 * ClassSamplingPairBounds.crossMass C A (dataWeights p x) := by
  rw [ClassSamplingPairBounds.crossMass_eq, ClassSamplingPairBounds.crossMass_eq]
  calc
    _ ≤ ∑ a, ∑ b, t^2 * (if C a ≠ C b ∧ ¬ A a b then x (.inr a) * x (.inr b) else 0) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      by_cases hab : C a ≠ C b ∧ ¬ A a b
      · simpa only [ite_eq_left hab, dataWeights] using pair_le_scale p H x c S hx hT a b
      · simp only [ite_eq_right hab, mul_zero, le_refl]
    _ = _ := by simp only [← Finset.mul_sum, dataWeights]

theorem square_scale_le_four (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (hb : discardedMass p H x c S ≤ retainedMass p H x c S) : t^2 ≤ 4 := by
  have hl := scale_ge_one p H x c S hx hT
  have hu := scale_le_two p H x c S hT hb
  nlinarith

theorem within_le_four (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (hb : discardedMass p H x c S ≤ retainedMass p H x c S) :
    withinQuadratic C
      (ActualShadowKernel.kernel (ClockedRawLaw.outerGraph p H) (fun r => y (.inl r)))
      (dataWeights p y) ≤ 4 * withinQuadratic C K (dataWeights p x) := by
  have h0 : 0 ≤ withinQuadratic C K (dataWeights p x) := by
    unfold withinQuadratic
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    split_ifs
    · exact mul_nonneg (mul_nonneg (hx.1 (.inr a))
        (ActualShadowKernel.kernel_nonneg _ _ (fun r => hx.1 (.inl r)) a b)) (hx.1 (.inr b))
    · exact le_rfl
  exact (within_le_scale p H x c S hx hT).trans
    (mul_le_mul_of_nonneg_right (square_scale_le_four p H x c S hx hT hb) h0)

theorem cross_le_four (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (hb : discardedMass p H x c S ≤ retainedMass p H x c S) :
    ClassSamplingPairBounds.crossMass C A (dataWeights p y) ≤
      4 * ClassSamplingPairBounds.crossMass C A (dataWeights p x) := by
  have h0 : 0 ≤ ClassSamplingPairBounds.crossMass C A (dataWeights p x) := by
    rw [ClassSamplingPairBounds.crossMass_eq]
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    split_ifs
    · exact mul_nonneg (hx.1 (.inr a)) (hx.1 (.inr b))
    · exact le_rfl
  exact (cross_le_scale p H x c S hx hT).trans
    (mul_le_mul_of_nonneg_right (square_scale_le_four p H x c S hx hT hb) h0)

theorem expected_failure_le (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (hb : discardedMass p H x c S ≤ retainedMass p H x c S)
    (hS : none ∈ S) (N : ℕ) (hN : 0 < N) (a₀ : Data) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S, τ ≤ mass (cell C (dataWeights p x) j)) :
    (distribution p H y c S N (ClockedSamplingTruncation.probability p H x c S hx hT) a₀).expect
      (IndependentSampleCoverage.failure A (slotMass (vectors p H y c S N))) ≤
      4 * ClassSamplingPairBounds.crossMass C A (dataWeights p x) / τ^2 := by
  have hy := ClockedSamplingTruncation.probability p H x c S hx hT
  have h := ClassSamplingCoverage.expected_failure_zero_residual_le C A (dataWeights p y)
    (fun a => hy.1 (.inr a)) S N hN a₀ τ hτ
    (fun j hj => (hheavy j hj).trans (selected_class_ge p H x c S hx hT j hj))
    (residual_mass_zero p H x c S hS)
  exact h.trans (div_le_div_of_nonneg_right (cross_le_four p H x c S hx hT hb) (sq_nonneg τ))

variable (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)

include hH in
theorem expected_score_ge_original (hx : ProbabilityWeights x) (hT : 0 < retainedMass p H x c S)
    (hb : discardedMass p H x c S ≤ retainedMass p H x c S)
    (N : ℕ) (hN : 0 < N) (a₀ : Data) :
    H.edgePolynomial x - discardedMass p H x c S -
      4 * withinQuadratic C K (dataWeights p x) - (1 / 2 : ℝ) / N ≤
      (distribution p H y c S N (ClockedSamplingTruncation.probability p H x c S hx hT) a₀).expect
        (score p H y c S N) := by
  have he := ClockedSamplingExpectation.expected_score_ge_original p H y c S N β hH
    (ClockedSamplingTruncation.probability p H x c S hx hT) hN a₀
  have hs := (abs_le.mp (score_change p H x c S hx hT)).2
  have hw := within_le_four p H x c S hx hT hb
  linarith

include hH in
theorem score_badMass_le (A₀ : History p β) (hx : ProbabilityWeights x)
    (ha : 0 < payloadMass p H x) (hT : 0 < retainedMass p H x c S)
    (hb : discardedMass p H x c S ≤ retainedMass p H x c S)
    (hS : none ∈ S) (N : ℕ) (hN : 0 < N) (a₀ : Data) (δ : ℝ) (hδ : 0 < δ) :
    (distribution p H y c S N (ClockedSamplingTruncation.probability p H x c S hx hT) a₀).badMass
      (score p H y c S N) (ClockedClosedCore.densityScore p β) δ ≤
      (ClockedClosedCore.densityScore p β - H.edgePolynomial x + discardedMass p H x c S +
        4 * withinQuadratic C K (dataWeights p x) + (1 / 2 : ℝ) / N) / δ := by
  have hy := ClockedSamplingTruncation.probability p H x c S hx hT
  have ha' : 0 < payloadMass p H y := by rw [payloadMass_unchanged]; exact ha
  have hupper := (all_supported p H y c S N hy a₀).imp (fun ω hω =>
    score_le_density p H y c S N β hH A₀ hy ha' hN hS a₀ ω hω)
  have h := FiniteLaw.badMass_le_deficit (distribution p H y c S N hy a₀)
    (score p H y c S N)
    (H.edgePolynomial x - discardedMass p H x c S -
      4 * withinQuadratic C K (dataWeights p x) - (1 / 2 : ℝ) / N)
    (ClockedClosedCore.densityScore p β) (ClockedClosedCore.densityScore p β) δ hδ le_rfl hupper
    (expected_score_ge_original p H x c S β hH hx hT hb N hN a₀)
  convert h using 1
  ring

end TuranUniversality.StructuralThree.ClockedSamplingTruncationBounds
