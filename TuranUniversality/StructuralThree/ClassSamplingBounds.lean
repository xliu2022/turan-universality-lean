module

public import TuranUniversality.StructuralThree.ClassRepresentativeSampling

@[expose] public section

/-! # Uniform loss bound for class and residual sampling -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassSamplingBounds

open scoped BigOperators Classical
open FiniteIndependentSamples IndependentVectorSampling QuadraticKernelTwins
  ClassRepresentativeSampling

set_option backward.isDefEq.respectTransparency false

variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]

omit [DecidableEq J] in
theorem bilinear_le_half_square (K : V → V → ℝ) (hK : ∀ a b, K a b ≤ 1)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) :
    bilinear K x x ≤ (1 / 2 : ℝ) * (∑ a, x a)^2 := by
  simp only [bilinear, LinearMap.smul_apply, smul_eq_mul, Matrix.toBilin'_apply]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ a, ∑ b, x a * x b := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK a b) (hx a)) (hx b)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]

omit [DecidableEq V] in
theorem residual_mass_le (c : V → J) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (S : Finset J) :
    (∑ a, residual c x S a) ≤ ∑ a, x a := by
  apply Finset.sum_le_sum
  intro a _
  unfold ClassRepresentativeSampling.residual
  split_ifs
  · exact hx a
  · exact le_rfl

theorem residual_bilinear_le_half (c : V → J) (K : V → V → ℝ)
    (hK : ∀ a b, K a b ≤ 1) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hm : (∑ a, x a) ≤ 1) (S : Finset J) :
    bilinear K (residual c x S) (residual c x S) ≤ (1 / 2 : ℝ) := by
  have hl := bilinear_le_half_square K hK (residual c x S) (residual_nonneg c x hx S)
  have h0 : 0 ≤ ∑ a, residual c x S a := Finset.sum_nonneg (fun a _ => residual_nonneg c x hx S a)
  have h1 := (residual_mass_le c x hx S).trans hm
  nlinarith [sq_nonneg (1 - ∑ a, residual c x S a)]

theorem sampling_loss_le (c : V → J) (K : V → V → ℝ) (hK0 : ∀ a b, 0 ≤ K a b)
    (hK1 : ∀ a b, K a b ≤ 1) (x : V → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hm : (∑ a, x a) ≤ 1) (S : Finset J) (N : ℕ) (hN : 0 < N) :
    (∑ i : Slot S N, bilinear K (vector c x S N i) (vector c x S N i)) ≤
      withinQuadratic c K x + (1 / 2 : ℝ) / N := by
  rw [loss_sum_eq c K x S N hN]
  have hleft := selectedQuadratic_le c K hK0 x hx S
  have hright := mul_le_mul_of_nonneg_left
    (residual_bilinear_le_half c K hK1 x hx hm S) (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa only [div_eq_mul_inv, mul_comm] using add_le_add hleft hright

theorem expect_ge (c : V → J) (K : V → V → ℝ) (hdiag : ∀ v, K v v = 0)
    (hK0 : ∀ a b, 0 ≤ K a b) (hK1 : ∀ a b, K a b ≤ 1)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hm : (∑ a, x a) ≤ 1)
    (S : Finset J) (N : ℕ) (hN : 0 < N) (a₀ : V) (constant : ℝ) (l : V → ℝ) :
    objective constant l K x - withinQuadratic c K x - (1 / 2 : ℝ) / N ≤
      (law (slotProbability (vector c x S N) a₀)
        (slotProbability_probability (vector c x S N) (vector_nonneg c x hx S N) a₀)).expect
        (fun ω => objective constant l K (sampledWeights (slotMass (vector c x S N)) ω)) := by
  rw [IndependentVectorSampling.expect_objective_eq (vector c x S N)
    (vector_nonneg c x hx S N) a₀ constant l K hdiag, sum_vector c x S N hN]
  have hl := sampling_loss_le c K hK0 hK1 x hx hm S N hN
  linarith

end TuranUniversality.StructuralThree.ClassSamplingBounds
