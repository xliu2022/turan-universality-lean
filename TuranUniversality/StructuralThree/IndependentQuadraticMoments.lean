module

public import TuranUniversality.StructuralThree.FiniteIndependentSamples

@[expose] public section

/-! # Exact quadratic cost of independently selecting representatives

The only loss relative to the mean weighting is the within-slot quadratic
mass. No injectivity assumption is imposed on the sampled original vertices.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.IndependentQuadraticMoments

open scoped BigOperators Classical
open FiniteIndependentSamples QuadraticKernelTwins

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem expect_kernel (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (K : V → V → ℝ) (hdiag : ∀ v, K v v = 0) (i j : I) :
    (law μ hμ).expect (fun ω => (1 / 2 : ℝ) * K (ω i) (ω j)) =
      if i = j then 0 else bilinear K (μ i) (μ j) := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, mul_zero, FiniteLaw.expect_const, ite_true]
  · rw [FiniteLaw.expect_smul, expect_pair μ hμ i j hij]
    simp only [hij, ite_false, bilinear, LinearMap.smul_apply,
      smul_eq_mul, Matrix.toBilin'_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

def collisionLoss (K : V → V → ℝ) (μ : I → V → ℝ) (m : I → ℝ) : ℝ :=
  ∑ i, (m i)^2 * bilinear K (μ i) (μ i)

theorem expect_bilinear (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (K : V → V → ℝ) (hdiag : ∀ v, K v v = 0) (m : I → ℝ) :
    (law μ hμ).expect (fun ω => bilinear K (sampledWeights m ω) (sampledWeights m ω)) =
      bilinear K (meanWeights μ m) (meanWeights μ m) - collisionLoss K μ m := by
  simp_rw [bilinear_sampled, FiniteLaw.expect_sum]
  have he (i j : I) : (law μ hμ).expect (fun ω =>
      m i * m j * ((1 / 2 : ℝ) * K (ω i) (ω j))) =
      m i * m j * (if i = j then 0 else bilinear K (μ i) (μ j)) := by
    rw [FiniteLaw.expect_smul, expect_kernel μ hμ K hdiag]
  simp_rw [he]
  rw [bilinear_mean]
  have hterm (i j : I) :
      m i * m j * (if i = j then 0 else bilinear K (μ i) (μ j)) =
        m i * m j * bilinear K (μ i) (μ j) -
          if i = j then (m i)^2 * bilinear K (μ i) (μ i) else 0 := by
    by_cases hij : i = j
    · subst j
      simp [sq]
    · simp [hij]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, collisionLoss]

theorem expect_linear (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (l : V → ℝ) (m : I → ℝ) :
    (law μ hμ).expect (fun ω => linear l (sampledWeights m ω)) =
      linear l (meanWeights μ m) := by
  change (law μ hμ).expect (fun ω => ∑ v, l v * sampledWeights m ω v) =
    ∑ v, l v * meanWeights μ m v
  rw [FiniteLaw.expect_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [FiniteLaw.expect_smul, expect_sampledWeights]

theorem expect_objective (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (c : ℝ) (l : V → ℝ) (K : V → V → ℝ) (hdiag : ∀ v, K v v = 0) (m : I → ℝ) :
    (law μ hμ).expect (fun ω => objective c l K (sampledWeights m ω)) =
      objective c l K (meanWeights μ m) - collisionLoss K μ m := by
  simp only [objective, QuadraticZeroPairs.score, FiniteLaw.expect_add,
    FiniteLaw.expect_const, expect_linear, expect_bilinear μ hμ K hdiag]
  ring

omit [DecidableEq I] in
theorem collisionLoss_nonneg (K : V → V → ℝ) (hK : ∀ a b, 0 ≤ K a b)
    (μ : I → V → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (m : I → ℝ) :
    0 ≤ collisionLoss K μ m := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (sq_nonneg _)
  simp only [bilinear, LinearMap.smul_apply, smul_eq_mul, Matrix.toBilin'_apply]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg (mul_nonneg (hμ i a) (hK a b)) (hμ i b)

omit [DecidableEq I] in
theorem collisionLoss_le (K : V → V → ℝ) (hK : ∀ a b, K a b ≤ 1)
    (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i)) (m : I → ℝ) :
    collisionLoss K μ m ≤ (1 / 2 : ℝ) * ∑ i, (m i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb : bilinear K (μ i) (μ i) ≤ (1 / 2 : ℝ) := by
    simp only [bilinear, LinearMap.smul_apply, smul_eq_mul, Matrix.toBilin'_apply]
    have hs : (∑ a, ∑ b, μ i a * K a b * μ i b) ≤ 1 := by
      calc
        _ ≤ ∑ a, ∑ b, μ i a * μ i b := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hK a b) ((hμ i).1 a)) ((hμ i).1 b)
        _ = 1 := by simp only [← Finset.mul_sum, (hμ i).2, mul_one]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (m i))]

end TuranUniversality.StructuralThree.IndependentQuadraticMoments
