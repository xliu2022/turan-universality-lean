module

public import TuranUniversality.StructuralThree.RandomClonePolynomial
public import TuranUniversality.StructuralThree.InnerNormalization

@[expose] public section

/-! # Re-expanding a protected coarse weight vector

The endpoint set is expanded using the original normalized weights. No inner
vertex is identified and no inner edge is changed. The selected coarse mass
is distributed proportionally across the original endpoint set; exterior
weights are kept. Pooling this expansion recovers the coarse weights exactly.
This includes the branch in which the active coarse mass is zero.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.ProtectedWeightExpansion

universe u
variable {V : Type u} [DecidableEq V]

/-- Redistribute the active mass using the original inner probability vector. -/
noncomputable def weights (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (v : V) : ℝ :=
  if v ∈ U then y picked * innerWeights U x v else y v

@[simp] theorem weights_mem (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) {v : V} (hv : v ∈ U) :
    weights x U picked y v = y picked * innerWeights U x v := by
  simp [weights, hv]

@[simp] theorem weights_not_mem (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) {v : V} (hv : v ∉ U) :
    weights x U picked y v = y v := by
  simp [weights, hv]

theorem nonneg (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (hx : ∀ v ∈ U, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) :
    ∀ v, 0 ≤ weights x U picked y v := by
  intro v
  by_cases hv : v ∈ U
  · rw [weights_mem x U picked y hv]
    exact mul_nonneg (hy picked) (innerWeights_nonneg U x hx v)
  · rw [weights_not_mem x U picked y hv]
    exact hy v

/-- The original normalized endpoint weights sum to one on the endpoint set. -/
theorem normalized_mass (x : V → ℝ) (U : Finset V)
    (ha : innerMass U x ≠ 0) :
    (∑ v ∈ U, innerWeights U x v) = 1 := by
  calc
    _ = (∑ v ∈ U, x v) / innerMass U x := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v hv
      simp [innerWeights, hv]
    _ = 1 := div_self ha

/-- Expansion puts precisely the active coarse mass into the original set. -/
theorem mass (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (ha : innerMass U x ≠ 0) :
    innerMass U (weights x U picked y) = y picked := by
  calc
    _ = ∑ v ∈ U, y picked * innerWeights U x v := by
      apply Finset.sum_congr rfl
      intro v hv
      exact weights_mem x U picked y hv
    _ = y picked * (∑ v ∈ U, innerWeights U x v) := (Finset.mul_sum _ _ _).symm
    _ = y picked := by rw [normalized_mass x U ha, mul_one]

/-- Pooling an expanded state returns the entire original coarse vector. -/
theorem pooled_eq (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (hp : picked ∈ U) (ha : innerMass U x ≠ 0)
    (hsingle : ∀ v ∈ U, v ≠ picked → y v = 0) :
    RandomClone.weights (weights x U picked y) U picked = y := by
  funext v
  by_cases hv : v ∈ U
  · by_cases hvp : v = picked
    · subst v
      rw [RandomClone.weights_self _ U picked hp]
      exact mass x U picked y ha
    · rw [RandomClone.weights_other _ U picked v hv hvp, hsingle v hv hvp]
  · rw [RandomClone.weights_outside _ U picked v hv, weights_not_mem x U picked y hv]

/-- Positive expanded weights can only occur at positive original vertices. -/
theorem positive_support (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (ha : 0 < innerMass U x) (hy : ∀ v, 0 ≤ y v)
    (hsupport : ∀ v, 0 < y v → 0 < x v) :
    ∀ v, 0 < weights x U picked y v → 0 < x v := by
  intro v hvpos
  by_cases hv : v ∈ U
  · rw [weights_mem x U picked y hv] at hvpos
    have hi : 0 < innerWeights U x v := by
      rcases mul_pos_iff.mp hvpos with h | h
      · exact h.2
      · exact False.elim ((not_lt_of_ge (hy picked)) h.1)
    apply (div_pos_iff_of_pos_right ha).mp
    simpa [innerWeights, hv] using hi
  · rw [weights_not_mem x U picked y hv] at hvpos
    exact hsupport v hvpos

section Finite

variable [Fintype V]

/-- Total mass is conserved even when the protected decoration is erased. -/
theorem sum_weights (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (hp : picked ∈ U) (ha : innerMass U x ≠ 0)
    (hsingle : ∀ v ∈ U, v ≠ picked → y v = 0) :
    (∑ v, weights x U picked y v) = ∑ v, y v := by
  rw [← RandomClone.sum_weights (weights x U picked y) U picked hp,
    pooled_eq x U picked y hp ha hsingle]

theorem probability (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (hp : picked ∈ U) (ha : innerMass U x ≠ 0)
    (hx : ∀ v ∈ U, 0 ≤ x v) (hy : ProbabilityWeights y)
    (hsingle : ∀ v ∈ U, v ≠ picked → y v = 0) :
    ProbabilityWeights (weights x U picked y) :=
  ⟨nonneg x U picked y hx hy.1, (sum_weights x U picked y hp ha hsingle).trans hy.2⟩

end Finite

/-- Every surviving decoration has exactly the old normalized vertex weights. -/
theorem normalized_weights (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (ha : innerMass U x ≠ 0) (hy : y picked ≠ 0) :
    innerWeights U (weights x U picked y) = innerWeights U x := by
  funext v
  by_cases hv : v ∈ U
  · rw [innerWeights, ite_eq_left hv, mass x U picked y ha, weights_mem x U picked y hv]
    exact mul_div_cancel_left₀ _ hy
  · simp [innerWeights, hv]

/-- If the active mass dies, every expanded inner vertex has zero weight. -/
theorem erased (x : V → ℝ) (U : Finset V) (picked : V)
    (y : V → ℝ) (hy : y picked = 0) :
    ∀ v ∈ U, weights x U picked y v = 0 := by
  intro v hv
  simp [weights, hv, hy]

/-- The unchanged actual inner graph realizes exactly its coarse reward. -/
theorem inner_score {r : ℕ} (J : RGraph V r)
    (x : V → ℝ) (U : Finset V) (picked : V) (y : V → ℝ)
    (hJ : ∀ e ∈ J.edges, e ⊆ U) :
    J.edgePolynomial (weights x U picked y) =
      innerCoefficient J U x * (y picked) ^ r := by
  unfold innerCoefficient RGraph.edgePolynomial
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  calc
    _ = ∏ v ∈ e, y picked * innerWeights U x v := by
      apply Finset.prod_congr rfl
      intro v hv
      exact weights_mem x U picked y (hJ e he hv)
    _ = (∏ v ∈ e, innerWeights U x v) * (y picked) ^ r := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, J.uniform e he]
      exact mul_comm _ _

end TuranUniversality.StructuralThree.ProtectedWeightExpansion
