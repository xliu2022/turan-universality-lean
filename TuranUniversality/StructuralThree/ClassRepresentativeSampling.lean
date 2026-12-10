module

public import TuranUniversality.StructuralThree.IndependentVectorSampling

@[expose] public section

/-! # One representative per selected class and many residual samples

All vectors and samples are on the original vertex carrier. A selected class
contributes one slot carrying its entire mass. The complement contributes
`N` independent slots, each carrying one `N`th of the residual mass.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassRepresentativeSampling

open scoped BigOperators Classical
open FiniteIndependentSamples IndependentQuadraticMoments IndependentVectorSampling
  QuadraticKernelTwins

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]

def cell (c : V → J) (x : V → ℝ) (j : J) (v : V) : ℝ :=
  if c v = j then x v else 0

def residual (c : V → J) (x : V → ℝ) (S : Finset J) (v : V) : ℝ :=
  if c v ∈ S then 0 else x v

abbrev Slot (S : Finset J) (N : ℕ) := ↥S ⊕ Fin N

def vector (c : V → J) (x : V → ℝ) (S : Finset J) (N : ℕ) : Slot S N → V → ℝ
  | .inl j => cell c x j.val
  | .inr _ => (N : ℝ)⁻¹ • residual c x S

omit [Fintype V] [DecidableEq V] in
theorem cell_nonneg (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (j : J) (v : V) :
    0 ≤ cell c x j v := by
  unfold cell
  split_ifs <;> first | exact hx v | rfl

omit [Fintype V] [DecidableEq V] in
theorem residual_nonneg (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (S : Finset J) (v : V) : 0 ≤ residual c x S v := by
  unfold residual
  split_ifs <;> first | exact hx v | rfl

omit [Fintype V] [DecidableEq V] in
theorem vector_nonneg (c : V → J) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (S : Finset J) (N : ℕ) (i : Slot S N) (v : V) : 0 ≤ vector c x S N i v := by
  cases i with
  | inl j => exact cell_nonneg c x hx j.val v
  | inr k => exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (residual_nonneg c x hx S v)

omit [Fintype V] [DecidableEq V] in
theorem sum_cell (c : V → J) (x : V → ℝ) (S : Finset J) (v : V) :
    (∑ j : ↥S, cell c x j.val v) = if c v ∈ S then x v else 0 := by
  rw [Finset.sum_coe_sort S (fun j => cell c x j v)]
  simp [cell]

omit [Fintype V] [DecidableEq V] in
theorem sum_vector (c : V → J) (x : V → ℝ) (S : Finset J) (N : ℕ) (hN : 0 < N) :
    (∑ i : Slot S N, vector c x S N i) = x := by
  funext v
  rw [Finset.sum_apply, Fintype.sum_sum_type]
  change (∑ j : ↥S, cell c x j.val v) +
    (∑ _ : Fin N, (N : ℝ)⁻¹ * residual c x S v) = x v
  rw [sum_cell]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
  by_cases hv : c v ∈ S <;> simp [residual, hv]

def withinQuadratic (c : V → J) (K : V → V → ℝ) (x : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, if c a = c b then x a * K a b * x b else 0

def selectedQuadratic (c : V → J) (K : V → V → ℝ) (x : V → ℝ) (S : Finset J) : ℝ :=
  ∑ j : ↥S, bilinear K (cell c x j.val) (cell c x j.val)

theorem selectedQuadratic_eq (c : V → J) (K : V → V → ℝ) (x : V → ℝ)
    (S : Finset J) : selectedQuadratic c K x S =
      (1 / 2 : ℝ) * ∑ a, ∑ b,
        if c a = c b ∧ c a ∈ S then x a * K a b * x b else 0 := by
  unfold selectedQuadratic
  simp only [bilinear, LinearMap.smul_apply, smul_eq_mul, Matrix.toBilin'_apply]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_coe_sort S (fun j => cell c x j a * K a b * cell c x j b)]
  by_cases hab : c a = c b
  · simp [cell, hab, ← ite_and]
  · have hzero (j : J) : cell c x j a * K a b * cell c x j b = 0 := by
      by_cases ha : c a = j
      · have hb : c b ≠ j := fun hb => hab (ha.trans hb.symm)
        simp [cell, hb]
      · simp [cell, ha]
    simp [hzero, hab]

theorem selectedQuadratic_le (c : V → J) (K : V → V → ℝ) (hK : ∀ a b, 0 ≤ K a b)
    (x : V → ℝ) (hx : ∀ a, 0 ≤ x a) (S : Finset J) :
    selectedQuadratic c K x S ≤ withinQuadratic c K x := by
  rw [selectedQuadratic_eq]
  unfold withinQuadratic
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases h : c a = c b ∧ c a ∈ S
  · rw [ite_eq_left h, ite_eq_left h.1]
  · rw [ite_eq_right h]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hx a) (hK a b)) (hx b)
    · exact le_rfl

theorem loss_sum_eq (c : V → J) (K : V → V → ℝ) (x : V → ℝ)
    (S : Finset J) (N : ℕ) (hN : 0 < N) :
    (∑ i : Slot S N, bilinear K (vector c x S N i) (vector c x S N i)) =
      selectedQuadratic c K x S + (N : ℝ)⁻¹ * bilinear K (residual c x S) (residual c x S) := by
  rw [Fintype.sum_sum_type]
  change selectedQuadratic c K x S +
    (∑ _ : Fin N, bilinear K ((N : ℝ)⁻¹ • residual c x S) ((N : ℝ)⁻¹ • residual c x S)) = _
  congr 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp

theorem sampling_expectation (c : V → J) (K : V → V → ℝ) (hdiag : ∀ v, K v v = 0)
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (S : Finset J) (N : ℕ) (hN : 0 < N)
    (a₀ : V) (constant : ℝ) (l : V → ℝ) :
    (law (slotProbability (vector c x S N) a₀)
      (slotProbability_probability (vector c x S N) (vector_nonneg c x hx S N) a₀)).expect
      (fun ω => objective constant l K (sampledWeights (slotMass (vector c x S N)) ω)) =
      objective constant l K x - selectedQuadratic c K x S -
        (N : ℝ)⁻¹ * bilinear K (residual c x S) (residual c x S) := by
  rw [IndependentVectorSampling.expect_objective_eq (vector c x S N)
    (vector_nonneg c x hx S N) a₀ constant l K hdiag,
    sum_vector c x S N hN, loss_sum_eq c K x S N hN]
  ring

end TuranUniversality.StructuralThree.ClassRepresentativeSampling
