module

public import TuranUniversality.StructuralThree.ClassSamplingPairBounds

@[expose] public section

/-! # Coverage probability for class representative sampling

Let all selected classes have mass at least `τ`, all unselected classes
mass at most `τ`, and let the total residual mass be `b > 0`. Sampling one
representative of every selected class and `N` independent residual points
has uncovered-support probability at most

`D / τ² + 2 N D / (τ b) + N² (D + τ b) / b²`,

where `D` counts actual nonadjacent pairs in different original classes.
No assumption is made about the number or masses of individual vertices.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassSamplingCoverage

open scoped BigOperators Classical
open FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ClassSamplingPairBounds IndependentSampleCoverage

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w
variable {V : Type u} [Fintype V] [DecidableEq V] {J : Type v} [DecidableEq J]

omit [DecidableEq J] in
theorem normalize_smul (f : V → ℝ) (a : ℝ) (ha : a ≠ 0) (a₀ : V) :
    IndependentVectorSampling.normalize (a • f) a₀ = IndependentVectorSampling.normalize f a₀ := by
  have hm : mass (a • f) = a * mass f := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  funext v
  by_cases hf : mass f = 0
  · simp only [IndependentVectorSampling.normalize,hm,hf,mul_zero,ite_true]
  · simp only [IndependentVectorSampling.normalize,hm,ite_eq_right hf,
      ite_eq_right (mul_ne_zero ha hf),Pi.smul_apply,smul_eq_mul]
    field_simp

theorem slotProbability_eq (c : V → J) (x : V → ℝ) (S : Finset J)
    (N : ℕ) (hN : 0 < N) (a₀ : V) :
    slotProbability (vector c x S N) a₀ =
      Sum.elim (heavy c x S a₀) (fun _ : Fin N => light c x S a₀) := by
  funext i
  cases i with
  | inl j => rfl
  | inr k =>
    change IndependentVectorSampling.normalize ((N : ℝ)⁻¹ • residual c x S) a₀ =
      IndependentVectorSampling.normalize (residual c x S) a₀
    exact normalize_smul _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))) a₀

omit [DecidableEq V] [DecidableEq J] in
theorem mixed_budget_le {I : Type w} [Fintype I] [DecidableEq I]
    (A : V → V → Prop) (h : I → V → ℝ) (r : V → ℝ)
    (hh : ∀ i v,0 ≤ h i v) (hr : ∀ v,0 ≤ r v)
    (N : ℕ) (m : I ⊕ Fin N → ℝ) :
    pairBudget A (Sum.elim h (fun _ : Fin N => r)) m ≤
      (∑ i,∑ j,if i = j then 0 else pair (badKernel A) (h i) (h j)) +
        N * (∑ i,pair (badKernel A) (h i) r) +
        N * (∑ i,pair (badKernel A) r (h i)) +
        (N : ℝ)^2 * pair (badKernel A) r r := by
  let μ := Sum.elim h (fun _ : Fin N => r)
  let B : (I ⊕ Fin N) → (I ⊕ Fin N) → ℝ := fun i j =>
    match i,j with
    | .inl a,.inl b => if a = b then 0 else pair (badKernel A) (h a) (h b)
    | .inl a,.inr _ => pair (badKernel A) (h a) r
    | .inr _,.inl b => pair (badKernel A) r (h b)
    | .inr _,.inr _ => pair (badKernel A) r r
  have hμ (i : I ⊕ Fin N) (v : V) : 0 ≤ μ i v := by
    cases i with
    | inl i => exact hh i v
    | inr _ => exact hr v
  have hdrop (i j : I ⊕ Fin N) :
      (if 0 < m i ∧ 0 < m j ∧ i ≠ j then pair (badKernel A) (μ i) (μ j) else 0) ≤
        pair (badKernel A) (μ i) (μ j) := by
    split_ifs
    · exact le_rfl
    · exact pair_nonneg _ (badKernel_nonneg A) _ _ (hμ i) (hμ j)
  have hterm (i j : I ⊕ Fin N) :
      (if 0 < m i ∧ 0 < m j ∧ i ≠ j then pair (badKernel A) (μ i) (μ j) else 0) ≤ B i j := by
    cases i with
    | inl a =>
      cases j with
      | inl b =>
        by_cases hab : a = b
        · subst b
          simp only [B,ne_eq,not_true_eq_false,and_false,ite_false,ite_true,le_refl]
        · simpa only [B,μ,Sum.elim_inl,ite_eq_right hab] using hdrop (.inl a) (.inl b)
      | inr b => exact hdrop (.inl a) (.inr b)
    | inr a =>
      cases j with
      | inl b => exact hdrop (.inr a) (.inl b)
      | inr b => exact hdrop (.inr a) (.inr b)
  calc
    _ ≤ ∑ i,∑ j,B i j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by
      simp only [Fintype.sum_sum_type,B,Finset.sum_add_distrib,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
      ring

/-- The actual pair budget of the normalized class-vector sampler. -/
theorem pairBudget_le (c : V → J) (A : V → V → Prop) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (N : ℕ) (hN : 0 < N) (a₀ : V) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j))
    (hlight : ∀ j,j ∉ S → mass (cell c x j) ≤ τ)
    (hb : 0 < mass (residual c x S)) :
    pairBudget A (slotProbability (vector c x S N) a₀) (slotMass (vector c x S N)) ≤
      crossMass c A x / τ^2 + 2*N*crossMass c A x / (τ*mass (residual c x S)) +
        (N : ℝ)^2 * (crossMass c A x + τ*mass (residual c x S)) / mass (residual c x S)^2 := by
  rw [slotProbability_eq c x S N hN a₀]
  have h := mixed_budget_le A (heavy c x S a₀) (light c x S a₀)
    (heavy_nonneg c x hx S a₀) (light_nonneg c x hx S a₀) N (slotMass (vector c x S N))
  have hh := heavy_pairs_le c A x hx S a₀ τ hτ hheavy
  have hhl := mul_le_mul_of_nonneg_left (heavy_light_le c A x hx S a₀ τ hτ hheavy hb)
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hlh := mul_le_mul_of_nonneg_left (light_heavy_le c A x hx S a₀ τ hτ hheavy hb)
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hll := mul_le_mul_of_nonneg_left (light_pair_le c A x hx S a₀ τ hlight hb) (sq_nonneg (N : ℝ))
  calc
    _ ≤ _ := h
    _ ≤ crossMass c A x / τ^2 + N*(crossMass c A x / (τ*mass (residual c x S))) +
        N*(crossMass c A x / (τ*mass (residual c x S))) +
        (N : ℝ)^2 * ((crossMass c A x + τ*mass (residual c x S)) / mass (residual c x S)^2) := by
      linarith
    _ = _ := by ring

/-- The coverage-failure probability for the genuine independent sampler. -/
theorem expected_failure_le (c : V → J) (A : V → V → Prop) (x : V → ℝ) (hx : ∀ v,0 ≤ x v)
    (S : Finset J) (N : ℕ) (hN : 0 < N) (a₀ : V) (τ : ℝ) (hτ : 0 < τ)
    (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j))
    (hlight : ∀ j,j ∉ S → mass (cell c x j) ≤ τ)
    (hb : 0 < mass (residual c x S)) :
    (law (slotProbability (vector c x S N) a₀)
      (slotProbability_probability (vector c x S N) (vector_nonneg c x hx S N) a₀)).expect
      (IndependentSampleCoverage.failure A (slotMass (vector c x S N))) ≤
      crossMass c A x / τ^2 + 2*N*crossMass c A x / (τ*mass (residual c x S)) +
        (N : ℝ)^2 * (crossMass c A x + τ*mass (residual c x S)) / mass (residual c x S)^2 :=
  (IndependentSampleCoverage.expected_failure_le A _ _ _).trans
    (pairBudget_le c A x hx S N hN a₀ τ hτ hheavy hlight hb)

omit [DecidableEq V] [DecidableEq J] in
theorem mixed_budget_zero_right {I : Type w} [Fintype I] [DecidableEq I]
    (A : V → V → Prop) (h : I → V → ℝ) (r : V → ℝ)
    (N : ℕ) (m : I ⊕ Fin N → ℝ)
    (hl : ∀ i,0 < m (.inl i)) (hr : ∀ j,m (.inr j) = 0) :
    pairBudget A (Sum.elim h (fun _ : Fin N => r)) m =
      ∑ i,∑ j,if i = j then 0 else pair (badKernel A) (h i) (h j) := by
  unfold pairBudget
  simp only [Fintype.sum_sum_type,hr,lt_self_iff_false,hl,true_and,false_and,
    and_false,ite_false,Finset.sum_const_zero,add_zero,Sum.elim_inl]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij,pair,badKernel]

/-- The zero-residual branch has no collision or mixed-pair term. -/
theorem pairBudget_zero_residual_le (c : V → J) (A : V → V → Prop) (x : V → ℝ)
    (hx : ∀ v,0 ≤ x v) (S : Finset J) (N : ℕ) (hN : 0 < N) (a₀ : V)
    (τ : ℝ) (hτ : 0 < τ) (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j))
    (hb : mass (residual c x S) = 0) :
    pairBudget A (slotProbability (vector c x S N) a₀) (slotMass (vector c x S N)) ≤
      crossMass c A x / τ^2 := by
  have hl (j : ↥S) : 0 < slotMass (vector c x S N) (.inl j) :=
    hτ.trans_le (hheavy j.val j.property)
  have hr (j : Fin N) : slotMass (vector c x S N) (.inr j) = 0 := by
    change mass ((N : ℝ)⁻¹ • residual c x S) = 0
    simp only [mass,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    change (N : ℝ)⁻¹ * mass (residual c x S) = 0
    rw [hb,mul_zero]
  rw [slotProbability_eq c x S N hN a₀,mixed_budget_zero_right A _ _ N _ hl hr]
  exact heavy_pairs_le c A x hx S a₀ τ hτ hheavy

theorem expected_failure_zero_residual_le (c : V → J) (A : V → V → Prop) (x : V → ℝ)
    (hx : ∀ v,0 ≤ x v) (S : Finset J) (N : ℕ) (hN : 0 < N) (a₀ : V)
    (τ : ℝ) (hτ : 0 < τ) (hheavy : ∀ j ∈ S,τ ≤ mass (cell c x j))
    (hb : mass (residual c x S) = 0) :
    (law (slotProbability (vector c x S N) a₀)
      (slotProbability_probability (vector c x S N) (vector_nonneg c x hx S N) a₀)).expect
      (IndependentSampleCoverage.failure A (slotMass (vector c x S N))) ≤ crossMass c A x / τ^2 :=
  (IndependentSampleCoverage.expected_failure_le A _ _ _).trans
    (pairBudget_zero_residual_le c A x hx S N hN a₀ τ hτ hheavy hb)

end TuranUniversality.StructuralThree.ClassSamplingCoverage
