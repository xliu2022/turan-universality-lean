module

public import TuranUniversality.StructuralThree.ClassRepresentativeSampling
public import TuranUniversality.Density.WeightedHomWeightDistance

@[expose] public section

/-! # Dimension-independent changes of weighted pair sums

For a kernel in `[0,1]` and two nonnegative weight vectors of mass at
most one, a half-quadratic sum changes by at most the L1 weight distance.
The corresponding three-graph polynomial changes by at most half that
distance, with the exact factorial normalization retained.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.WeightedPairPerturbation

open scoped BigOperators Classical
open ClassRepresentativeSampling IndependentVectorSampling

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {V : Type u} [Fintype V]

omit [Fintype V] in
theorem pair_term_le (K : V → V → ℝ) (hK₀ : ∀ a b, 0 ≤ K a b) (hK₁ : ∀ a b, K a b ≤ 1)
    (x y : V → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) (a b : V) :
    y a * K a b * y b ≤ x a * K a b * x b + |y a - x a| * y b + x a * |y b - x b| := by
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (y a - x a)) (mul_nonneg (hK₀ a b) (hy b))
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (y b - x b)) (mul_nonneg (hx a) (hK₀ a b))
  have h₃ := mul_le_mul_of_nonneg_left (hK₁ a b) (mul_nonneg (abs_nonneg (y a - x a)) (hy b))
  have h₄ := mul_le_mul_of_nonneg_left (hK₁ a b) (mul_nonneg (hx a) (abs_nonneg (y b - x b)))
  nlinarith

theorem pair_sum_le (K : V → V → ℝ) (hK₀ : ∀ a b, 0 ≤ K a b) (hK₁ : ∀ a b, K a b ≤ 1)
    (x y : V → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (hmx : (∑ a, x a) ≤ 1) (hmy : (∑ a, y a) ≤ 1) :
    (∑ a, ∑ b, y a * K a b * y b) ≤
      (∑ a, ∑ b, x a * K a b * x b) + 2 * ∑ a, |y a - x a| := by
  have hsum : (∑ a, ∑ b, y a * K a b * y b) ≤
      (∑ a, ∑ b, x a * K a b * x b) +
        (∑ a, |y a - x a|) * (∑ b, y b) + (∑ a, x a) * (∑ b, |y b - x b|) := by
    calc
      _ ≤ ∑ a, ∑ b, (x a * K a b * x b + |y a - x a| * y b + x a * |y b - x b|) :=
        Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => pair_term_le K hK₀ hK₁ x y hx hy a b))
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hd : 0 ≤ ∑ a, |y a - x a| := Finset.sum_nonneg (fun a _ => abs_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left hmy hd
  have h₂ := mul_le_mul_of_nonneg_right hmx hd
  nlinarith

theorem half_pair_sum_le (K : V → V → ℝ) (hK₀ : ∀ a b, 0 ≤ K a b) (hK₁ : ∀ a b, K a b ≤ 1)
    (x y : V → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (hmx : (∑ a, x a) ≤ 1) (hmy : (∑ a, y a) ≤ 1) :
    (1 / 2 : ℝ) * (∑ a, ∑ b, y a * K a b * y b) ≤
      (1 / 2 : ℝ) * (∑ a, ∑ b, x a * K a b * x b) + ∑ a, |y a - x a| := by
  have h := pair_sum_le K hK₀ hK₁ x y hx hy hmx hmy
  linarith

variable [DecidableEq V] {J : Type v} [DecidableEq J]

omit [DecidableEq V] in
theorem within_le (c : V → J) (K : V → V → ℝ)
    (hK₀ : ∀ a b, 0 ≤ K a b) (hK₁ : ∀ a b, K a b ≤ 1)
    (x y : V → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (hmx : (∑ a, x a) ≤ 1) (hmy : (∑ a, y a) ≤ 1) :
    withinQuadratic c K y ≤ withinQuadratic c K x + ∑ a, |y a - x a| := by
  let K' := fun a b => if c a = c b then K a b else 0
  have h₀ (a b : V) : 0 ≤ K' a b := by dsimp only [K']; split_ifs; exact hK₀ a b; rfl
  have h₁ (a b : V) : K' a b ≤ 1 := by dsimp only [K']; split_ifs; exact hK₁ a b; norm_num
  have h := half_pair_sum_le K' h₀ h₁ x y hx hy hmx hmy
  have he (z : V → ℝ) :
      (1 / 2 : ℝ) * (∑ a, ∑ b, z a * K' a b * z b) = withinQuadratic c K z := by
    unfold withinQuadratic
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : c a = c b <;> simp only [K', hab, ite_true, ite_false, mul_zero, zero_mul]
  simpa only [he] using h

omit [DecidableEq V] in
theorem cell_mass_le (c : V → J) (x y : V → ℝ) (j : J) :
    mass (cell c y j) ≤ mass (cell c x j) + ∑ a, |y a - x a| := by
  calc
    _ ≤ ∑ a, (cell c x j a + |y a - x a|) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : c a = j
      · simp only [cell, ite_eq_left ha]
        have h := le_abs_self (y a - x a)
        linarith
      · simp only [cell, ite_eq_right ha, zero_add]
        exact abs_nonneg _
    _ = _ := Finset.sum_add_distrib

variable {Roots : Type w} [Fintype Roots]

omit [DecidableEq V] in
theorem data_mass_le_one (x : Roots ⊕ V → ℝ) (hx : ProbabilityWeights x) :
    (∑ a : V, x (.inr a)) ≤ 1 := by
  have h := hx.2
  rw [Fintype.sum_sum_type] at h
  have hr : 0 ≤ ∑ r : Roots, x (.inl r) := Finset.sum_nonneg (fun r _ => hx.1 (.inl r))
  linarith

omit [DecidableEq V] in
theorem data_l1_le (x y : Roots ⊕ V → ℝ) :
    (∑ a : V, |y (.inr a) - x (.inr a)|) ≤ ∑ v, |y v - x v| := by
  rw [Fintype.sum_sum_type]
  have hr : 0 ≤ ∑ r : Roots, |y (.inl r) - x (.inl r)| := Finset.sum_nonneg (fun r _ => abs_nonneg _)
  linarith

end TuranUniversality.StructuralThree.WeightedPairPerturbation

namespace TuranUniversality.RGraph

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- At probability weights, the actual three-graph edge polynomial is
one-half Lipschitz in the L1 weight distance. -/
theorem edgePolynomial_weight_change_le (G : RGraph V 3) (x y : V → ℝ)
    (hx : ProbabilityWeights x) (hy : ProbabilityWeights y) :
    |G.edgePolynomial y - G.edgePolynomial x| ≤ (∑ v, |y v - x v|) / 2 := by
  have h := (RGraph.oneEdge 3).weightedHomDensity_weights_abs_sub_le G y x hy hx
  rw [RGraph.weightedHomDensity_oneEdge, RGraph.weightedHomDensity_oneEdge] at h
  norm_num only [Fintype.card_fin, Nat.factorial, Nat.cast_ofNat] at h
  have he : |6 * G.edgePolynomial y - 6 * G.edgePolynomial x| =
      6 * |G.edgePolynomial y - G.edgePolynomial x| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [he] at h
  linarith

end TuranUniversality.RGraph
