module

public import TuranUniversality.Density.WeightedCollisions

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # Homomorphism coordinates under changes of probability weights

The L1 distance between independent sampling laws is at most the number
of samples times the L1 distance between their vertex weightings. The
bound is independent of the size of the finite host and applies to every
test graph, including those with isolated vertices.

The proof uses the common subweight `min x y`. Its product law lies below
both sampling laws, and its missing mass bounds their L1 difference.
-/

open scoped BigOperators

namespace TuranUniversality.Density

private theorem one_sub_pow_le_card_mul (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (n : ℕ) : 1 - c ^ n ≤ (n : ℝ) * (1 - c) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1
      have hh := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hc1)
      rw [pow_succ, Nat.cast_succ]
      nlinarith

variable {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V]

/-- Tensoring a finite probability weighting at each sampled position
increases L1 distance by at most the number of positions. -/
theorem productWeight_l1_le (x y : V → ℝ)
    (hx : ProbabilityWeights x) (hy : ProbabilityWeights y) :
    (∑ f : A → V, |productWeight x f - productWeight y f|) ≤
      (Fintype.card A : ℝ) * ∑ v, |x v - y v| := by
  classical
  let z : V → ℝ := fun v => min (x v) (y v)
  let c : ℝ := ∑ v, z v
  have hz : ∀ v, 0 ≤ z v := fun v => le_min (hx.1 v) (hy.1 v)
  have hc0 : 0 ≤ c := Finset.sum_nonneg (fun v _ => hz v)
  have hc1 : c ≤ 1 := by
    calc
      c ≤ ∑ v, x v := Finset.sum_le_sum (fun v _ => min_le_left _ _)
      _ = 1 := hx.2
  have hl1 : (∑ v, |x v - y v|) = 2 * (1 - c) := by
    calc
      (∑ v, |x v - y v|) = ∑ v, (x v + y v - 2 * z v) := by
        apply Finset.sum_congr rfl
        intro v _
        rcases le_total (x v) (y v) with h | h
        · simp only [z, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
          ring
        · simp only [z, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
          ring
      _ = 2 * (1 - c) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2]
        dsimp only [c]
        ring
  have hzx (f : A → V) : productWeight z f ≤ productWeight x f :=
    Finset.prod_le_prod₀ (fun a _ => hz (f a)) (fun a _ => min_le_left _ _)
  have hzy (f : A → V) : productWeight z f ≤ productWeight y f :=
    Finset.prod_le_prod₀ (fun a _ => hz (f a)) (fun a _ => min_le_right _ _)
  have hdiff (f : A → V) : |productWeight x f - productWeight y f| ≤
      productWeight x f + productWeight y f - 2 * productWeight z f := by
    have h1 := hzx f
    have h2 := hzy f
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ ∑ f : A → V,
        (productWeight x f + productWeight y f - 2 * productWeight z f) :=
      Finset.sum_le_sum (fun f _ => hdiff f)
    _ = 2 * (1 - c ^ Fintype.card A) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_productWeight x hx.2, sum_productWeight y hy.2, sum_productWeight_mass z]
      dsimp only [c]
      ring
    _ ≤ 2 * ((Fintype.card A : ℝ) * (1 - c)) :=
      mul_le_mul_of_nonneg_left (one_sub_pow_le_card_mul c hc0 hc1 _) (by norm_num)
    _ = (Fintype.card A : ℝ) * ∑ v, |x v - y v| := by rw [hl1]; ring

/-- Every bounded test of an independent finite sample satisfies the
same weight-distance bound. -/
theorem weightedMean_weights_abs_sub_le (x y : V → ℝ)
    (hx : ProbabilityWeights x) (hy : ProbabilityWeights y)
    (F : (A → V) → ℝ) (hF : ∀ f, |F f| ≤ 1) :
    |weightedMean x F - weightedMean y F| ≤
      (Fintype.card A : ℝ) * ∑ v, |x v - y v| := by
  have heq : weightedMean x F - weightedMean y F =
      ∑ f : A → V, (productWeight x f - productWeight y f) * F f := by
    simp only [weightedMean, ← Finset.sum_sub_distrib, sub_mul]
  rw [heq]
  calc
    _ ≤ ∑ f : A → V, |(productWeight x f - productWeight y f) * F f| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f : A → V, |productWeight x f - productWeight y f| := by
      apply Finset.sum_le_sum
      intro f _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hF f)
    _ ≤ _ := productWeight_l1_le x y hx hy

end TuranUniversality.Density

namespace TuranUniversality.RGraph

open Density

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {r : ℕ}

/-- Changing the probability weighting of a fixed actual hypergraph
changes every homomorphism coordinate by a host-independent L1 bound. -/
theorem weightedHomDensity_weights_abs_sub_le (F : RGraph U r) (G : RGraph V r)
    (x y : V → ℝ) (hx : ProbabilityWeights x) (hy : ProbabilityWeights y) :
    |F.weightedHomDensity G x - F.weightedHomDensity G y| ≤
      (Fintype.card U : ℝ) * ∑ v, |x v - y v| := by
  apply weightedMean_weights_abs_sub_le x y hx hy (F.homIndicator G)
  intro f
  rw [abs_of_nonneg (F.homIndicator_nonneg G f)]
  exact F.homIndicator_le_one G f

end TuranUniversality.RGraph
