module

public import TuranUniversality.StructuralThree.FiniteLawConstruction
public import TuranUniversality.StructuralThree.QuadraticKernelTwins

@[expose] public section

/-! # Independent representatives on an unchanged finite carrier

Each sampling slot has its own probability vector. The output weighting adds
the masses of all slots selecting the same original vertex. Thus coincident
samples are retained rather than silently discarded. The first and second
moments are consequences of the actual finite product distribution.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteIndependentSamples

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def weight (μ : I → V → ℝ) (ω : I → V) : ℝ := ∏ i, μ i (ω i)

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem weight_nonneg (μ : I → V → ℝ) (hμ : ∀ i v, 0 ≤ μ i v)
    (ω : I → V) : 0 ≤ weight μ ω :=
  Finset.prod_nonneg fun i _ => hμ i (ω i)

omit [DecidableEq V] in
theorem sum_weight (μ : I → V → ℝ) (hμ : ∀ i, ∑ v, μ i v = 1) :
    ∑ ω : I → V, weight μ ω = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp only [hμ, Finset.prod_const_one]

def law (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i)) : FiniteLaw (I → V) :=
  FiniteLaw.ofWeights (weight μ) (weight_nonneg μ (fun i => (hμ i).1))
    (sum_weight μ (fun i => (hμ i).2))

omit [DecidableEq V] in
theorem expect_eq (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (f : (I → V) → ℝ) :
    (law μ hμ).expect f = ∑ ω, weight μ ω * f ω :=
  FiniteLaw.ofWeights_expect _ _ _ f

omit [DecidableEq V] in
theorem all_supported (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i)) :
    (law μ hμ).All (fun ω => ∀ i, 0 < μ i (ω i)) := by
  apply (FiniteLaw.ofWeights_all_pos _ _ _).imp
  intro ω hω i
  by_contra hi
  have hz : μ i (ω i) = 0 := le_antisymm (le_of_not_gt hi) ((hμ i).1 _)
  have hw : weight μ ω = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
  exact (ne_of_gt hω) hw

omit [DecidableEq V] in
theorem expect_prod (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (f : I → V → ℝ) :
    (law μ hμ).expect (fun ω => ∏ i, f i (ω i)) =
      ∏ i, ∑ v, μ i v * f i v := by
  rw [expect_eq]
  simp only [weight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i v => μ i v * f i v)).symm

omit [DecidableEq V] in
theorem expect_coordinate (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (i : I) (f : V → ℝ) :
    (law μ hμ).expect (fun ω => f (ω i)) = ∑ v, μ i v * f v := by
  have hp := expect_prod μ hμ (fun j v => if j = i then f v else 1)
  have hleft (ω : I → V) : (∏ j, if j = i then f (ω j) else 1) = f (ω i) := by
    simp only [Fintype.prod_ite_eq']
  have hright (j : I) : (∑ v, μ j v * if j = i then f v else 1) =
      if j = i then ∑ v, μ i v * f v else 1 := by
    by_cases hj : j = i
    · simp only [hj, ite_true]
    · simp only [hj, ite_false, mul_one, (hμ j).2]
  simpa only [hleft, hright, Fintype.prod_ite_eq'] using hp

omit [DecidableEq V] in
theorem expect_two (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (i j : I) (hij : i ≠ j) (f g : V → ℝ) :
    (law μ hμ).expect (fun ω => f (ω i) * g (ω j)) =
      (∑ v, μ i v * f v) * ∑ v, μ j v * g v := by
  have hp := expect_prod μ hμ
    (fun k v => (if k = i then f v else 1) * if k = j then g v else 1)
  have hl (ω : I → V) :
      (∏ k, (if k = i then f (ω k) else 1) * if k = j then g (ω k) else 1) =
        f (ω i) * g (ω j) := by
    rw [Finset.prod_mul_distrib]
    simp only [Fintype.prod_ite_eq']
  have hr (k : I) :
      (∑ v, μ k v * ((if k = i then f v else 1) * if k = j then g v else 1)) =
        (if k = i then ∑ v, μ i v * f v else 1) *
          if k = j then ∑ v, μ j v * g v else 1 := by
    by_cases hki : k = i
    · subst k
      simp only [ite_true, hij, ite_false, mul_one]
    · by_cases hkj : k = j
      · subst k
        simp only [hki, ite_false, ite_true, one_mul]
      · simp only [hki, hkj, ite_false, mul_one, (hμ k).2]
  simpa only [hl, hr, Finset.prod_mul_distrib, Fintype.prod_ite_eq'] using hp

def sampledWeights (m : I → ℝ) (ω : I → V) (v : V) : ℝ :=
  ∑ i, if ω i = v then m i else 0

def meanWeights (μ : I → V → ℝ) (m : I → ℝ) (v : V) : ℝ :=
  ∑ i, m i * μ i v

omit [DecidableEq I] [Fintype V] in
theorem sampledWeights_nonneg (m : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (ω : I → V) (v : V) : 0 ≤ sampledWeights m ω v := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hm i
  · exact le_rfl

omit [DecidableEq I] in
theorem sum_sampledWeights (m : I → ℝ) (ω : I → V) :
    (∑ v, sampledWeights m ω v) = ∑ i, m i := by
  unfold sampledWeights
  rw [Finset.sum_comm]
  simp

omit [DecidableEq I] [DecidableEq V] in
theorem sum_meanWeights (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (m : I → ℝ) : (∑ v, meanWeights μ m v) = ∑ i, m i := by
  unfold meanWeights
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun i => (hμ i).2, mul_one]

theorem expect_sampledWeights (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (m : I → ℝ) (v : V) :
    (law μ hμ).expect (fun ω => sampledWeights m ω v) = meanWeights μ m v := by
  unfold sampledWeights meanWeights
  rw [FiniteLaw.expect_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [expect_coordinate μ hμ i (fun a => if a = v then m i else 0)]
  simp [mul_comm]

theorem expect_indicator_pair (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (i j : I) (a b : V) :
    (law μ hμ).expect (fun ω =>
      (if ω i = a then (1 : ℝ) else 0) * if ω j = b then 1 else 0) =
        if i = j then (if a = b then μ i a else 0) else μ i a * μ j b := by
  by_cases hij : i = j
  · subst j
    rw [expect_coordinate μ hμ i
      (fun v => (if v = a then (1 : ℝ) else 0) * if v = b then 1 else 0)]
    by_cases hab : a = b
    · subst b
      simp
    · simp [hab, eq_comm]
  · rw [expect_two μ hμ i j hij
      (fun v => if v = a then (1 : ℝ) else 0) (fun v => if v = b then 1 else 0)]
    simp [hij]

theorem expect_pair (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (i j : I) (hij : i ≠ j) (f : V → V → ℝ) :
    (law μ hμ).expect (fun ω => f (ω i) (ω j)) =
      ∑ a, ∑ b, μ i a * μ j b * f a b := by
  have he (ω : I → V) : f (ω i) (ω j) =
      ∑ a, (if ω i = a then (1 : ℝ) else 0) * f a (ω j) := by simp
  simp_rw [he]
  rw [FiniteLaw.expect_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [expect_two μ hμ i j hij (fun v => if v = a then (1 : ℝ) else 0) (f a)]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [DecidableEq I] [Fintype V] in
theorem sampledWeights_eq_sum_single (m : I → ℝ) (ω : I → V) :
    sampledWeights m ω = ∑ i, m i • (Pi.single (ω i) (1 : ℝ) : V → ℝ) := by
  funext v
  simp only [sampledWeights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hv : ω i = v
  · subst v
    simp
  · simp [hv, Ne.symm hv]

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem meanWeights_eq_sum (μ : I → V → ℝ) (m : I → ℝ) :
    meanWeights μ m = ∑ i, m i • μ i := by
  funext v
  simp [meanWeights]

omit [DecidableEq I] in
theorem bilinear_sampled (K : V → V → ℝ) (m : I → ℝ) (ω : I → V) :
    QuadraticKernelTwins.bilinear K (sampledWeights m ω) (sampledWeights m ω) =
      ∑ i, ∑ j, m i * m j * ((1 / 2 : ℝ) * K (ω i) (ω j)) := by
  rw [sampledWeights_eq_sum_single]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, QuadraticKernelTwins.bilinear_single, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq I] in
theorem bilinear_mean (K : V → V → ℝ) (μ : I → V → ℝ) (m : I → ℝ) :
    QuadraticKernelTwins.bilinear K (meanWeights μ m) (meanWeights μ m) =
      ∑ i, ∑ j, m i * m j * QuadraticKernelTwins.bilinear K (μ i) (μ j) := by
  rw [meanWeights_eq_sum]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end TuranUniversality.StructuralThree.FiniteIndependentSamples
