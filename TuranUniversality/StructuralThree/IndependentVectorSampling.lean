module

public import TuranUniversality.StructuralThree.IndependentQuadraticMoments

@[expose] public section

/-! # Sampling the masses of nonnegative component vectors

Zero components use a point probability vector but have zero assigned mass.
This convention gives exact formulas without assuming that residual or class
masses are positive.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.IndependentVectorSampling

open scoped BigOperators Classical
open FiniteIndependentSamples IndependentQuadraticMoments QuadraticKernelTwins

set_option backward.isDefEq.respectTransparency false

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def mass (x : V → ℝ) : ℝ := ∑ v, x v

def normalize (x : V → ℝ) (a₀ : V) (v : V) : ℝ :=
  if mass x = 0 then (if v = a₀ then 1 else 0) else x v / mass x

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem mass_nonneg (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) : 0 ≤ mass x :=
  Finset.sum_nonneg fun v _ => hx v

omit [Fintype I] [DecidableEq I] in
theorem normalize_probability (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (a₀ : V) :
    ProbabilityWeights (normalize x a₀) := by
  by_cases hm : mass x = 0
  · constructor
    · intro v
      simp only [normalize, hm, ite_true]
      split_ifs <;> norm_num
    · simp [normalize, hm]
  · constructor
    · intro v
      simp only [normalize, hm, ite_false]
      exact div_nonneg (hx v) (mass_nonneg x hx)
    · simp only [normalize, hm, ite_false, ← Finset.sum_div]
      exact div_self hm

omit [Fintype I] [DecidableEq I] in
theorem mass_mul_normalize (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (a₀ v : V) :
    mass x * normalize x a₀ v = x v := by
  by_cases hm : mass x = 0
  · have hz : x v = 0 := by
      have h := Finset.single_le_sum (fun v (_ : v ∈ Finset.univ) => hx v) (Finset.mem_univ v)
      change x v ≤ mass x at h
      rw [hm] at h
      exact le_antisymm h (hx v)
    simp [hm, hz]
  · simp only [normalize, hm, ite_false]
    field_simp

omit [Fintype I] [DecidableEq I] in
theorem smul_normalize (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (a₀ : V) :
    mass x • normalize x a₀ = x := by
  funext v
  exact mass_mul_normalize x hx a₀ v

def slotMass (ξ : I → V → ℝ) (i : I) : ℝ := mass (ξ i)

def slotProbability (ξ : I → V → ℝ) (a₀ : V) (i : I) : V → ℝ := normalize (ξ i) a₀

omit [Fintype I] [DecidableEq I] in
theorem slotProbability_probability (ξ : I → V → ℝ) (hξ : ∀ i v, 0 ≤ ξ i v)
    (a₀ : V) (i : I) : ProbabilityWeights (slotProbability ξ a₀ i) :=
  normalize_probability (ξ i) (hξ i) a₀

omit [DecidableEq I] in
theorem mean_eq (ξ : I → V → ℝ) (hξ : ∀ i v, 0 ≤ ξ i v) (a₀ : V) :
    meanWeights (slotProbability ξ a₀) (slotMass ξ) = ∑ i, ξ i := by
  funext v
  simp only [meanWeights, slotProbability, slotMass, mass_mul_normalize _ (hξ _),
    Finset.sum_apply]

omit [DecidableEq I] in
theorem loss_eq (K : V → V → ℝ) (ξ : I → V → ℝ) (hξ : ∀ i v, 0 ≤ ξ i v) (a₀ : V) :
    collisionLoss K (slotProbability ξ a₀) (slotMass ξ) = ∑ i, bilinear K (ξ i) (ξ i) := by
  apply Finset.sum_congr rfl
  intro i _
  change mass (ξ i)^2 * bilinear K (normalize (ξ i) a₀) (normalize (ξ i) a₀) = _
  rw [← smul_normalize (ξ i) (hξ i) a₀]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [smul_normalize (ξ i) (hξ i) a₀]
  ring

theorem expect_objective_eq (ξ : I → V → ℝ) (hξ : ∀ i v, 0 ≤ ξ i v) (a₀ : V)
    (c : ℝ) (l : V → ℝ) (K : V → V → ℝ) (hdiag : ∀ v, K v v = 0) :
    (law (slotProbability ξ a₀) (slotProbability_probability ξ hξ a₀)).expect
      (fun ω => objective c l K (sampledWeights (slotMass ξ) ω)) =
        objective c l K (∑ i, ξ i) - ∑ i, bilinear K (ξ i) (ξ i) := by
  rw [expect_objective _ _ _ _ _ hdiag, mean_eq ξ hξ a₀, loss_eq K ξ hξ a₀]

end TuranUniversality.StructuralThree.IndependentVectorSampling
