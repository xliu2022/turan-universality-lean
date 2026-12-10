module

public import TuranUniversality.StructuralThree.ClassSamplingBounds
public import TuranUniversality.StructuralThree.ActualOuterObjective
public import TuranUniversality.StructuralThree.ActualClusterErrors
public import TuranUniversality.Density.EditDistance

@[expose] public section

/-! # Transferring the edit of a fixed outer template through actual class sampling

The comparison graph is fixed before sampling. Its original weighted edit
is bounded by the expectation of its sampled edit and the two literal
within-class shadow masses. The residual term is explicit and uniform in
the number of original vertices.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassSamplingOuterEdit

open scoped BigOperators Classical symmDiff
open FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ActualShadowKernel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {Roots Data Label : Type*} [Fintype Roots] [DecidableEq Roots]
  [Fintype Data] [DecidableEq Data] [DecidableEq Label]

omit [Fintype Roots] [Fintype Data] [DecidableEq Label] in
theorem isOuter_symmDifference (G T : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (hT : RootShadow.IsOuter T) :
    RootShadow.IsOuter (G.edgeSymmDifference T) := by
  intro e he
  change e ∈ G.edges ∆ T.edges at he
  rcases Finset.mem_symmDiff.mp he with h | h
  · exact hG e h.1
  · exact hT e h.1

omit [Fintype Data] [DecidableEq Label] in
theorem kernel_symmDifference_le (G T : RGraph (Roots ⊕ Data) 3)
    (z : Roots → ℝ) (hz : ∀ r, 0 ≤ z r) (a b : Data) :
    kernel (G.edgeSymmDifference T) z a b ≤ kernel G z a b + kernel T z a b := by
  unfold kernel
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  simp only [RGraph.edgeSymmDifference,Finset.mem_symmDiff]
  by_cases hg : {Sum.inl r,Sum.inr a,Sum.inr b} ∈ G.edges <;>
    by_cases ht : {Sum.inl r,Sum.inr a,Sum.inr b} ∈ T.edges <;>
    simp only [hg,ht,not_true_eq_false,not_false_eq_true,and_true,and_false,
      or_true,or_false,ite_true,ite_false] <;> linarith [hz r]

omit [Fintype Roots] [DecidableEq Roots] [DecidableEq Data] in
theorem within_le_add (c : Data → Label) (K L M : Data → Data → ℝ)
    (hK : ∀ a b, K a b ≤ L a b + M a b) (x : Data → ℝ) (hx : ∀ a,0 ≤ x a) :
    withinQuadratic c K x ≤ withinQuadratic c L x + withinQuadratic c M x := by
  unfold withinQuadratic
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  by_cases hab : c a = c b
  · simp only [ite_eq_left hab]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hK a b) (hx a)) (hx b)
    nlinarith
  · simp only [ite_eq_right hab,add_zero,le_refl]

omit [DecidableEq Label] [DecidableEq Roots] [DecidableEq Data] in
theorem data_mass_le_one (z : Roots → ℝ) (x : Data → ℝ)
    (hp : ProbabilityWeights (Sum.elim z x)) : (∑ a,x a) ≤ 1 := by
  have hsum : (∑ r,z r) + (∑ a,x a) = 1 := by
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hp.2
  have hroot : 0 ≤ ∑ r,z r := Finset.sum_nonneg fun r _ => hp.1 (.inl r)
  linarith

theorem original_edit_le_expect (G T : RGraph (Roots ⊕ Data) 3)
    (hG : RootShadow.IsOuter G) (hT : RootShadow.IsOuter T)
    (z : Roots → ℝ) (x : Data → ℝ) (hp : ProbabilityWeights (Sum.elim z x))
    (c : Data → Label) (S : Finset Label) (N : ℕ) (hN : 0 < N) (a₀ : Data) :
    (G.edgeSymmDifference T).edgePolynomial (Sum.elim z x) ≤
      (law (slotProbability (vector c x S N) a₀)
        (slotProbability_probability (vector c x S N)
          (vector_nonneg c x (fun a => hp.1 (.inr a)) S N) a₀)).expect
        (fun ω => (G.edgeSymmDifference T).edgePolynomial
          (Sum.elim z (sampledWeights (slotMass (vector c x S N)) ω))) +
      withinQuadratic c (kernel G z) x + withinQuadratic c (kernel T z) x + (1/2 : ℝ)/N := by
  let D := G.edgeSymmDifference T
  have hD : RootShadow.IsOuter D := isOuter_symmDifference G T hG hT
  have hx := fun a => hp.1 (.inr a)
  have hz := fun r => hp.1 (.inl r)
  have h := ClassSamplingBounds.expect_ge c (kernel D z) (kernel_diag D z)
    (kernel_nonneg D z hz) (ActualClusterErrors.kernel_le_one_probability D z x hp)
    x hx (data_mass_le_one z x hp) S N hN a₀ (constant D z) (linear D z)
  simp_rw [← ActualOuterObjective.edgePolynomial_eq D hD z] at h
  have hw := within_le_add c (kernel D z) (kernel G z) (kernel T z)
    (kernel_symmDifference_le G T z hz) x hx
  change D.edgePolynomial (Sum.elim z x) ≤ _
  linarith

end TuranUniversality.StructuralThree.ClassSamplingOuterEdit
