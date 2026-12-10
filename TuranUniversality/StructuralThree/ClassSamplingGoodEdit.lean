module

public import TuranUniversality.StructuralThree.ClassKernelLoss
public import TuranUniversality.StructuralThree.ClassSamplingSupport
public import TuranUniversality.StructuralThree.FiniteGoodEvents
public import TuranUniversality.Density.NearMaxLinks

@[expose] public section

/-! # Original fixed-template edits from good independent samples

A template is fixed before sampling.  A high-probability good event and
a high-probability common finite-array value bound its sampled edit in
expectation.  The original edit then costs only that expectation, the
original within-class kernel loss, the template's small-class collision
loss, and the explicit residual sampling term.  No conditional law or
independence premise on a good event is used.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.ClassSamplingGoodEdit

open scoped BigOperators Classical
open FiniteIndependentSamples IndependentVectorSampling ClassRepresentativeSampling
  ActualShadowKernel FiniteCoupling

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w t

/-- The expectation estimate only uses the original finite law and a
fixed reference value of the observable. -/
theorem expect_le_of_reference {Ω : Type u} {Value : Type v}
    (μ : FiniteLaw Ω) (P : Ω → Prop) (value : Ω → Value) (reference : Value)
    (f : Ω → ℝ) (B a C ε : ℝ) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hupper : μ.All (fun ω => f ω ≤ B))
    (hgood : μ.All (fun ω => P ω → value ω = reference → f ω ≤ a))
    (hfailure : failure μ P ≤ ε) (hmismatch : mismatch μ value reference ≤ C * ε) :
    μ.expect f ≤ a + B * (C + 1) * ε := by
  have hbad := FiniteGoodEvents.failure_and_le μ P (fun ω => value ω = reference)
  change failure μ (fun ω => P ω ∧ value ω = reference) ≤
    failure μ P + mismatch μ value reference at hbad
  have hsmall : failure μ (fun ω => P ω ∧ value ω = reference) ≤ (C + 1) * ε := by
    nlinarith
  have h := FiniteGoodEvents.expect_le_of_good μ (fun ω => P ω ∧ value ω = reference)
    f B a ha hupper (hgood.imp (fun ω hh hω => hh hω.1 hω.2))
  have hm := mul_le_mul_of_nonneg_left hsmall hB
  nlinarith

variable {Roots : Type u} {Data : Type v} {Label : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data] [DecidableEq Label]
  (G T : RGraph (Roots ⊕ Data) 3)
  (z : Roots → ℝ) (x : Data → ℝ) (hp : ProbabilityWeights (Sum.elim z x))
  (c : Data → Label) (S : Finset Label) (N : ℕ) (a₀ : Data)

local notation "μ" => law (slotProbability (vector c x S N) a₀)
  (slotProbability_probability (vector c x S N)
    (vector_nonneg c x (fun a => And.left hp (Sum.inr a)) S N) a₀)

local notation "w" => (fun ω => Sum.elim z (sampledWeights (slotMass (vector c x S N)) ω))

omit [DecidableEq Roots] in
include hp in
theorem sampled_probability (hN : 0 < N) (ω : Slot S N → Data) : ProbabilityWeights (w ω) := by
  constructor
  · intro v
    cases v with
    | inl r => exact hp.1 (.inl r)
    | inr a =>
      exact sampledWeights_nonneg _
        (fun i => IndependentVectorSampling.mass_nonneg _
          (vector_nonneg c x (fun b => hp.1 (.inr b)) S N i)) ω a
  · rw [Fintype.sum_sum_type]
    change (∑ r, z r) + (∑ a, sampledWeights (slotMass (vector c x S N)) ω a) = 1
    rw [ClassSamplingSupport.sampled_mass c x S N hN ω]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hp.2

include hp in
theorem sampled_edit_le_one (hN : 0 < N) (ω : Slot S N → Data) :
    (G.edgeSymmDifference T).edgePolynomial (w ω) ≤ 1 :=
  (G.edgeSymmDifference T).edgePolynomial_le_one _ (sampled_probability z x hp c S N hN ω)

theorem expected_edit_le {Value : Type t} (hN : 0 < N)
    (P : (Slot S N → Data) → Prop) (value : (Slot S N → Data) → Value) (reference : Value)
    (a C ε : ℝ) (ha : 0 ≤ a)
    (hfailure : failure μ P ≤ ε) (hmismatch : mismatch μ value reference ≤ C * ε)
    (hgood : (μ).All (fun ω => P ω → value ω = reference →
      (G.edgeSymmDifference T).edgePolynomial (w ω) ≤ 2 * a)) :
    (μ).expect (fun ω => (G.edgeSymmDifference T).edgePolynomial (w ω)) ≤ 2 * a + (C + 1) * ε := by
  have h := expect_le_of_reference μ P value reference
    (fun ω => (G.edgeSymmDifference T).edgePolynomial (w ω)) 1 (2 * a) C ε
    (by norm_num) (mul_nonneg (by norm_num) ha)
    ((μ).all_of_forall (sampled_edit_le_one G T z x hp c S N hN)) hgood hfailure hmismatch
  simpa only [one_mul] using h

/-- The template collision term is retained explicitly in this version. -/
theorem original_edit_le {Value : Type t}
    (hG : RootShadow.IsOuter G) (hT : RootShadow.IsOuter T) (hN : 0 < N)
    (P : (Slot S N → Data) → Prop) (value : (Slot S N → Data) → Value) (reference : Value)
    (a C ε : ℝ) (ha : 0 ≤ a)
    (hfailure : failure μ P ≤ ε) (hmismatch : mismatch μ value reference ≤ C * ε)
    (hgood : (μ).All (fun ω => P ω → value ω = reference →
      (G.edgeSymmDifference T).edgePolynomial (w ω) ≤ 2 * a)) :
    (G.edgeSymmDifference T).edgePolynomial (Sum.elim z x) ≤
      2 * a + (C + 1) * ε + withinQuadratic c (kernel G z) x +
        withinQuadratic c (kernel T z) x + (1 / 2 : ℝ) / N := by
  have he := expected_edit_le G T z x hp c S N a₀ hN P value reference a C ε ha hfailure hmismatch hgood
  have ht := ClassSamplingOuterEdit.original_edit_le_expect G T hG hT z x hp c S N hN a₀
  linarith

/-- Same-macro-class template kernels vanish, and all remaining class
masses are at most `ω`.  The literal template collision loss is then
at most `ω/2`. -/
theorem original_edit_le_small_classes {Value : Type t}
    (hG : RootShadow.IsOuter G) (hT : RootShadow.IsOuter T) (hN : 0 < N)
    (P : (Slot S N → Data) → Prop) (value : (Slot S N → Data) → Value) (reference : Value)
    (a C ε : ℝ) (ha : 0 ≤ a)
    (hfailure : failure μ P ≤ ε) (hmismatch : mismatch μ value reference ≤ C * ε)
    (hgood : (μ).All (fun ω => P ω → value ω = reference →
      (G.edgeSymmDifference T).edgePolynomial (w ω) ≤ 2 * a))
    (M : Finset Label) (ω : ℝ) (hω : 0 ≤ ω)
    (hzero : ∀ a b, c a = c b → c a ∈ M → kernel T z a b = 0)
    (hsmall : ∀ j, j ∉ M → mass (cell c x j) ≤ ω) :
    (G.edgeSymmDifference T).edgePolynomial (Sum.elim z x) ≤
      2 * a + (C + 1) * ε + withinQuadratic c (kernel G z) x + ω / 2 + (1 / 2 : ℝ) / N := by
  have he := original_edit_le G T z x hp c S N a₀ hG hT hN P value reference a C ε ha
    hfailure hmismatch hgood
  have ht := ClassKernelLoss.within_le_of_small_classes c (kernel T z) x
    (fun a => hp.1 (.inr a)) (ClassSamplingOuterEdit.data_mass_le_one z x hp) M ω hω
    (ActualClusterErrors.kernel_le_one_probability T z x hp) hzero hsmall
  linarith

end TuranUniversality.StructuralThree.ClassSamplingGoodEdit
