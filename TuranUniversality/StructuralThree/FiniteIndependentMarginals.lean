module

public import TuranUniversality.StructuralThree.FiniteIndependentSamples
public import TuranUniversality.StructuralThree.FiniteProductArrayLaw

@[expose] public section

/-! # Exact marginals of slot-dependent independent product laws

Restriction to fixed named slots preserves independence before any good-event
selection. The pair packets may be taken to be `Unit` for a deterministic
finite input graph, giving the genuine array law used in finite rigidity.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteIndependentMarginals

open scoped BigOperators Classical
open FiniteIndependentSamples

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I J V : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem expect_restrict (μ : J → V → ℝ) (hμ : ∀ j, ProbabilityWeights (μ j))
    (i : I → J) (hi : Function.Injective i) (F : (I → V) → ℝ) :
    (law μ hμ).expect (fun ω => F (ω ∘ i)) =
      (law (fun a => μ (i a)) (fun a => hμ (i a))).expect F := by
  let D := {b : J // b ∉ Set.range i}
  let e : I ⊕ D ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective i hi) (Equiv.refl D)).trans
      (Equiv.Set.sumCompl (Set.range i))
  let q : (J → V) ≃ (I → V) × (D → V) :=
    (Equiv.arrowCongr e.symm (Equiv.refl V)).trans
      (Equiv.sumArrowEquivProdArrow I D V)
  have hq (ω : J → V) : (q ω).1 = ω ∘ i := rfl
  have hw (ω : J → V) : weight μ ω =
      weight (fun a => μ (i a)) (q ω).1 * weight (fun d : D => μ d.val) (q ω).2 := by
    unfold weight
    calc
      (∏ b, μ b (ω b)) = ∏ a : I ⊕ D, μ (e a) (ω (e a)) :=
        (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.prod_sum_type]; rfl
  rw [expect_eq, expect_eq]
  calc
    (∑ ω : J → V, weight μ ω * F (ω ∘ i)) =
        ∑ p : (I → V) × (D → V),
          (weight (fun a => μ (i a)) p.1 * weight (fun d : D => μ d.val) p.2) * F p.1 := by
      apply Fintype.sum_equiv q
      intro ω
      rw [hw, hq]
    _ = ∑ a : I → V, ∑ d : D → V,
        (weight (fun a => μ (i a)) a * weight (fun d : D => μ d.val) d) * F a :=
      Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        (∑ d : D → V, (weight (fun a => μ (i a)) a * weight (fun d : D => μ d.val) d) * F a) =
            (weight (fun a => μ (i a)) a * F a) * ∑ d : D → V, weight (fun d : D => μ d.val) d := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
        _ = _ := by
          rw [sum_weight (fun d : D => μ d.val) (fun d => (hμ d.val).2), mul_one]

omit [Fintype J] [DecidableEq J] in
def unitPairWeights (_ : Finset I) (_ : Unit) : ℝ := 1

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V] in
theorem unitPair_probability (s : Finset I) : ProbabilityWeights (unitPairWeights s) := by
  constructor
  · intro u
    exact zero_le_one
  · simp [unitPairWeights]

omit [Fintype J] [DecidableEq J] [DecidableEq V] in
theorem expect_unit_array (μ : I → V → ℝ) (hμ : ∀ i, ProbabilityWeights (μ i))
    (F : (I → V) → ℝ) :
    (FiniteProductArrayLaw.law μ unitPairWeights hμ unitPair_probability).expect (fun c => F c.1) =
      (law μ hμ).expect F := by
  rw [FiniteProductArrayLaw.expect_eq, expect_eq]
  simp only [FiniteProductArrayLaw.weight, unitPairWeights, Finset.prod_const_one, mul_one,
    Fintype.sum_prod_type, weight]
  simp

end TuranUniversality.StructuralThree.FiniteIndependentMarginals
