module

public import TuranUniversality.StructuralThree.FiniteProductArrayLaw
public import TuranUniversality.StructuralThree.FiniteCoupling

@[expose] public section

/-! # Exchanging coordinates in two independent finite arrays

A selected set of vertex packets and pair packets may be exchanged between
two independent copies. This involution preserves their joint product
weight. In particular every mixed array has exactly the original marginal
law, with no lower bound on any individual packet probability.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteProductSwap

open scoped BigOperators Classical
open FiniteProductArrayLaw FiniteCoupling

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe i x u k v
variable {I : Type i} {X : Type x} {U : Type u}

def mix (S : Finset I) (T : Finset (Finset I))
    (c d : Configuration I X U) : Configuration I X U :=
  (fun i => if i ∈ S then d.1 i else c.1 i,
    fun s => if s ∈ T then d.2 s else c.2 s)

def swapPair (S : Finset I) (T : Finset (Finset I))
    (c : Configuration I X U × Configuration I X U) :
    Configuration I X U × Configuration I X U :=
  (mix S T c.1 c.2,mix S T c.2 c.1)

theorem swapPair_involutive (S : Finset I) (T : Finset (Finset I)) :
    Function.Involutive (swapPair S T (I := I) (X := X) (U := U)) := by
  intro c
  apply Prod.ext
  · apply Prod.ext
    · funext i
      by_cases hi : i ∈ S <;> simp only [swapPair,mix,hi,ite_true,ite_false]
    · funext s
      by_cases hs : s ∈ T <;> simp only [swapPair,mix,hs,ite_true,ite_false]
  · apply Prod.ext
    · funext i
      by_cases hi : i ∈ S <;> simp only [swapPair,mix,hi,ite_true,ite_false]
    · funext s
      by_cases hs : s ∈ T <;> simp only [swapPair,mix,hs,ite_true,ite_false]

def swap (S : Finset I) (T : Finset (Finset I)) :
    (Configuration I X U × Configuration I X U) ≃
      (Configuration I X U × Configuration I X U) where
  toFun := swapPair S T
  invFun := swapPair S T
  left_inv := swapPair_involutive S T
  right_inv := swapPair_involutive S T

theorem mix_empty (c d : Configuration I X U) : mix ∅ ∅ c d = c := by
  apply Prod.ext <;> funext i <;> simp only [mix,Finset.notMem_empty,ite_false]

theorem mix_singleton_vertex [DecidableEq I] (i : I) (c d : Configuration I X U) :
    (mix {i} ∅ c d).1 = Function.update c.1 i (d.1 i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [mix,Finset.mem_singleton,ite_true,Function.update_self]
  · simp only [mix,Finset.mem_singleton,hji,ite_false,Function.update_of_ne hji]

theorem mixed_product {K : Type k} [Fintype K] {Y : Type v}
    (S : Finset K) (μ : K → Y → ℝ) (a b : K → Y) :
    (∏ i,μ i (if i ∈ S then b i else a i)) *
      (∏ i,μ i (if i ∈ S then a i else b i)) =
        (∏ i,μ i (a i)) * ∏ i,μ i (b i) := by
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp only [hi,ite_true,ite_false,mul_comm]

section Probability

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype U]

omit [DecidableEq I] [Fintype X] [Fintype U] in
theorem weight_swap (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (S : Finset I) (T : Finset (Finset I)) (c d : Configuration I X U) :
    weight μ ν (mix S T c d) * weight μ ν (mix S T d c) = weight μ ν c * weight μ ν d := by
  have hx := mixed_product S μ c.1 d.1
  unfold weight mix
  calc
    _ = ((∏ i,μ i (if i ∈ S then d.1 i else c.1 i)) *
        (∏ i,μ i (if i ∈ S then c.1 i else d.1 i))) *
      ((∏ s,ν s (if s ∈ T then d.2 s else c.2 s)) *
        (∏ s,ν s (if s ∈ T then c.2 s else d.2 s))) := by ring
    _ = ((∏ i,μ i (c.1 i)) * ∏ i,μ i (d.1 i)) *
        ((∏ s,ν s (c.2 s)) * ∏ s,ν s (d.2 s)) := by
      rw [hx]
      congr 1
      rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro s _
      by_cases hs : s ∈ T <;> simp only [hs,ite_true,ite_false,mul_comm]
    _ = _ := by ring

theorem pairExpect_eq (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s))
    (f : Configuration I X U → Configuration I X U → ℝ) :
    pairExpect (law μ ν hμ hν) f =
      ∑ c : Configuration I X U × Configuration I X U,
        weight μ ν c.1 * weight μ ν c.2 * f c.1 c.2 := by
  simp only [pairExpect,expect_eq,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

/-- Every deterministic mixture of two independent arrays has the exact
original marginal distribution. -/
theorem mixed_expect (μ : I → X → ℝ) (ν : Finset I → U → ℝ)
    (hμ : ∀ i,ProbabilityWeights (μ i)) (hν : ∀ s,ProbabilityWeights (ν s))
    (S : Finset I) (T : Finset (Finset I)) (f : Configuration I X U → ℝ) :
    pairExpect (law μ ν hμ hν) (fun c d => f (mix S T c d)) = (law μ ν hμ hν).expect f := by
  rw [pairExpect_eq]
  have he : (∑ c : Configuration I X U × Configuration I X U,
      weight μ ν c.1 * weight μ ν c.2 * f (mix S T c.1 c.2)) =
      ∑ c : Configuration I X U × Configuration I X U,
        weight μ ν c.1 * weight μ ν c.2 * f c.1 := by
    apply Fintype.sum_equiv (swap S T)
    intro c
    change weight μ ν c.1 * weight μ ν c.2 * f (mix S T c.1 c.2) =
      (weight μ ν (mix S T c.1 c.2) * weight μ ν (mix S T c.2 c.1)) * f (mix S T c.1 c.2)
    rw [weight_swap]
  rw [he,← pairExpect_eq μ ν hμ hν (fun c _ => f c),pairExpect_left]

end Probability

end TuranUniversality.StructuralThree.FiniteProductSwap
