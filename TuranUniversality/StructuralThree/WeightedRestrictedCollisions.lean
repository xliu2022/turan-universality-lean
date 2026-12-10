module

public import TuranUniversality.Structural.WeightedExpectations

@[expose] public section

/-! # Collision bounds restricted to a specified set of host vertices

Large named root and core atoms need not be diffuse.  Only collisions
whose common value lies in the specified set contribute to this bound.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.WeightedRestrictedCollisions

open Density
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {A : Type u} {V : Type v} [Fintype A] [DecidableEq A]
  [Fintype V] [DecidableEq V]

def Collision (S : Finset V) (f : A → V) : Prop :=
  ∃ i j, i ≠ j ∧ f i = f j ∧ f i ∈ S

def squareMass (S : Finset V) (x : V → ℝ) : ℝ := ∑ v ∈ S, (x v)^2

omit [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] in
theorem squareMass_nonneg (S : Finset V) (x : V → ℝ) : 0 ≤ squareMass S x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem pair_equal (S : Finset V) (x : V → ℝ) (hx : ∑ v, x v = 1)
    (i j : A) (hij : i ≠ j) :
    weightedMean x (fun f : A → V => truth (f i = f j ∧ f i ∈ S)) = squareMass S x := by
  let a : Fin 2 → A := ![i,j]
  have ha : Function.Injective a := by
    intro k l h
    fin_cases k <;> fin_cases l <;> simp_all [a,eq_comm]
  have h := weightedMean_restrict_injective x hx a ha
    (fun f : Fin 2 → V => truth (f 0 = f 1 ∧ f 0 ∈ S))
  have ht : weightedMean x (fun f : Fin 2 → V => truth (f 0 = f 1 ∧ f 0 ∈ S)) =
      squareMass S x := by
    unfold weightedMean
    calc
      _ = ∑ p : V × V, (x p.1*x p.2) * truth (p.1 = p.2 ∧ p.1 ∈ S) := by
        apply Fintype.sum_equiv (finTwoArrowEquiv V)
        intro f
        simp [productWeight,Fin.prod_univ_two,finTwoArrowEquiv]
      _ = _ := by
        simp [truth,Fintype.sum_prod_type,ite_and,mul_ite,squareMass,sq]
  simpa only [Function.comp_apply,a,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,ht] using h

theorem collision_le (S : Finset V) (x : V → ℝ) (hx : ProbabilityWeights x) :
    weightedMean x (fun f : A → V => truth (Collision S f)) ≤
      (Fintype.card A : ℝ)^2 * squareMass S x := by
  let E (p : A × A) (f : A → V) : ℝ := truth (p.1 ≠ p.2 ∧ f p.1 = f p.2 ∧ f p.1 ∈ S)
  have hE (p : A × A) (f : A → V) : 0 ≤ E p f := truth_nonneg _
  have hp (f : A → V) : truth (Collision S f) ≤ ∑ p : A × A, E p f := by
    by_cases hf : Collision S f
    · obtain ⟨i,j,hij,he,hs⟩ := hf
      have h := Finset.single_le_sum (fun p _ => hE p f) (Finset.mem_univ (i,j))
      have hcol : Collision S f := ⟨i,j,hij,he,hs⟩
      have he' : E (i,j) f = 1 := ite_eq_left ⟨hij,he,hs⟩
      rw [he'] at h
      simpa only [hcol,truth_true] using h
    · simp only [hf,truth_false]
      exact Finset.sum_nonneg (fun p _ => hE p f)
  have hm (p : A × A) : weightedMean x (E p) ≤ squareMass S x := by
    by_cases hp : p.1 = p.2
    · simp only [E,hp,ne_eq,not_true_eq_false,false_and,truth_false,weightedMean,
        mul_zero,Finset.sum_const_zero]
      exact squareMass_nonneg S x
    · have he : E p = fun f : A → V => truth (f p.1 = f p.2 ∧ f p.1 ∈ S) := by
        funext f
        simp [E,hp]
      rw [he,pair_equal S x hx.2 p.1 p.2 hp]
  calc
    _ ≤ weightedMean x (fun f : A → V => ∑ p : A × A, E p f) :=
      weightedMean_mono x hx.1 hp
    _ = ∑ p : A × A, weightedMean x (E p) := weightedMean_sum x _ _
    _ ≤ ∑ _p : A × A, squareMass S x := Finset.sum_le_sum (fun p _ => hm p)
    _ = _ := by simp [Fintype.card_prod,pow_two]

end TuranUniversality.StructuralThree.WeightedRestrictedCollisions
