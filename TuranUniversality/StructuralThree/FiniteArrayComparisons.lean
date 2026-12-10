module

public import TuranUniversality.StructuralThree.FiniteProductSwap

@[expose] public section

/-! # Deterministic comparisons between mixed array configurations

Two valid type-total configurations differing at one position fix that
position's type. Three valid row-degree configurations, obtained by
exchanging the two endpoints and their shared seed, fix one pair entry.
Only these finitely many constraints are needed for the quantitative
coupling theorem.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.FiniteArrayComparisons

open scoped BigOperators Classical
open FiniteArrayRigidity FiniteProductArrayLaw FiniteProductSwap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe i x u k e
variable {I : Type i} [Fintype I] [DecidableEq I]
  {X : Type x} {U : Type u} {Kind : Type k} [DecidableEq Kind] {Relation : Type e}

theorem type_eq_of_updated_totals (a : I → ℝ) (type : I → X → Kind)
    (x : I → X) (i : I) (v : X) (ha : 0 < a i)
    (htotal : ∀ A,typeTotal a type (Function.update x i v) A = typeTotal a type x A) :
    type i v = type i (x i) := by
  have he := coordinate_eq_of_sum_eq Finset.univ i (Finset.mem_univ i)
    (fun j => if type j (Function.update x i v j) = type i v then a j else 0)
    (fun j => if type j (x j) = type i v then a j else 0) (htotal (type i v))
    (fun j _ hji => by simp only [Function.update_of_ne hji])
  by_contra hn
  have hrev : type i (x i) ≠ type i v := Ne.symm hn
  simp only [Function.update_self,ite_true,ite_eq_right hrev] at he
  linarith

theorem two_total_configs (a : I → ℝ) (type : I → X → Kind) (y : Kind → ℝ)
    (c d : Configuration I X U) (i : I) (ha : 0 < a i)
    (h₀ : ∀ A,typeTotal a type c.1 A = y A)
    (h₁ : ∀ A,typeTotal a type (mix {i} ∅ c d).1 A = y A) :
    type i (c.1 i) = type i (d.1 i) := by
  apply Eq.symm
  apply type_eq_of_updated_totals a type c.1 i (d.1 i) ha
  intro A
  rw [← mix_singleton_vertex i c d,h₁ A,h₀ A]

theorem first_entry_eq
    (R : Relation → I → I → X → X → U → ℝ)
    (c d : Configuration I X U) (e : Relation) (i j : I) (hij : i ≠ j)
    (hrow : rowSum R (mix {j} {({i,j} : Finset I)} c d).1 (mix {j} {({i,j} : Finset I)} c d).2 e i =
      rowSum R c.1 c.2 e i) :
    R e i j (c.1 i) (d.1 j) (d.2 {i,j}) = R e i j (c.1 i) (c.1 j) (c.2 {i,j}) := by
  have he := coordinate_eq_of_sum_eq (Finset.univ.erase i) j (by simp [hij.symm])
    (fun k => R e i k ((mix {j} {({i,j} : Finset I)} c d).1 i)
      ((mix {j} {({i,j} : Finset I)} c d).1 k) ((mix {j} {({i,j} : Finset I)} c d).2 {i,k}))
    (fun k => R e i k (c.1 i) (c.1 k) (c.2 {i,k})) hrow ?_
  · simpa only [mix,Finset.mem_singleton,hij,ite_false,ite_true] using he
  · intro k hk hkj
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkey := pair_key_ne hki hkj
    simp only [mix,Finset.mem_singleton,hij,hkj,hkey,ite_false]

theorem second_entry_eq
    (R : Relation → I → I → X → X → U → ℝ)
    (hsymm : ∀ e i j a b v,R e i j a b v = R e j i b a v)
    (c d : Configuration I X U) (e : Relation) (i j : I) (hij : i ≠ j)
    (hrow : rowSum R (mix {i,j} {({i,j} : Finset I)} c d).1 (mix {i,j} {({i,j} : Finset I)} c d).2 e j =
      rowSum R (mix {j} {({i,j} : Finset I)} c d).1 (mix {j} {({i,j} : Finset I)} c d).2 e j) :
    R e i j (d.1 i) (d.1 j) (d.2 {i,j}) = R e i j (c.1 i) (d.1 j) (d.2 {i,j}) := by
  have he := coordinate_eq_of_sum_eq (Finset.univ.erase j) i (by simp [hij])
    (fun k => R e j k ((mix {i,j} {({i,j} : Finset I)} c d).1 j)
      ((mix {i,j} {({i,j} : Finset I)} c d).1 k) ((mix {i,j} {({i,j} : Finset I)} c d).2 {j,k}))
    (fun k => R e j k ((mix {j} {({i,j} : Finset I)} c d).1 j)
      ((mix {j} {({i,j} : Finset I)} c d).1 k) ((mix {j} {({i,j} : Finset I)} c d).2 {j,k})) hrow ?_
  · have hpair : ({j,i} : Finset I) = {i,j} := Finset.pair_comm j i
    simp only [mix,Finset.mem_insert,Finset.mem_singleton,hij,hij.symm,hpair,
      or_true,true_or,ite_true,ite_false] at he
    simpa only [hsymm e j i] using he
  · intro k hk hki
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [mix,Finset.mem_insert,Finset.mem_singleton,hij.symm,hki,hkj,
      or_true,false_or,ite_true,ite_false]

def TotalGood (a : I → ℝ) (type : I → X → Kind) (y : Kind → ℝ)
    (c : Configuration I X U) : Prop := ∀ A,typeTotal a type c.1 A = y A

def DegreeGood (R : Relation → I → I → X → X → U → ℝ)
    (degree : Relation → I → X → ℝ) (c : Configuration I X U) : Prop :=
  ∀ e i,rowSum R c.1 c.2 e i = degree e i (c.1 i)

theorem three_degree_configs
    (R : Relation → I → I → X → X → U → ℝ) (degree : Relation → I → X → ℝ)
    (hsymm : ∀ e i j a b v,R e i j a b v = R e j i b a v)
    (c d : Configuration I X U) (e : Relation) (i j : I) (hij : i ≠ j)
    (h₀ : DegreeGood R degree c)
    (h₁ : DegreeGood R degree (mix {j} {({i,j} : Finset I)} c d))
    (h₂ : DegreeGood R degree (mix {i,j} {({i,j} : Finset I)} c d)) :
    R e i j (c.1 i) (c.1 j) (c.2 {i,j}) = R e i j (d.1 i) (d.1 j) (d.2 {i,j}) := by
  have hr₁ : rowSum R (mix {j} {({i,j} : Finset I)} c d).1 (mix {j} {({i,j} : Finset I)} c d).2 e i =
      rowSum R c.1 c.2 e i := by
    rw [h₁ e i,h₀ e i]
    simp only [mix,Finset.mem_singleton,hij,ite_false]
  have hr₂ : rowSum R (mix {i,j} {({i,j} : Finset I)} c d).1 (mix {i,j} {({i,j} : Finset I)} c d).2 e j =
      rowSum R (mix {j} {({i,j} : Finset I)} c d).1 (mix {j} {({i,j} : Finset I)} c d).2 e j := by
    rw [h₂ e j,h₁ e j]
    simp only [mix,Finset.mem_insert,Finset.mem_singleton,or_true,ite_true]
  exact (first_entry_eq R c d e i j hij hr₁).symm.trans
    (second_entry_eq R hsymm c d e i j hij hr₂).symm

end TuranUniversality.StructuralThree.FiniteArrayComparisons
