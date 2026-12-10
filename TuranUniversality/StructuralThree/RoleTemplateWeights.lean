module

public import TuranUniversality.StructuralThree.RoleTemplateGraph
public import TuranUniversality.StructuralThree.GuardedFiberWeights

@[expose] public section

/-! # The actual joint sampling law for a role template

The first sample is from the original graph.  At the payload its original
vertex is retained; at every other role an independent normalized inner
sample is used only as a label.  The pushforward law is exactly the product
law used by the continuous phase map.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.RoleTemplateWeights

open Density RoleTemplateGraph
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u v w
variable {Roles : Type u} {V : Type v} {Z : Type w}
  [Fintype Roles] [DecidableEq Roles] [Fintype V] [DecidableEq V]
  [Fintype Z] [DecidableEq Z]

def innerWeights (ρ : V → Roles) (o : Roles) (x : V → ℝ) (v : V) : ℝ :=
  if ρ v = o then x v / pushforwardWeight ρ x o else 0

omit [Fintype Roles] [DecidableEq V] in
theorem innerWeights_probability (ρ : V → Roles) (o : Roles) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (hm : 0 < pushforwardWeight ρ x o) :
    ProbabilityWeights (innerWeights ρ o x) := by
  refine ⟨?_,?_⟩
  · intro v
    unfold innerWeights
    split_ifs
    · exact div_nonneg (hx v) hm.le
    · exact le_rfl
  · have he (v : V) : innerWeights ρ o x v =
        (if ρ v = o then x v else 0) / pushforwardWeight ρ x o := by
      simp only [innerWeights,ite_div,zero_div]
    simp_rw [he]
    rw [← Finset.sum_div,← GuardedFiberWeights.fiber_sum_ite,div_self (ne_of_gt hm)]

omit [Fintype Roles] [DecidableEq V] in
theorem payload_factor (ρ : V → Roles) (o : Roles) (x : V → ℝ)
    (hm : pushforwardWeight ρ x o ≠ 0) (v : V) :
    (if ρ v = o then x v else 0) = pushforwardWeight ρ x o * innerWeights ρ o x v := by
  unfold innerWeights
  by_cases hv : ρ v = o
  · simp only [hv,ite_true]
    field_simp
  · simp [hv]

def jointWeight (x a : V → ℝ) (b : Z → ℝ) (p : V × (V × Z)) : ℝ :=
  x p.1 * (a p.2.1 * b p.2.2)

omit [DecidableEq V] [DecidableEq Z] in
theorem joint_probability (x a : V → ℝ) (b : Z → ℝ)
    (hx : ProbabilityWeights x) (ha : ProbabilityWeights a) (hb : ProbabilityWeights b) :
    ProbabilityWeights (jointWeight x a b) :=
  probabilityWeights_product x (fun p : V × Z => a p.1*b p.2) hx
    (probabilityWeights_product a b ha hb)

omit [Fintype Roles] [Fintype V] [Fintype Z] [DecidableEq V] [DecidableEq Z] in
theorem couplingMap_eq_payload (ρ : V → Roles) (o : Roles) (s u v : V) (k l : Z) :
    couplingMap ρ o (s,(u,k)) = (o,(v,l)) ↔ ρ s = o ∧ s = v ∧ k = l := by
  by_cases hs : ρ s = o <;> simp [couplingMap,hs]

omit [Fintype Roles] [Fintype V] [Fintype Z] [DecidableEq V] [DecidableEq Z] in
theorem couplingMap_eq_other (ρ : V → Roles) (o r : Roles) (hr : r ≠ o)
    (s u v : V) (k l : Z) :
    couplingMap ρ o (s,(u,k)) = (r,(v,l)) ↔ ρ s = r ∧ u = v ∧ k = l := by
  by_cases hs : ρ s = o <;> simp [couplingMap,hs,Ne.symm hr]

omit [Fintype Roles] in
theorem pushforward_joint (ρ : V → Roles) (o : Roles) (x a : V → ℝ) (b : Z → ℝ)
    (ha : ∑ v, a v = 1)
    (hpayload : ∀ v, (if ρ v = o then x v else 0) = pushforwardWeight ρ x o * a v) :
    pushforwardWeight (couplingMap ρ o) (jointWeight x a b) =
      fun p : Roles × (V × Z) => pushforwardWeight ρ x p.1 * (a p.2.1 * b p.2.2) := by
  funext p
  obtain ⟨r,v,k⟩ := p
  by_cases hr : r = o
  · subst r
    have hsum : pushforwardWeight (couplingMap ρ o) (jointWeight x a b) (o,(v,k)) =
        (if ρ v = o then x v else 0) * b k := by
      rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type,couplingMap_eq_payload]
      simp [jointWeight,ite_and,← Finset.mul_sum,← Finset.sum_mul,ha]
      rw [Finset.sum_eq_single v]
      · simp
      · intro s _ h
        simp [h]
      · simp
    rw [hsum,hpayload]
    ring
  · rw [GuardedFiberWeights.fiber_sum_ite,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,couplingMap_eq_other ρ o r hr]
    simp [jointWeight,ite_and]
    rw [GuardedFiberWeights.fiber_sum_ite,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp

omit [Fintype Roles] in
theorem pushforward_joint_normalized (ρ : V → Roles) (o : Roles) (x : V → ℝ) (b : Z → ℝ)
    (hx : ∀ v, 0 ≤ x v) (hm : 0 < pushforwardWeight ρ x o) :
    pushforwardWeight (couplingMap ρ o) (jointWeight x (innerWeights ρ o x) b) =
      fun p : Roles × (V × Z) => pushforwardWeight ρ x p.1 *
        (innerWeights ρ o x p.2.1 * b p.2.2) :=
  pushforward_joint ρ o x _ b (innerWeights_probability ρ o x hx hm).2
    (payload_factor ρ o x (ne_of_gt hm))

end TuranUniversality.StructuralThree.RoleTemplateWeights
