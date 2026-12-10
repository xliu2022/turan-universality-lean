module

public import TuranUniversality.StructuralThree.RoleTemplateWeights
public import TuranUniversality.StructuralThree.InnerNormalization

@[expose] public section

/-! # Exact normalization on an original payload fiber -/

namespace TuranUniversality.StructuralThree.RoleTemplateInnerFiber

open Density
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

variable {Roles V : Type*} [DecidableEq Roles] [Fintype V] [DecidableEq V]

theorem mass_eq (ρ : V → Roles) (o : Roles) (U : Finset V) (x : V → ℝ)
    (hU : ∀ v, ρ v = o ↔ v ∈ U) :
    pushforwardWeight ρ x o = StructuralThree.innerMass U x := by
  rw [GuardedFiberWeights.fiber_sum_ite]
  simp_rw [hU]
  simp [StructuralThree.innerMass]

theorem weights_eq (ρ : V → Roles) (o : Roles) (U : Finset V) (x : V → ℝ)
    (hU : ∀ v, ρ v = o ↔ v ∈ U) :
    RoleTemplateWeights.innerWeights ρ o x = StructuralThree.innerWeights U x := by
  funext v
  simp only [RoleTemplateWeights.innerWeights,StructuralThree.innerWeights,hU,
    mass_eq ρ o U x hU,ite_div,zero_div]

end TuranUniversality.StructuralThree.RoleTemplateInnerFiber
