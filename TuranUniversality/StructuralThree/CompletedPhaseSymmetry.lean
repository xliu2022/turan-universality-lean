module

public import TuranUniversality.StructuralThree.CylinderPhaseSymmetry
public import TuranUniversality.StructuralThree.CompletedStructuralPositivity

@[expose] public section

/-! # Equality of the two actual completed phase scores -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping.Labeling

open Weighted CompletedProfile CylinderPhysicalModel RigidPhaseSymmetry
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
  (L : Labeling terminal initial seedFlag H W)
  {n N : ℕ}
  (C : RigidScalarConstruction.IndexedCodes terminal n N)
  (hC : RigidScalarConstruction.Inside terminal C)

abbrev PhaseCoord (State : Type u) (terminal : State → Bool) (n N H W : ℕ) :=
  Coord (RigidScalarConstruction.Roots n N) (Vertex H W) (StructuralPhysicalTypes.Kind State terminal)

def coordinateSwap : PhaseCoord State terminal n N H W ≃ PhaseCoord State terminal n N H W :=
  Equiv.sumCongr (rootSwap n N) (Equiv.sumCongr vertexSwap (Equiv.refl _))

omit [DecidableEq State] [NeZero W] in
theorem coordinateSwap_probability (p : PhaseCoord State terminal n N H W → ℝ)
    (hp : ProbabilityWeights p) : ProbabilityWeights (p ∘ coordinateSwap) := by
  exact ⟨fun i => hp.1 (coordinateSwap i), (Equiv.sum_comp coordinateSwap p).trans hp.2⟩

omit [Fintype State] [DecidableEq State] [NeZero W] in
@[simp] theorem root_coordinateSwap (p : PhaseCoord State terminal n N H W → ℝ) :
    root (p ∘ coordinateSwap) = root p ∘ rootSwap n N := rfl

omit [Fintype State] [DecidableEq State] [NeZero W] in
@[simp] theorem core_coordinateSwap (p : PhaseCoord State terminal n N H W → ℝ) :
    core (p ∘ coordinateSwap) = core p ∘ vertexSwap := rfl

omit [Fintype State] [DecidableEq State] [NeZero W] in
@[simp] theorem reservoir_coordinateSwap (p : PhaseCoord State terminal n N H W → ℝ) :
    reservoir (p ∘ coordinateSwap) = reservoir p := rfl

@[simp] theorem aggregate_coordinateSwap (p : PhaseCoord State terminal n N H W → ℝ) :
    aggregate L.kind (p ∘ coordinateSwap) = aggregate L.kind p := by
  funext A
  simp [aggregate, L.type_mass_vertexSwap]

/-- The symmetry concerns the literal completed score at arbitrary
probability weights with block-constant roots, not just a formal phase label. -/
theorem completed_score_phase_swap (phase : Bool) (inner : RGraph (Vertex H W) 3)
    (κ : ℝ) (p : PhaseCoord State terminal n N H W → ℝ) (hp : ProbabilityWeights p)
    (hz : (RigidScalarConstruction.scalar terminal initial seedFlag C hC).BlockConstant (root p)) :
    score (L.presentation (RigidScalarConstruction.scalar terminal initial seedFlag C hC)
      (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC) (!phase) inner)
      payload κ (p ∘ coordinateSwap) =
    score (L.presentation (RigidScalarConstruction.scalar terminal initial seedFlag C hC)
      (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC) phase inner)
      payload κ p := by
  unfold score
  change (RigidScalarConstruction.scalar terminal initial seedFlag C hC).phi
      (root (p ∘ coordinateSwap)) (aggregate L.kind (p ∘ coordinateSwap)) - _ + _ = _
  rw [root_coordinateSwap, core_coordinateSwap, L.aggregate_coordinateSwap,
    L.weightedDefect_phase_swap C hC phase inner]
  rw [phi_swap terminal initial seedFlag C hC _ _ hz
    (by rw [total_mass]; exact hp.2)]
  simp only [Function.comp_apply, vertexSwap_payload]
  rfl

end CylinderPhysicalTyping.Labeling

end TuranUniversality.StructuralThree
