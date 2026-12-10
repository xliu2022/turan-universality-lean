module

public import TuranUniversality.StructuralThree.RigidPhaseSymmetry
public import TuranUniversality.StructuralThree.CylinderPhysicalPresentation

@[expose] public section

/-! # Phase interchange on the actual physical cylinder

Interchanging the two phase ports swaps the J/F defects and preserves
all computational defects. The actual equal-sized J/F root-block swap
then preserves the full completed score at block-constant roots.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalModel

open Weighted CompletedPhysicalRelations

variable {H W : ℕ}

def vertexSwap : Vertex H W ≃ Vertex H W :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.refl _) (Equiv.swap 1 2)))

@[simp] theorem vertexSwap_master (c : Cell H W) : vertexSwap (master c) = master c := rfl
@[simp] theorem vertexSwap_horizontal (c : Cell H W) : vertexSwap (horizontal c) = horizontal c := rfl
@[simp] theorem vertexSwap_output (c : Event H W) : vertexSwap (output c) = output c := rfl
@[simp] theorem vertexSwap_payload : vertexSwap (@payload H W) = payload := rfl
@[simp] theorem vertexSwap_phasePort (i : Fin 2) :
    vertexSwap (@phasePort H W i) = phasePort (i+1) := by fin_cases i <;> rfl
@[simp] theorem vertexSwap_seed [NeZero W] : vertexSwap (@seed H W _) = seed := rfl

theorem phaseWeights_swap [NeZero W] (x : Vertex H W → ℝ) :
    phaseWeights (x ∘ vertexSwap) = PhaseTemplates.swapWeights (phaseWeights x) := by
  funext i
  fin_cases i <;> simp [phaseWeights, Function.comp_apply]

@[simp] theorem Jc_swap (x : Vertex H W → ℝ) :
    Jc.defect (x ∘ vertexSwap) (x ∘ vertexSwap) = Jc.defect x x := by
  simp [Jc, matching_defect, Function.comp_apply]

@[simp] theorem Rc_swap [NeZero W] (x : Vertex H W → ℝ) :
    Rc.defect (x ∘ vertexSwap) (x ∘ vertexSwap) = Rc.defect x x := by
  simp [Rc, matching_defect, Function.comp_apply]

@[simp] theorem Kc_swap (x : Vertex H W → ℝ) :
    Kc.defect (x ∘ vertexSwap) (x ∘ vertexSwap) = Kc.defect x x := by
  simp [Kc, matching_defect, Function.comp_apply]

@[simp] theorem time_swap (x : Vertex H W → ℝ) :
    time.defect (x ∘ vertexSwap) = time.defect x := by
  simp [time, timeStars_defect, Function.comp_apply]

@[simp] theorem J_swap [NeZero W] (x : Vertex H W → ℝ) :
    J.defect (x ∘ vertexSwap) (x ∘ vertexSwap) = F.defect x x := by
  rw [J_defect, phaseWeights_swap, PhaseTemplates.dJ_swap, F_defect]

@[simp] theorem F_swap [NeZero W] (x : Vertex H W → ℝ) :
    F.defect (x ∘ vertexSwap) (x ∘ vertexSwap) = J.defect x x := by
  rw [F_defect, phaseWeights_swap, PhaseTemplates.dF_swap, J_defect]

end CylinderPhysicalModel

namespace CylinderPhysicalTyping.Labeling

open Weighted CylinderPhysicalModel RigidPhaseSymmetry
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
  (L : Labeling terminal initial seedFlag H W)

omit [Fintype State] [DecidableEq State] in
theorem kind_vertexSwap (v : Vertex H W) : L.kind (vertexSwap v) = L.kind v := by
  rcases v with v | v
  · rfl
  rcases v with v | v
  · rfl
  rcases v with v | v
  · rfl
  fin_cases v <;> rfl

theorem relation_defect_swap (phase : Bool) (x : Vertex H W → ℝ) (e : Fin 7) :
    (L.relation (!phase) e).defect (x ∘ vertexSwap) =
      (L.relation phase (moduleSwap e)).defect x := by
  rw [L.relation_defect, L.relation_defect]
  fin_cases e <;> cases phase <;>
    simp [moduleSwap, Equiv.swap_apply_def]

theorem type_mass_vertexSwap (x : Vertex H W → ℝ) (A : StructuralPhysicalTypes.Kind State terminal) :
    (typePartition L.kind).mass (x ∘ vertexSwap) A = (typePartition L.kind).mass x A := by
  have hh := Equiv.sum_comp (@vertexSwap H W)
    (fun v => if L.kind v = A then x v else 0)
  simpa [TypePartition.mass, typePartition, Finset.sum_filter, L.kind_vertexSwap,
    Function.comp_apply] using hh

variable {n N : ℕ}
  (C : RigidScalarConstruction.IndexedCodes terminal n N)
  (hC : RigidScalarConstruction.Inside terminal C)

/-- Weighted physical energy is preserved by the two simultaneous swaps. -/
theorem weightedDefect_phase_swap (phase : Bool) (inner : RGraph (Vertex H W) 3)
    (z : RigidScalarConstruction.Roots n N → ℝ) (x : Vertex H W → ℝ) :
    (L.presentation (RigidScalarConstruction.scalar terminal initial seedFlag C hC)
      (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC) (!phase) inner).weightedDefect
      (z ∘ rootSwap n N) (x ∘ vertexSwap) =
    (L.presentation (RigidScalarConstruction.scalar terminal initial seedFlag C hC)
      (RigidScalarConstruction.scalar_modules terminal initial seedFlag C hC) phase inner).weightedDefect z x := by
  unfold SaturatedPresentation.weightedDefect
  congr 1
  simp only [presentation, onModule_defect, L.relation_defect_swap]
  simp_rw [(RigidScalarConstruction.scalar terminal initial seedFlag C hC).moduleWeight_reindex
    (rootSwap n N) moduleSwap (scalar_block_swap terminal initial seedFlag C hC)]
  exact Equiv.sum_comp moduleSwap
    (fun e => (RigidScalarConstruction.scalar terminal initial seedFlag C hC).moduleWeight z e *
      (L.relation phase e).defect x)

end CylinderPhysicalTyping.Labeling

end TuranUniversality.StructuralThree
