module

public import TuranUniversality.StructuralThree.CylinderPhysicalPresentation

/-! # The seven explicit physical defects of a finite cylinder -/

@[expose] public section

namespace TuranUniversality.StructuralThree.CylinderPhysicalModel

variable {H W : ℕ} [NeZero W]

noncomputable def moduleDefect (phase : Bool) (x : Vertex H W → ℝ) : Fin 7 → ℝ :=
  ![Jc.defect x x, Rc.defect x x, Kc.defect x x, time.defect x,
    J.defect x x, F.defect x x, if phase then F.defect x x else J.defect x x]

theorem moduleDefect_nonneg (phase : Bool) (x : Vertex H W → ℝ) (e : Fin 7) :
    0 ≤ moduleDefect phase x e := by
  fin_cases e <;> cases phase <;>
    first | exact Weighted.PartialMatching.defect_nonneg _ _ _ | exact StarForest.defect_nonneg _ _

end TuranUniversality.StructuralThree.CylinderPhysicalModel

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping.Labeling

variable {State : Type*} [Fintype State] [DecidableEq State]
  {terminal initial seed : State → Bool} {H W : ℕ} [NeZero W]
  (L : Labeling terminal initial seed H W)

theorem relation_defect_eq_moduleDefect (phase : Bool)
    (x : CylinderPhysicalModel.Vertex H W → ℝ) (e : Fin 7) :
    (L.relation phase e).defect x = CylinderPhysicalModel.moduleDefect phase x e := by
  rw [L.relation_defect]
  fin_cases e <;> simp [CylinderPhysicalModel.moduleDefect]

variable {Roots : Type*} [Fintype Roots] [DecidableEq Roots]
  (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
  (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seed e)

theorem presentation_moduleDefect (phase : Bool) (inner : RGraph (CylinderPhysicalModel.Vertex H W) 3)
    (x : CylinderPhysicalModel.Vertex H W → ℝ) (e : Fin 7) :
    ((L.presentation S hmodules phase inner).relation e).defect x =
      CylinderPhysicalModel.moduleDefect phase x e := by
  simpa only [presentation, onModule_defect] using L.relation_defect_eq_moduleDefect phase x e

end TuranUniversality.StructuralThree.CylinderPhysicalTyping.Labeling
