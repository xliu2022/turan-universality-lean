module

public import TuranUniversality.StructuralThree.StructuralCylinderRelations
public import TuranUniversality.StructuralThree.PhysicalSubcoreBounds
public import TuranUniversality.StructuralThree.CylinderPhysicalModuleDefect

/-!
# The embedded physical core's seven defects are original defect summands

The exact selected phase and every matching and time-star incidence come
from the original graph.  Each complete core defect is bounded by its
corresponding observed physical defect, for arbitrary signed weights.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralCylinderDefect

open StructuralPhysicalTypes DecodedMatchingExtraction RootedGraphSplit
  StructuralHorizontalEnergy StructuralTimeExtraction StructuralLocalCompiler
  StructuralCausalCylinder StructuralCylinderEmbedding CompletedPhysicalRelations

universe u v w
set_option backward.isDefEq.respectTransparency false

variable {State : Type u} [Fintype State] [DecidableEq State]
  (terminal initial seed : State → Bool)
  {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
  {Data : Type w} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind State terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralCausalRules.rootedFamily terminal initial seed P E block) H)
  (S : Finset Data) (hcover : Covered (outer H) S)
  {x : Data → ℝ} {p c b b₀ b₁ : Data}
  (C : Certificate terminal initial seed P E block H hH S hcover x p c b)
  (W : StructuralPhaseCompletion.Witness terminal initial seed E block H S p c b₀ b₁)

local notation "hL" => StructuralCausalRules.local_avoidance terminal initial seed P E block H hH
local notation "JC" => jcMatching terminal initial seed P E block H hL S hcover
local notation "RC" => rcMatching terminal initial seed P E block H hL S hcover
local notation "KC" => kcMatching terminal initial seed P E block H hL S hcover
local notation "TS" => timeSystem terminal initial seed P E block H hL S hcover
local notation "PS" => phaseSystem terminal initial seed P E block H hL S hcover
local notation "emb" => embedding terminal initial seed P E block H hH S hcover C (p := p) (b₀ := b₀) (b₁ := b₁)
local notation "D" => StructuralPhysicalDefect.moduleDefect terminal initial seed P E block H hL S hcover

local instance : NeZero C.cylinder.width := ⟨Nat.ne_of_gt C.cylinder.width_pos⟩

include W in
theorem jc_defect_le (y : Data → ℝ) :
    CylinderPhysicalModel.Jc.defect (y ∘ emb) (y ∘ emb) ≤ (JC).defect y y := by
  rw [CylinderPhysicalModel.Jc, matching_defect]
  exact PhysicalSubcoreBounds.matching_squares_le (JC) _ _
    ((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
      CylinderPhysicalModel.master_injective)
    (StructuralCylinderRelations.jc_pair terminal initial seed P E block H hH S hcover C) y

include W in
theorem rc_defect_le (y : Data → ℝ) :
    CylinderPhysicalModel.Rc.defect (y ∘ emb) (y ∘ emb) ≤ (RC).defect y y := by
  rw [CylinderPhysicalModel.Rc, matching_defect]
  exact PhysicalSubcoreBounds.matching_squares_le (RC) _ _
    ((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
      CylinderPhysicalModel.horizontal_injective)
    (StructuralCylinderRelations.rc_pair terminal initial seed P E block H hH S hcover C) y

include W in
theorem kc_defect_le (y : Data → ℝ) :
    CylinderPhysicalModel.Kc.defect (y ∘ emb) (y ∘ emb) ≤ (KC).defect y y := by
  rw [CylinderPhysicalModel.Kc, matching_defect]
  exact PhysicalSubcoreBounds.matching_squares_le (KC) _ _
    (((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
      CylinderPhysicalModel.master_injective).comp CylinderPhysicalModel.before_injective)
    (StructuralCylinderRelations.kc_pair terminal initial seed P E block H hH S hcover C) y

include W in
theorem time_defect_le (y : Data → ℝ) :
    CylinderPhysicalModel.time.defect (y ∘ emb) ≤ (TS).toStarForest.defect y := by
  rw [CylinderPhysicalModel.time, timeStars_defect]
  exact PhysicalSubcoreBounds.time_squares_le (TS) _ _ _
    (((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
      CylinderPhysicalModel.master_injective).comp CylinderPhysicalModel.after_injective)
    (fun e => (StructuralCylinderRelations.time_pairs terminal initial seed P E block H hH S hcover C e).1)
    (fun e => (StructuralCylinderRelations.time_pairs terminal initial seed P E block H hH S hcover C e).2) y

include W in
theorem J_defect_le (y : Data → ℝ) :
    CylinderPhysicalModel.J.defect (y ∘ emb) (y ∘ emb) ≤ (PS).J.defect y y := by
  rw [CylinderPhysicalModel.J, matching_defect]
  exact PhysicalSubcoreBounds.matching_squares_le (PS).J _ _
    ((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
      CylinderPhysicalModel.phaseSource_injective)
    (StructuralCylinderRelations.J_pair terminal initial seed P E block H hH S hcover C W) y

include W in
theorem F_defect_le (y : Data → ℝ) :
    CylinderPhysicalModel.F.defect (y ∘ emb) (y ∘ emb) ≤ (PS).F.defect y y := by
  rw [CylinderPhysicalModel.F, matching_defect]
  exact PhysicalSubcoreBounds.matching_squares_le (PS).F _ _
    ((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
      CylinderPhysicalModel.phaseSource_injective)
    (StructuralCylinderRelations.F_pair terminal initial seed P E block H hH S hcover C W) y

include W in
/-- One actual phase works simultaneously for every module and every
signed weighting; the phase is selected by actual incidences. -/
theorem exists_phase_module_bounds : ∃ phase : Bool, ∀ y : Data → ℝ, ∀ e : Module,
    CylinderPhysicalModel.moduleDefect phase (y ∘ emb) e ≤ D y e := by
  obtain ⟨phase, hp⟩ := StructuralCylinderRelations.exists_phase terminal initial seed P E block H hH S hcover C W
  refine ⟨phase, fun y e => ?_⟩
  have hG : (if phase then CylinderPhysicalModel.F.defect (y ∘ emb) (y ∘ emb)
      else CylinderPhysicalModel.J.defect (y ∘ emb) (y ∘ emb)) ≤ (PS).G.defect y y := by
    cases phase <;>
      simp only [Bool.false_eq_true, ite_true] at hp ⊢
    · rw [CylinderPhysicalModel.J, matching_defect]
      exact PhysicalSubcoreBounds.matching_squares_le (PS).G _ _
        ((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
          CylinderPhysicalModel.phaseSource_injective) hp y
    · rw [CylinderPhysicalModel.F, matching_defect]
      exact PhysicalSubcoreBounds.matching_squares_le (PS).G _ _
        ((embedding_injective terminal initial seed P E block H hH S hcover C W).comp
          CylinderPhysicalModel.phaseSource_injective) hp y
  fin_cases e
  · exact jc_defect_le terminal initial seed P E block H hH S hcover C W y
  · exact rc_defect_le terminal initial seed P E block H hH S hcover C W y
  · exact kc_defect_le terminal initial seed P E block H hH S hcover C W y
  · exact time_defect_le terminal initial seed P E block H hH S hcover C W y
  · exact J_defect_le terminal initial seed P E block H hH S hcover C W y
  · exact F_defect_le terminal initial seed P E block H hH S hcover C W y
  · exact hG

end TuranUniversality.StructuralThree.StructuralCylinderDefect
