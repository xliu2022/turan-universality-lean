module

public import TuranUniversality.StructuralThree.CylinderPhysicalTyping
public import TuranUniversality.StructuralThree.CompletedCrossTerms

@[expose] public section

/-! # A saturated presentation of the actual labelled physical cylinder

The fixed seven module domains are identified with the constructed
matching and time-star domains. In particular, the presentation's total
defect is the actual defect already used in the uniform oscillation proof.
-/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CompletedPhysicalRelations CylinderPhysicalModel
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

universe u v

def matchingOn {V : Type*} [DecidableEq V] {X Y X' Y' : Finset V}
    (hX : X = X') (hY : Y = Y') (D : PartialMatching X Y) : PartialMatching X' Y' := by
  subst X' Y'
  exact D

@[simp] theorem matchingOn_defect {V : Type*} [DecidableEq V] {X Y X' Y' : Finset V}
    (hX : X = X') (hY : Y = Y') (D : PartialMatching X Y) (x : V → ℝ) :
    (matchingOn hX hY D).defect x x = D.defect x x := by
  subst X' Y'
  rfl

def timeOn {V C : Type*} [DecidableEq V] [Fintype C] {X Y X' Y' : Finset V}
    (hX : X = X') (hY : Y = Y') (D : StarForest X Y C) : StarForest X' Y' C := by
  subst X' Y'
  exact D

@[simp] theorem timeOn_defect {V C : Type*} [DecidableEq V] [Fintype C] {X Y X' Y' : Finset V}
    (hX : X = X') (hY : Y = Y') (D : StarForest X Y C) (x : V → ℝ) :
    (timeOn hX hY D).defect x = D.defect x := by
  subst X' Y'
  rfl

theorem image_comp_surjective {I V : Type*} [Fintype I] [DecidableEq V]
    (f : I → V) (σ : I → I) (hσ : Function.Surjective σ) : image (fun i => f (σ i)) = image f := by
  ext v
  simp only [image, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨σ i, hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := hσ i
    exact ⟨j, hi⟩

variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

def leftDomain (e : Fin 7) : Finset (Vertex H W) :=
  if e = 0 then image master else if e = 1 then image horizontal else
  if e = 2 then image (fun c : Event H W => master (before c)) else
  if e = 3 then image (fun c : Event H W => master (after c)) else image phaseSource

def rightDomain (e : Fin 7) : Finset (Vertex H W) :=
  if e = 0 then image horizontal else if e = 1 then image master else
  if e = 2 then image output else
  if e = 3 then image (fun c : Event H W => horizontal (before c)) ∪ image output else image phasePort

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)

theorem left_domain (e : Fin 7) :
    (StructuralPhysicalTypes.modules terminal initial seedFlag e).leftVertices (typePartition L.kind) =
      leftDomain e := by
  fin_cases e <;> simp [StructuralPhysicalTypes.modules, ModuleData.leftVertices, leftDomain,
    L.master_domain, L.horizontal_domain, L.nonterminal_master_domain, L.time_center_domain,
    L.phase_source_domain]

theorem right_domain (e : Fin 7) :
    (StructuralPhysicalTypes.modules terminal initial seedFlag e).rightVertices (typePartition L.kind) =
      rightDomain e := by
  fin_cases e <;> simp [StructuralPhysicalTypes.modules, ModuleData.rightVertices, rightDomain,
    verticesOfTypes_union, L.master_domain, L.horizontal_domain, L.output_domain,
    L.time_horizontal_domain, L.phase_port_domain]

theorem next_master_image : image (fun c : Cell H W => master (next c)) = image master :=
  image_comp_surjective master next (Finite.surjective_of_injective next_injective)

omit [NeZero W] in
theorem alternate_phase_image : image (fun i : Fin 2 => @phasePort H W (i + 1)) = image phasePort :=
  image_comp_surjective phasePort (fun i : Fin 2 => i + 1)
    (Equiv.addRight (1 : Fin 2)).surjective

def relation (phase : Bool) (e : Fin 7) :
    ModuleRelation (StructuralPhysicalTypes.modules terminal initial seedFlag e)
      (typePartition L.kind) (Event H W) := by
  by_cases h0 : e = 0
  · subst e
    exact .matching (matchingOn (by simpa [leftDomain] using (L.left_domain 0).symm)
      (by simpa [rightDomain] using (L.right_domain 0).symm) Jc)
  by_cases h1 : e = 1
  · subst e
    exact .matching (matchingOn (by simpa [leftDomain] using (L.left_domain 1).symm)
      (next_master_image.trans (by simpa [rightDomain] using (L.right_domain 1).symm)) Rc)
  by_cases h2 : e = 2
  · subst e
    exact .matching (matchingOn (by simpa [leftDomain] using (L.left_domain 2).symm)
      (by simpa [rightDomain] using (L.right_domain 2).symm) Kc)
  by_cases h3 : e = 3
  · subst e
    exact .time (timeOn (by simpa [leftDomain] using (L.left_domain 3).symm)
      (by simpa [rightDomain] using (L.right_domain 3).symm) time)
  by_cases h4 : e = 4
  · subst e
    exact .matching (matchingOn (by simpa [leftDomain] using (L.left_domain 4).symm)
      (by simpa [rightDomain] using (L.right_domain 4).symm) J)
  by_cases h5 : e = 5
  · subst e
    exact .matching (matchingOn (by simpa [leftDomain] using (L.left_domain 5).symm)
      (alternate_phase_image.trans (by simpa [rightDomain] using (L.right_domain 5).symm)) F)
  have h6 : e = 6 := by omega
  subst e
  exact if phase then
    .matching (matchingOn (by simpa [leftDomain] using (L.left_domain 6).symm)
      (alternate_phase_image.trans (by simpa [rightDomain] using (L.right_domain 6).symm)) F)
    else .matching (matchingOn (by simpa [leftDomain] using (L.left_domain 6).symm)
      (by simpa [rightDomain] using (L.right_domain 6).symm) J)

theorem relation_defect (phase : Bool) (x : Vertex H W → ℝ) (e : Fin 7) :
    (L.relation phase e).defect x =
      if e = 0 then Jc.defect x x else if e = 1 then Rc.defect x x else
      if e = 2 then Kc.defect x x else if e = 3 then time.defect x else
      if e = 4 then J.defect x x else if e = 5 then F.defect x x else
      if phase then F.defect x x else J.defect x x := by
  fin_cases e <;> cases phase <;>
    simp [relation, ModuleRelation.defect]

theorem relation_profile_zero (phase : Bool) (e : Fin 7) :
    (L.relation phase e).defect profile = 0 := by
  rw [L.relation_defect]
  simp [Jc_profile_zero, Rc_profile_zero, Kc_profile_zero, time_profile_zero,
    J_profile_zero, F_profile_zero]

theorem sum_relation_defect (phase : Bool) (x : Vertex H W → ℝ) :
    (∑ e, (L.relation phase e).defect x) = defect phase x := by
  simp_rw [L.relation_defect]
  rw [Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, defect]
  ring

end Labeling

def onModule {V K C : Type*} [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype C]
    {I : Finset V} {M N : ModuleData K} {P : TypePartition I K}
    (h : M = N) (R : ModuleRelation N P C) : ModuleRelation M P C := h.symm ▸ R

@[simp] theorem onModule_defect {V K C : Type*} [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype C]
    {I : Finset V} {M N : ModuleData K} {P : TypePartition I K}
    (h : M = N) (R : ModuleRelation N P C) (x : V → ℝ) :
    (onModule h R).defect x = R.defect x := by subst N; rfl

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)
variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)

def presentation (phase : Bool) (inner : RGraph (Vertex H W) 3) :
    SaturatedPresentation S (Vertex H W) (Event H W) where
  kind := L.kind
  relation e := onModule (hmodules e) (L.relation phase e)
  inner := inner

theorem presentation_profile_zero (phase : Bool) (inner : RGraph (Vertex H W) 3) (e : Fin 7) :
    ((L.presentation S hmodules phase inner).relation e).defect profile = 0 := by
  simpa [presentation] using L.relation_profile_zero phase e

theorem presentation_totalDefect (phase : Bool) (inner : RGraph (Vertex H W) 3)
    (x : Vertex H W → ℝ) :
    CompletedProfile.totalDefect (L.presentation S hmodules phase inner) x = defect phase x := by
  simpa [CompletedProfile.totalDefect, presentation] using L.sum_relation_defect phase x

theorem presentation_oscillation (phase : Bool) (inner : RGraph (Vertex H W) 3)
    (hWH : W ≤ H) (x : Vertex H W → ℝ) (v : Vertex H W) :
    (x v / profile v - x payload) ^ 2 ≤
      32 * CompletedProfile.totalDefect (L.presentation S hmodules phase inner) x := by
  rw [L.presentation_totalDefect]
  exact oscillation phase hWH x v

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
