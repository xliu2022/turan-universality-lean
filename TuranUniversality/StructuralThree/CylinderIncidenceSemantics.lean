module

public import TuranUniversality.StructuralThree.CylinderPhysicalPresentation
public import TuranUniversality.StructuralThree.SaturatedIncidenceSemantics
public import TuranUniversality.StructuralThree.ComputationalSemantics

@[expose] public section

/-! # Exact readback of the cylinder's actual physical incidences -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderPhysicalTyping

open Weighted CompletedPhysicalRelations CylinderPhysicalModel
open DecodedGuardedPatterns DecodedMatchingCatalogue
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v

@[simp] theorem matchingOn_pairs {V : Type*} [DecidableEq V] {X Y X' Y' : Finset V}
    (hX : X = X') (hY : Y = Y') (D : PartialMatching X Y) :
    (matchingOn hX hY D).pairs = D.pairs := by subst X' Y'; rfl

@[simp] theorem timeOn_recorded {V C : Type*} [DecidableEq V] [Fintype C] {X Y X' Y' : Finset V}
    (hX : X = X') (hY : Y = Y') (D : StarForest X Y C) :
    (timeOn hX hY D).recorded = D.recorded := by subst X' Y'; rfl

@[simp] theorem timeOn_leaves {V C : Type*} [DecidableEq V] [Fintype C] {X Y X' Y' : Finset V}
    (hX : X = X') (hY : Y = Y') (D : StarForest X Y C) (k : C) :
    (timeOn hX hY D).leaves.block k = D.leaves.block k := by subst X' Y'; rfl

@[simp] theorem onModule_incidence {V K C : Type*} [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype C]
    {I : Finset V} {M N : ModuleData K} {P : TypePartition I K}
    (h : M = N) (R : ModuleRelation N P C) :
    (onModule h R).incidence = R.incidence := by subst N; rfl

@[simp] theorem onModule_coLeaves {V K C : Type*} [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype C]
    {I : Finset V} {M N : ModuleData K} {P : TypePartition I K}
    (h : M = N) (R : ModuleRelation N P C) (a b : V) :
    (onModule h R).coLeaves a b ↔ R.coLeaves a b := by subst N; rfl

variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]

namespace Labeling

variable (L : Labeling terminal initial seedFlag H W)

theorem relation_incidence (phase : Bool) (e : Fin 7) :
    (L.relation phase e).incidence =
      if e = 0 then Jc.pairs else if e = 1 then Rc.pairs else
      if e = 2 then Kc.pairs else if e = 3 then time.recorded else
      if e = 4 then J.pairs else if e = 5 then F.pairs else
      if phase then F.pairs else J.pairs := by
  fin_cases e <;> cases phase <;> simp [relation, ModuleRelation.incidence]

variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
variable (phase : Bool) (inner : RGraph (Vertex H W) 3)

local notation "G" => SaturatedPresentation.graph (presentation L S hmodules phase inner)
local notation "E" => codePairs S.codes

theorem presentation_incidence (e : Fin 7) :
    ((L.presentation S hmodules phase inner).relation e).incidence = (L.relation phase e).incidence := by simp [presentation]

theorem graph_declared (hq : 0 < Fintype.card Roots) (a : Vertex H W) :
    GuardedRootCode.candidates E G a = {L.kind a} := (L.presentation S hmodules phase inner).graph_declared hq a

theorem declaredIn_iff (hq : 0 < Fintype.card Roots)
    (K : Finset (StructuralPhysicalTypes.Kind State terminal)) (a : Vertex H W) :
    DeclaredIn E G K a ↔ L.kind a ∈ K := by
  simp [DeclaredIn, L.graph_declared S hmodules phase inner hq]

theorem kind_eq_of_declared (hq : 0 < Fintype.card Roots) {a : Vertex H W}
    {k : StructuralPhysicalTypes.Kind State terminal}
    (h : GuardedRootCode.candidates E G a = {k}) : L.kind a = k := by
  rw [L.graph_declared S hmodules phase inner hq] at h
  exact Finset.singleton_inj.mp h

theorem cross_incidence (hq : 0 < Fintype.card Roots) (e : Fin 7) {a b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.modules terminal initial seedFlag e).leftTypes a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.modules terminal initial seedFlag e).rightTypes b)
    (hr : Relation S.rootBlock G (some e) a b) :
    (a,b) ∈ (L.relation phase e).incidence := by
  have ha' := (L.declaredIn_iff S hmodules phase inner hq _ a).mp ha
  have hb' := (L.declaredIn_iff S hmodules phase inner hq _ b).mp hb
  rw [← hmodules e] at ha' hb'
  have hp := (L.presentation S hmodules phase inner).relation_incidence e ha' hb' hr
  rwa [L.presentation_incidence] at hp

theorem jc_of_relation (hq : 0 < Fintype.card Roots) {a b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.masters terminal) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.horizontals terminal) b)
    (hr : Relation S.rootBlock G (some 0) a b) :
    ∃ c : Cell H W, a = master c ∧ b = horizontal c := by
  classical
  have hp := L.cross_incidence S hmodules phase inner hq 0
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  simp only [L.relation_incidence, ↓reduceIte] at hp
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp hp
  exact ⟨c, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem rc_of_relation (hq : 0 < Fintype.card Roots) {a b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.horizontals terminal) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.masters terminal) b)
    (hr : Relation S.rootBlock G (some 1) a b) :
    ∃ c : Cell H W, a = horizontal c ∧ b = master (next c) := by
  classical
  have hp := L.cross_incidence S hmodules phase inner hq 1
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp hp
  exact ⟨c, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem kc_of_relation (hq : 0 < Fintype.card Roots) {a b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.nonterminalMasters terminal) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.outputs terminal) b)
    (hr : Relation S.rootBlock G (some 2) a b) :
    ∃ c : Event H W, a = master (before c) ∧ b = output c := by
  classical
  have hp := L.cross_incidence S hmodules phase inner hq 2
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp hp
  exact ⟨c, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem time_of_relation (hq : 0 < Fintype.card Roots) {a b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.timeHorizontals terminal ∪ StructuralPhysicalTypes.outputs terminal) b)
    (hr : Relation S.rootBlock G (some 3) a b) :
    ∃ c : Event H W, a = master (after c) ∧ (b = horizontal (before c) ∨ b = output c) := by
  classical
  have hp := L.cross_incidence S hmodules phase inner hq 3
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  change (a,b) ∈ Finset.univ.biUnion (fun c : Event H W =>
    ({master (after c)} : Finset (Vertex H W)) ×ˢ {horizontal (before c), output c}) at hp
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
  refine ⟨c, Finset.mem_singleton.mp (Finset.mem_product.mp hc).1, ?_⟩
  simpa using (Finset.mem_product.mp hc).2

theorem timeH_of_relation (hq : 0 < Fintype.card Roots) {a b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.timeHorizontals terminal) b)
    (hr : Relation S.rootBlock G (some 3) a b) :
    ∃ c : Event H W, a = master (after c) ∧ b = horizontal (before c) := by
  obtain ⟨k,hk,hd⟩ := hb
  obtain ⟨c, ha, hb⟩ := L.time_of_relation S hmodules phase inner hq ha
    ⟨k, Finset.mem_union_left _ hk, hd⟩ hr
  rcases hb with hb | hb
  · exact ⟨c,ha,hb⟩
  · have hh := L.kind_eq_of_declared S hmodules phase inner hq hd
    rw [← hh, hb] at hk
    simp [kind, output, StructuralPhysicalTypes.timeHorizontals,
      StructuralPhysicalTypes.horizontal, StructuralPhysicalTypes.output] at hk

theorem timeB_of_relation (hq : 0 < Fintype.card Roots) {a b : Vertex H W}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.outputs terminal) b)
    (hr : Relation S.rootBlock G (some 3) a b) :
    ∃ c : Event H W, a = master (after c) ∧ b = output c := by
  obtain ⟨k,hk,hd⟩ := hb
  obtain ⟨c, ha, hb⟩ := L.time_of_relation S hmodules phase inner hq ha
    ⟨k, Finset.mem_union_right _ hk, hd⟩ hr
  rcases hb with hb | hb
  · have hh := L.kind_eq_of_declared S hmodules phase inner hq hd
    rw [← hh, hb] at hk
    simp [kind, horizontal, StructuralPhysicalTypes.outputs,
      StructuralPhysicalTypes.horizontal, StructuralPhysicalTypes.output] at hk
  · exact ⟨c,ha,hb⟩

theorem time_same_leaves (c : Event H W) :
    ¬ Relation S.rootBlock G (some 3) (horizontal (before c)) (output c) := by
  apply (L.presentation S hmodules phase inner).coLeaves_not_relation 3
  simp only [presentation, onModule_coLeaves]
  simp only [relation, Fin.reduceEq, ↓reduceDIte, ModuleRelation.coLeaves, timeOn_leaves]
  exact ⟨c, by simp [time, timeStars, pairPartition], by simp [time, timeStars, pairPartition]⟩

end Labeling

end TuranUniversality.StructuralThree.CylinderPhysicalTyping
