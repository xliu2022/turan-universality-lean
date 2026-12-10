module

public import TuranUniversality.StructuralThree.CylinderPhaseLegality
public import TuranUniversality.StructuralThree.SaturatedReservoirExtension

@[expose] public section

/-! # Physical incidences stay in the core after adding isolated reservoirs -/

noncomputable section

namespace TuranUniversality.StructuralThree.CylinderReservoirLegality

open Weighted CompletedPhysicalRelations CylinderPhysicalModel CylinderPhysicalTyping
open DecodedGuardedPatterns DecodedMatchingCatalogue

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

universe u v w
variable {State : Type u} [Fintype State] [DecidableEq State]
variable {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
variable {Extra : Type w} [Fintype Extra] [DecidableEq Extra]

def coreMaster (c : Cell H W) : Vertex H W ⊕ Extra := .inl (master c)
def coreHorizontal (c : Cell H W) : Vertex H W ⊕ Extra := .inl (horizontal c)
def coreOutput (c : Event H W) : Vertex H W ⊕ Extra := .inl (output c)
def corePhaseSource (i : Fin 2) : Vertex H W ⊕ Extra := .inl (phaseSource i)
def corePhasePort (i : Fin 2) : Vertex H W ⊕ Extra := .inl (phasePort i)
def corePayload : Vertex H W ⊕ Extra := .inl payload

omit [NeZero W] [Fintype Extra] [DecidableEq Extra] in
theorem coreMaster_injective : Function.Injective (@coreMaster H W Extra) :=
  Sum.inl_injective.comp master_injective
omit [NeZero W] [Fintype Extra] [DecidableEq Extra] in
theorem coreHorizontal_injective : Function.Injective (@coreHorizontal H W Extra) :=
  Sum.inl_injective.comp horizontal_injective
omit [NeZero W] [Fintype Extra] [DecidableEq Extra] in
theorem coreOutput_injective : Function.Injective (@coreOutput H W Extra) :=
  Sum.inl_injective.comp output_injective
omit [Fintype Extra] [DecidableEq Extra] in
theorem corePhaseSource_injective : Function.Injective (@corePhaseSource H W _ Extra) :=
  Sum.inl_injective.comp phaseSource_injective
omit [NeZero W] [Fintype Extra] [DecidableEq Extra] in
theorem corePhasePort_injective : Function.Injective (@corePhasePort H W Extra) :=
  Sum.inl_injective.comp phasePort_injective

variable (L : Labeling terminal initial seedFlag H W)
variable {Roots : Type v} [Fintype Roots] [DecidableEq Roots]
variable (S : ScalarData Roots (StructuralPhysicalTypes.Kind State terminal) (Fin 7))
variable (hmodules : ∀ e, S.modules e = StructuralPhysicalTypes.modules terminal initial seedFlag e)
variable (phase : Bool) (inner : RGraph (Vertex H W) 3)
variable (extraKind : Extra → StructuralPhysicalTypes.Kind State terminal)
variable (hq : 0 < Fintype.card Roots)

local notation "G" => SaturatedPresentation.graph
  (SaturatedReservoirExtension.presentation (Labeling.presentation L S hmodules phase inner) extraKind)
local notation "E" => codePairs S.codes

def kind : Vertex H W ⊕ Extra → StructuralPhysicalTypes.Kind State terminal := Sum.elim L.kind extraKind

include hq

theorem graph_declared (a : Vertex H W ⊕ Extra) :
    GuardedRootCode.candidates E G a = {kind L extraKind a} :=
  (SaturatedReservoirExtension.presentation (L.presentation S hmodules phase inner) extraKind).graph_declared hq a

theorem declaredIn_iff (K : Finset (StructuralPhysicalTypes.Kind State terminal)) (a : Vertex H W ⊕ Extra) :
    DeclaredIn E G K a ↔ kind L extraKind a ∈ K := by
  simp [DeclaredIn, graph_declared L S hmodules phase inner extraKind hq]

theorem kind_eq_of_declared {a : Vertex H W ⊕ Extra}
    {k : StructuralPhysicalTypes.Kind State terminal}
    (h : GuardedRootCode.candidates E G a = {k}) : kind L extraKind a = k := by
  rw [graph_declared L S hmodules phase inner extraKind hq] at h
  exact Finset.singleton_inj.mp h

theorem cross_incidence (e : Fin 7) {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.modules terminal initial seedFlag e).leftTypes a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.modules terminal initial seedFlag e).rightTypes b)
    (hr : Relation S.rootBlock G (some e) a b) :
    ∃ x y : Vertex H W, a = .inl x ∧ b = .inl y ∧ (x,y) ∈ (L.relation phase e).incidence := by
  have ha' := (declaredIn_iff L S hmodules phase inner extraKind hq _ a).mp ha
  have hb' := (declaredIn_iff L S hmodules phase inner extraKind hq _ b).mp hb
  rw [← hmodules e] at ha' hb'
  have hp := (SaturatedReservoirExtension.presentation
    (L.presentation S hmodules phase inner) extraKind).relation_incidence e ha' hb' hr
  obtain ⟨x,y,hax,hby,hxy⟩ :=
    (SaturatedReservoirExtension.incidence_iff (L.presentation S hmodules phase inner) extraKind e a b).mp hp
  exact ⟨x,y,hax,hby,by simpa only [L.presentation_incidence] using hxy⟩

theorem jc_of_relation {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.masters terminal) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.horizontals terminal) b)
    (hr : Relation S.rootBlock G (some 0) a b) :
    ∃ c : Cell H W, a = coreMaster c ∧ b = coreHorizontal c := by
  classical
  have hp := cross_incidence L S hmodules phase inner extraKind hq 0
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  obtain ⟨x,y,hax,hby,hp⟩ := hp
  simp only [L.relation_incidence, ↓reduceIte] at hp
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp hp
  exact ⟨c, hax.trans (congrArg Sum.inl (congrArg Prod.fst he).symm),
    hby.trans (congrArg Sum.inl (congrArg Prod.snd he).symm)⟩

theorem rc_of_relation {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.horizontals terminal) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.masters terminal) b)
    (hr : Relation S.rootBlock G (some 1) a b) :
    ∃ c : Cell H W, a = coreHorizontal c ∧ b = coreMaster (next c) := by
  classical
  have hp := cross_incidence L S hmodules phase inner extraKind hq 1
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  obtain ⟨x,y,hax,hby,hp⟩ := hp
  simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp hp
  exact ⟨c, hax.trans (congrArg Sum.inl (congrArg Prod.fst he).symm),
    hby.trans (congrArg Sum.inl (congrArg Prod.snd he).symm)⟩

theorem kc_of_relation {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.nonterminalMasters terminal) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.outputs terminal) b)
    (hr : Relation S.rootBlock G (some 2) a b) :
    ∃ c : Event H W, a = coreMaster (before c) ∧ b = coreOutput c := by
  classical
  have hp := cross_incidence L S hmodules phase inner extraKind hq 2
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  obtain ⟨x,y,hax,hby,hp⟩ := hp
  simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  obtain ⟨c, _, he⟩ := Finset.mem_image.mp hp
  exact ⟨c, hax.trans (congrArg Sum.inl (congrArg Prod.fst he).symm),
    hby.trans (congrArg Sum.inl (congrArg Prod.snd he).symm)⟩

theorem time_of_relation {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.timeHorizontals terminal ∪ StructuralPhysicalTypes.outputs terminal) b)
    (hr : Relation S.rootBlock G (some 3) a b) :
    ∃ c : Event H W, a = coreMaster (after c) ∧ (b = coreHorizontal (before c) ∨ b = coreOutput c) := by
  classical
  have hp := cross_incidence L S hmodules phase inner extraKind hq 3
    (by simpa [StructuralPhysicalTypes.modules] using ha)
    (by simpa [StructuralPhysicalTypes.modules] using hb) hr
  obtain ⟨x,y,hax,hby,hp⟩ := hp
  simp only [L.relation_incidence, Fin.reduceEq, ↓reduceIte] at hp
  change (x,y) ∈ Finset.univ.biUnion (fun c : Event H W =>
    ({master (after c)} : Finset (Vertex H W)) ×ˢ {horizontal (before c), output c}) at hp
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
  refine ⟨c, hax.trans (congrArg Sum.inl (Finset.mem_singleton.mp (Finset.mem_product.mp hc).1)), ?_⟩
  have hleaf : y = horizontal (before c) ∨ y = output c := by
    simpa using (Finset.mem_product.mp hc).2
  rcases hleaf with h | h
  · exact Or.inl (hby.trans (congrArg Sum.inl h))
  · exact Or.inr (hby.trans (congrArg Sum.inl h))

theorem timeH_of_relation {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.timeHorizontals terminal) b)
    (hr : Relation S.rootBlock G (some 3) a b) :
    ∃ c : Event H W, a = coreMaster (after c) ∧ b = coreHorizontal (before c) := by
  obtain ⟨k,hk,hd⟩ := hb
  obtain ⟨c, ha, hb⟩ := time_of_relation L S hmodules phase inner extraKind hq ha
    ⟨k, Finset.mem_union_left _ hk, hd⟩ hr
  rcases hb with hb | hb
  · exact ⟨c,ha,hb⟩
  · have hh := kind_eq_of_declared L S hmodules phase inner extraKind hq hd
    rw [← hh, hb] at hk
    simp [kind, coreOutput, Labeling.kind, output, StructuralPhysicalTypes.timeHorizontals,
      StructuralPhysicalTypes.horizontal, StructuralPhysicalTypes.output] at hk

theorem timeB_of_relation {a b : Vertex H W ⊕ Extra}
    (ha : DeclaredIn E G (StructuralPhysicalTypes.timeCenters terminal initial) a)
    (hb : DeclaredIn E G (StructuralPhysicalTypes.outputs terminal) b)
    (hr : Relation S.rootBlock G (some 3) a b) :
    ∃ c : Event H W, a = coreMaster (after c) ∧ b = coreOutput c := by
  obtain ⟨k,hk,hd⟩ := hb
  obtain ⟨c, ha, hb⟩ := time_of_relation L S hmodules phase inner extraKind hq ha
    ⟨k, Finset.mem_union_right _ hk, hd⟩ hr
  rcases hb with hb | hb
  · have hh := kind_eq_of_declared L S hmodules phase inner extraKind hq hd
    rw [← hh, hb] at hk
    simp [kind, coreHorizontal, Labeling.kind, horizontal, StructuralPhysicalTypes.outputs,
      StructuralPhysicalTypes.horizontal, StructuralPhysicalTypes.output] at hk
  · exact ⟨c,ha,hb⟩

omit hq in
theorem time_same_leaves (c : Event H W) :
    ¬ Relation S.rootBlock G (some 3) (coreHorizontal (before c)) (coreOutput c) := by
  apply (SaturatedReservoirExtension.presentation
    (L.presentation S hmodules phase inner) extraKind).coLeaves_not_relation 3
  apply SaturatedReservoirExtension.coLeaves_inl
  simp only [Labeling.presentation, onModule_coLeaves]
  simp only [Labeling.relation, Fin.reduceEq, ↓reduceDIte, ModuleRelation.coLeaves, timeOn_leaves]
  exact ⟨c, by simp [time, timeStars, pairPartition], by simp [time, timeStars, pairPartition]⟩

end TuranUniversality.StructuralThree.CylinderReservoirLegality
