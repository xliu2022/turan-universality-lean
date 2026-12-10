module

public import TuranUniversality.StructuralThree.SaturatedIncidenceSemantics

@[expose] public section

/-! # Constructing actual data-pair edges in saturated presentations -/

namespace TuranUniversality.StructuralThree

open Weighted

universe u v w t c

namespace ModuleRelation

variable {Data : Type u} {Kinds : Type v} {Components : Type w}
  [DecidableEq Data] [Fintype Kinds] [DecidableEq Kinds] [Fintype Components]
  {I : Finset Data} {M : ModuleData Kinds} {P : TypePartition I Kinds}

theorem incidence_pair_mem_link (R : ModuleRelation M P Components) {a b : Data}
    (h : (a,b) ∈ R.incidence) : {a,b} ∈ R.link := by
  have hp : {a,b} ∈ unorderedPairs R.incidence :=
    Finset.mem_image.mpr ⟨(a,b),h,rfl⟩
  cases R with
  | matching D =>
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  | time T =>
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hp)

end ModuleRelation

namespace SaturatedPresentation

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type t} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

omit [DecidableEq Roots] in
theorem cross_pair_of_kind_ne (kind : Data → Kinds) {a b : Data} (h : kind a ≠ kind b) :
    {a,b} ∈ (typePartition kind).crossPairs := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (fun he => h (congrArg kind he))⟩, ?_⟩
  intro hm
  obtain ⟨A,_,hA⟩ := Finset.mem_biUnion.mp hm
  have ha := (Finset.mem_powersetCard.mp hA).1 (by simp : a ∈ ({a,b} : Finset Data))
  have hb := (Finset.mem_powersetCard.mp hA).1 (by simp : b ∈ ({a,b} : Finset Data))
  simp only [typePartition, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact h (ha.trans hb.symm)

theorem baseline_pair_edge (P : SaturatedPresentation S Data Components) (r : Roots)
    (hr : S.rootBlock r = none) {a b : Data} (h : P.kind a ≠ P.kind b) :
    {Sum.inl r, Sum.inr a, Sum.inr b} ∈ P.graph.edges := by
  apply (ActualRootedLinks.dataPair_mem P.graph r a b).mp
  rw [P.graph_dataLink, dataLink, hr]
  exact cross_pair_of_kind_ne P.kind h

theorem relation_pair_edge (P : SaturatedPresentation S Data Components) (r : Roots) (e : Modules)
    (hr : S.rootBlock r = some e) {a b : Data} (h : (a,b) ∈ (P.relation e).incidence) :
    {Sum.inl r, Sum.inr a, Sum.inr b} ∈ P.graph.edges := by
  apply (ActualRootedLinks.dataPair_mem P.graph r a b).mp
  rw [P.graph_dataLink, dataLink, hr]
  exact (P.relation e).incidence_pair_mem_link h

end SaturatedPresentation

end TuranUniversality.StructuralThree
