module

public import TuranUniversality.StructuralThree.TypedDeclarations
public import TuranUniversality.StructuralThree.ActualCodeCompletion
public import TuranUniversality.StructuralThree.DecodedGuardedPatterns

@[expose] public section

/-! # Reading actual physical incidences from saturated graph edges

An edge between opposite module sides is an actual matching or star
incidence. Same-side completion and the outside baseline cannot produce
such an incidence. These statements apply to arbitrary inner graphs.
-/

namespace TuranUniversality.StructuralThree

open Weighted
open scoped BigOperators

universe u v w t c

namespace ModuleRelation

variable {Data : Type u} {Kinds : Type v} {Components : Type w}
  [DecidableEq Data] [Fintype Kinds] [DecidableEq Kinds] [Fintype Components]
  {I : Finset Data} {M : ModuleData Kinds} {P : TypePartition I Kinds}

def incidence (R : ModuleRelation M P Components) : Finset (Data × Data) :=
  match R with
  | .matching D => D.pairs
  | .time T => T.recorded

def coLeaves (R : ModuleRelation M P Components) (a b : Data) : Prop :=
  match R with
  | .matching _ => False
  | .time T => ∃ k, a ∈ T.leaves.block k ∧ b ∈ T.leaves.block k

theorem incidence_subset (R : ModuleRelation M P Components) :
    R.incidence ⊆ M.leftVertices P ×ˢ M.rightVertices P := by
  cases R with
  | matching D => exact fun p hp => Finset.mem_product.mpr ⟨D.left_mem p hp, D.right_mem p hp⟩
  | time T => exact T.recorded_subset_product

private theorem ordered_of_unordered {X Y : Finset Data} (hXY : Disjoint X Y)
    {Q : Finset (Data × Data)} (hQ : Q ⊆ X ×ˢ Y) {a b : Data}
    (ha : a ∈ X) (hb : b ∈ Y) (h : {a, b} ∈ unorderedPairs Q) : (a, b) ∈ Q := by
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
  have hpa := (Finset.mem_product.mp (hQ hp)).1
  have hpb := (Finset.mem_product.mp (hQ hp)).2
  have ha' : p.1 = a := by
    have hh : p.1 ∈ ({a,b} : Finset Data) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hh with h | h
    · exact h
    · exact False.elim ((pair_endpoints_ne hXY hpa hb) (Finset.mem_singleton.mp h))
  have hb' : p.2 = b := by
    have hh : p.2 ∈ ({a,b} : Finset Data) := by rw [← he]; simp
    rcases Finset.mem_insert.mp hh with h | h
    · exact False.elim ((pair_endpoints_ne hXY ha hpb) h.symm)
    · exact Finset.mem_singleton.mp h
  simpa only [← ha', ← hb', Prod.eta] using hp

theorem cross_pair_incidence (R : ModuleRelation M P Components) {a b : Data}
    (ha : a ∈ M.leftVertices P) (hb : b ∈ M.rightVertices P)
    (h : {a,b} ∈ R.link) : (a,b) ∈ R.incidence := by
  have hd := M.disjoint_left_right P
  have hout : {a,b} ∉ M.outsidePairs P := by
    intro hh
    apply (Finset.mem_sdiff.mp hh).2
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset (Finset.mem_union_left _ ha)
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb)),
       Finset.card_pair (pair_endpoints_ne hd ha hb)⟩
  cases R with
  | matching D =>
    simp only [link, ModuleData.matchedLink, ModuleData.link, Finset.mem_union,
      ModuleData.matchingCore] at h
    rcases h with h | (h | h) | h
    · exact (hout h).elim
    · exact (Finset.disjoint_left.mp hd ((Finset.mem_powersetCard.mp h).1 (by simp)) hb).elim
    · exact (Finset.disjoint_left.mp hd ha ((Finset.mem_powersetCard.mp h).1 (by simp))).elim
    · exact ordered_of_unordered hd (fun p hp =>
        Finset.mem_product.mpr ⟨D.left_mem p hp, D.right_mem p hp⟩) ha hb h
  | time T =>
    simp only [link, ModuleData.timeLink, ModuleData.link, StarForest.pairs,
      Finset.mem_union] at h
    rcases h with h | (h | h) | h
    · exact (hout h).elim
    · exact (Finset.disjoint_left.mp hd ((Finset.mem_powersetCard.mp h).1 (by simp)) hb).elim
    · have hy : a ∈ M.rightVertices P :=
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).1 (by simp)
      exact (Finset.disjoint_left.mp hd ha hy).elim
    · exact ordered_of_unordered hd T.recorded_subset_product ha hb h

theorem link_subset_outside_or_domain (R : ModuleRelation M P Components) :
    R.link ⊆ M.outsidePairs P ∪ (M.domain P).powersetCard 2 := by
  cases R with
  | matching D =>
    exact Finset.union_subset_union_right (M.matchingCore_subset P D)
  | time T => exact Finset.union_subset_union_right T.pairs_subset

theorem coLeaves_not_link (R : ModuleRelation M P Components) {a b : Data}
    (hco : R.coLeaves a b) : {a,b} ∉ R.link := by
  cases R with
  | matching D => exact hco.elim
  | time T =>
    obtain ⟨k, ha, hb⟩ := hco
    have haY := T.leaves.block_subset k ha
    have hbY := T.leaves.block_subset k hb
    intro hp
    have hcard := (ModuleData.timeLink_uniform M P T {a,b} hp)
    simp only [link, ModuleData.timeLink, ModuleData.link, StarForest.pairs,
      Finset.mem_union] at hp
    rcases hp with hout | (hcenter | hcross) | hrecord
    · apply (Finset.mem_sdiff.mp hout).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (Finset.mem_union_right _ haY)
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hbY)), hcard⟩
    · exact Finset.disjoint_left.mp T.disjoint
        ((Finset.mem_powersetCard.mp hcenter).1 (by simp)) haY
    · apply (Finset.mem_sdiff.mp hcross).2
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha
          (Finset.singleton_subset_iff.mpr hb), hcard⟩⟩
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hrecord
      have hc := (Finset.mem_product.mp (T.recorded_subset_product hp)).1
      have hh : p.1 ∈ ({a,b} : Finset Data) := by rw [← he]; simp
      rcases Finset.mem_insert.mp hh with hh | hh
      · exact Finset.disjoint_left.mp T.disjoint (hh ▸ hc) haY
      · exact Finset.disjoint_left.mp T.disjoint (Finset.mem_singleton.mp hh ▸ hc) hbY

end ModuleRelation

namespace SaturatedPresentation

variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  {Data : Type t} {Components : Type c}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  {S : ScalarData Roots Kinds Modules}

def graph (P : SaturatedPresentation S Data Components) : RGraph (Roots ⊕ Data) 3 := P.model.toRGraph

theorem graph_declared (P : SaturatedPresentation S Data Components)
    (hq : 0 < Fintype.card Roots) (a : Data) :
    GuardedRootCode.candidates (codePairs S.codes) P.graph a = {P.kind a} := by
  rw [← ActualCodeCompletion.candidates_bridge, graph, ActualRootedLinks.ofRGraph_toRGraph]
  change CodeCandidates.candidates (CodeCandidates.matchingCode S.codes)
    (P.model.rootLink a) = {P.kind a}
  rw [CodeCandidates.matching_candidates_eq]
  exact P.model_declared hq a

theorem graph_dataLink (P : SaturatedPresentation S Data Components) (r : Roots) :
    (RootedModel.ofRGraph P.graph).dataLink r = P.dataLink r := by
  simp [graph, model, TypedModel.model, TypedModel.links, LinkData.model_dataLink]

theorem relation_incidence (P : SaturatedPresentation S Data Components) (e : Modules) {a b : Data}
    (ha : P.kind a ∈ (S.modules e).leftTypes) (hb : P.kind b ∈ (S.modules e).rightTypes)
    (h : DecodedGuardedPatterns.Relation S.rootBlock P.graph (some e) a b) :
    (a,b) ∈ (P.relation e).incidence := by
  obtain ⟨r, hr, hedge⟩ := h
  have hp := (ActualRootedLinks.dataPair_mem P.graph r a b).mpr hedge
  rw [P.graph_dataLink] at hp
  simp only [dataLink, hr] at hp
  exact (P.relation e).cross_pair_incidence (by simpa [ModuleData.leftVertices] using ha)
    (by simpa [ModuleData.rightVertices] using hb) hp

theorem relation_link (P : SaturatedPresentation S Data Components) (e : Modules) {a b : Data}
    (h : DecodedGuardedPatterns.Relation S.rootBlock P.graph (some e) a b) :
    {a,b} ∈ (P.relation e).link := by
  obtain ⟨r, hr, hedge⟩ := h
  have hp := (ActualRootedLinks.dataPair_mem P.graph r a b).mpr hedge
  rw [P.graph_dataLink] at hp
  simpa only [dataLink, hr] using hp

theorem coLeaves_not_relation (P : SaturatedPresentation S Data Components) (e : Modules) {a b : Data}
    (h : (P.relation e).coLeaves a b) :
    ¬ DecodedGuardedPatterns.Relation S.rootBlock P.graph (some e) a b :=
  fun hr => (P.relation e).coLeaves_not_link h (P.relation_link e hr)

theorem kind_ne_of_cross_pair (P : SaturatedPresentation S Data Components) {a b : Data}
    (hp : {a,b} ∈ (typePartition P.kind).crossPairs) : P.kind a ≠ P.kind b := by
  intro hab
  apply Finset.disjoint_left.mp ((typePartition P.kind).cross_disjoint_within (P.kind a)) hp
  refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hp).1).2⟩
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp
  · simpa using hab.symm

theorem relation_same_kind_domain (P : SaturatedPresentation S Data Components)
    (b : Option Modules) {a c : Data} (hac : P.kind a = P.kind c)
    (hrel : DecodedGuardedPatterns.Relation S.rootBlock P.graph b a c) :
    ∃ e, b = some e ∧ P.kind a ∈ (S.modules e).leftTypes ∪ (S.modules e).rightTypes := by
  obtain ⟨r, hr, hedge⟩ := hrel
  have hp := (ActualRootedLinks.dataPair_mem P.graph r a c).mpr hedge
  rw [P.graph_dataLink] at hp
  cases b with
  | none =>
    simp only [dataLink, hr] at hp
    exact (P.kind_ne_of_cross_pair hp hac).elim
  | some e =>
    simp only [dataLink, hr] at hp
    refine ⟨e, rfl, ?_⟩
    rcases Finset.mem_union.mp ((P.relation e).link_subset_outside_or_domain hp) with ho | hd
    · exact (P.kind_ne_of_cross_pair (Finset.mem_sdiff.mp ho).1 hac).elim
    · have ha := (Finset.mem_powersetCard.mp hd).1 (show a ∈ ({a,c} : Finset Data) by simp)
      simpa [ModuleData.domain, ModuleData.leftVertices, ModuleData.rightVertices] using ha

end SaturatedPresentation

end TuranUniversality.StructuralThree
