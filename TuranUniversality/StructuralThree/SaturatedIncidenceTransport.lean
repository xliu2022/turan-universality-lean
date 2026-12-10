module

public import TuranUniversality.StructuralThree.ModuleIncidenceTransport
public import TuranUniversality.StructuralThree.RootedDataEmbedding

@[expose] public section

/-! # Complete saturated outer palettes from types and sparse incidences

All roots remain fixed.  The result transports every actual edge, not
only the support of a weighted shadow kernel.  The empty-inner premises
are discharged by the canonical core-and-reservoir constructions.
-/

namespace TuranUniversality.StructuralThree.SaturatedIncidenceTransport

open Weighted PhysicalIncidenceDegrees

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

universe u v w t t' c c'
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  {Data : Type t} {Data' : Type t'} {Components : Type c} {Components' : Type c'}
  [Fintype Data] [DecidableEq Data] [Fintype Data'] [DecidableEq Data']
  [Fintype Components] [Fintype Components'] {S : ScalarData Roots Kinds Modules}
  (P : SaturatedPresentation S Data Components) (Q : SaturatedPresentation S Data' Components')
  (f : Data ≃ Data') (hk : ∀ a,Q.kind (f a) = P.kind a)
  (hinc : ∀ e a b,(f a,f b) ∈ (Q.relation e).incidence ↔ (a,b) ∈ (P.relation e).incidence)

include hk hinc in
theorem dataLink_pair_map_iff (r : Roots) (a b : Data) (hab : a ≠ b) :
    {f a,f b} ∈ Q.dataLink r ↔ {a,b} ∈ P.dataLink r := by
  unfold SaturatedPresentation.dataLink
  cases h : S.rootBlock r with
  | none =>
    rw [WeightedPairSemantics.cross_pair_iff _ (fun h => hab (f.injective h)),
      WeightedPairSemantics.cross_pair_iff _ hab]
    simp only [Finset.mem_univ,true_and,mem_typePartition,hk]
  | some e =>
    exact ModuleRelation.link_pair_map_iff P.kind Q.kind (P.relation e) (Q.relation e)
      f hk (hinc e) a b hab

include hk hinc in
theorem model_edge_map_iff (hP : P.inner.edges = ∅) (hQ : Q.inner.edges = ∅)
    (p : Finset Roots) (q : Finset Data) :
    (p,q.image f) ∈ Q.model.edges ↔ (p,q) ∈ P.model.edges := by
  change (p,q.image f) ∈ (TypedModel.links S.codes Q.kind Q.dataLink Q.dataLink_uniform Q.inner).model.edges ↔
    (p,q) ∈ (TypedModel.links S.codes P.kind P.dataLink P.dataLink_uniform P.inner).model.edges
  rw [LinkData.mem_model_edges,LinkData.mem_model_edges]
  simp only [TypedModel.links]
  constructor
  · intro h
    rcases h with ⟨hq,hp⟩ | ⟨a',hq,hp⟩ | ⟨r,hp,hq⟩ | ⟨hp,hq⟩
    · exact Or.inl ⟨Finset.image_eq_empty.mp hq,hp⟩
    · have hc : q.card = 1 := by
        have hh := congrArg Finset.card hq
        simpa only [Finset.card_image_of_injective _ f.injective,Finset.card_singleton] using hh
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
      have he : f a = a' := by simpa only [Finset.image_singleton,Finset.singleton_inj] using hq
      refine Or.inr (Or.inl ⟨a,rfl,?_⟩)
      rw [← he,hk] at hp
      exact hp
    · have hc : q.card = 2 := by
        have hh := Q.dataLink_uniform r _ hq
        simpa only [Finset.card_image_of_injective _ f.injective] using hh
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
      refine Or.inr (Or.inr (Or.inl ⟨r,hp,?_⟩))
      apply (dataLink_pair_map_iff P Q f hk hinc r a b hab).mp
      simpa only [Finset.image_insert,Finset.image_singleton] using hq
    · rw [hQ] at hq
      exact (Finset.notMem_empty _ hq).elim
  · intro h
    rcases h with ⟨hq,hp⟩ | ⟨a,hq,hp⟩ | ⟨r,hp,hq⟩ | ⟨hp,hq⟩
    · exact Or.inl ⟨by simp [hq],hp⟩
    · exact Or.inr (Or.inl ⟨f a,by simp [hq],by simpa only [hk] using hp⟩)
    · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (P.dataLink_uniform r _ hq)
      refine Or.inr (Or.inr (Or.inl ⟨r,hp,?_⟩))
      simpa only [Finset.image_insert,Finset.image_singleton] using
        (dataLink_pair_map_iff P Q f hk hinc r a b hab).mpr hq
    · rw [hP] at hq
      exact (Finset.notMem_empty _ hq).elim

include hk hinc in
theorem graph_edge_map_iff (hP : P.inner.edges = ∅) (hQ : Q.inner.edges = ∅)
    (E : Finset (Roots ⊕ Data)) :
    E.image (Sum.map id f) ∈ Q.graph.edges ↔ E ∈ P.graph.edges := by
  have himage : E.image (Sum.map (id : Roots → Roots) f) = E.toLeft.disjSum (E.toRight.image f) := by
    calc
      E.image (Sum.map id f) = (E.toLeft.disjSum E.toRight).image (Sum.map id f) := by
        rw [Finset.toLeft_disjSum_toRight]
      _ = _ := by ext v; cases v <;> simp
  rw [himage]
  simp only [SaturatedPresentation.graph,ActualRootedLinks.mem_toRGraph,
    Finset.toLeft_disjSum,Finset.toRight_disjSum]
  exact model_edge_map_iff P Q f hk hinc hP hQ E.toLeft E.toRight

include hk hinc in
theorem graph_pullback_eq (hP : P.inner.edges = ∅) (hQ : Q.inner.edges = ∅) :
    Q.graph.pullback (RootedDataEmbedding.embedding f.toEmbedding) = P.graph := by
  rw [← RootedDataEmbedding.graph_eq_pullback]
  ext E
  rw [RootedDataEmbedding.mem_graph]
  exact graph_edge_map_iff P Q f hk hinc hP hQ E

omit hinc in
include hk in
/-- Actual symmetric incidence bits, with actual kinds, suffice to
recover the whole root-fixed outer palette. -/
theorem graph_pullback_eq_of_bits
    (hbit : ∀ e a b,bit (Q.relation e).incidence (f a) (f b) = bit (P.relation e).incidence a b)
    (hP : P.inner.edges = ∅) (hQ : Q.inner.edges = ∅) :
    Q.graph.pullback (RootedDataEmbedding.embedding f.toEmbedding) = P.graph := by
  apply graph_pullback_eq P Q f hk (fun e a b => ?_) hP hQ
  exact ModuleRelation.incidence_map_iff_of_bits P.kind Q.kind (P.relation e) (Q.relation e)
    f hk (hbit e) a b

end TuranUniversality.StructuralThree.SaturatedIncidenceTransport
