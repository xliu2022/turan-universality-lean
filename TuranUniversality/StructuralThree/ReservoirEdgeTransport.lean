module

public import TuranUniversality.StructuralThree.ReservoirPairTransport

@[expose] public section

/-! # Transport of actual reservoir edges

Reservoir vertices can be renamed separately inside each physical type.
Only injectivity on the particular edge is required; the map may identify
arbitrarily many vertices elsewhere.
-/

namespace TuranUniversality.StructuralThree.SaturatedReservoirExtension

open Weighted

set_option backward.isDefEq.respectTransparency false

universe u v w t c e e'
variable {Roots : Type u} {Kinds : Type v} {Modules : Type w}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  {Data : Type t} {Components : Type c} {Extra : Type e} {Extra' : Type e'}
  [Fintype Data] [DecidableEq Data] [Fintype Components]
  [Fintype Extra] [DecidableEq Extra] [Fintype Extra'] [DecidableEq Extra']
  {S : ScalarData Roots Kinds Modules}
  (P : SaturatedPresentation S Data Components)
  (k : Extra → Kinds) (k' : Extra' → Kinds) (f : Extra → Extra')
  (hf : ∀ a, k' (f a) = k a)

include hf

omit [Fintype Modules] [DecidableEq Modules] in
theorem kind_map (a : Data ⊕ Extra) :
    (presentation P k').kind (Sum.map id f a) = (presentation P k).kind a := by
  cases a with
  | inl d => rfl
  | inr a => exact hf a

omit [Fintype Modules] [DecidableEq Modules] in
theorem dataLink_pair_map_iff (r : Roots) (a b : Data ⊕ Extra)
    (hab : a ≠ b) (hmap : Sum.map id f a ≠ Sum.map id f b) :
    {Sum.map id f a,Sum.map id f b} ∈ (presentation P k').dataLink r ↔
      {a,b} ∈ (presentation P k).dataLink r := by
  unfold SaturatedPresentation.dataLink
  cases h : S.rootBlock r with
  | none =>
    rw [WeightedPairSemantics.cross_pair_iff _ hmap,
      WeightedPairSemantics.cross_pair_iff _ hab]
    simp only [Finset.mem_univ,true_and,mem_typePartition,kind_map P k k' f hf]
  | some m =>
    exact relation_link_map_iff P.kind k (S.modules m) (P.relation m) k' f hf a b hab hmap

omit [Fintype Modules] [DecidableEq Modules] in
theorem dataLink_image (r : Roots) (q : Finset (Data ⊕ Extra))
    (hi : Set.InjOn (Sum.map (id : Data → Data) f) (↑q : Set (Data ⊕ Extra)))
    (hq : q ∈ (presentation P k).dataLink r) :
    q.image (Sum.map id f) ∈ (presentation P k').dataLink r := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp ((presentation P k).dataLink_uniform r q hq)
  have hmap : Sum.map id f a ≠ Sum.map id f b :=
    fun he => hab (hi (by simp) (by simp) he)
  simpa only [Finset.image_insert,Finset.image_singleton] using
    (dataLink_pair_map_iff P k k' f hf r a b hab hmap).mpr hq

omit [Fintype Modules] [DecidableEq Modules] in
theorem model_edge_map (p : Finset Roots) (q : Finset (Data ⊕ Extra))
    (hi : Set.InjOn (Sum.map (id : Data → Data) f) (↑q : Set (Data ⊕ Extra)))
    (h : (p,q) ∈ (presentation P k).model.edges) :
    (p,q.image (Sum.map id f)) ∈ (presentation P k').model.edges := by
  change (p,q) ∈ (TypedModel.links S.codes (presentation P k).kind
    (presentation P k).dataLink (presentation P k).dataLink_uniform
    (presentation P k).inner).model.edges at h
  rw [LinkData.mem_model_edges] at h
  change (p,q.image (Sum.map id f)) ∈ (TypedModel.links S.codes (presentation P k').kind
    (presentation P k').dataLink (presentation P k').dataLink_uniform
    (presentation P k').inner).model.edges
  rw [LinkData.mem_model_edges]
  simp only [TypedModel.links] at h ⊢
  rcases h with ⟨hq,hp⟩ | ⟨a,hq,hp⟩ | ⟨r,hp,hq⟩ | ⟨hp,hq⟩
  · exact Or.inl ⟨by simp [hq],hp⟩
  · refine Or.inr (Or.inl ⟨Sum.map id f a,by simp [hq],?_⟩)
    simpa only [kind_map P k k' f hf] using hp
  · exact Or.inr (Or.inr (Or.inl ⟨r,hp,dataLink_image P k k' f hf r q hi hq⟩))
  · exact False.elim (Finset.notMem_empty _ hq)

omit hf [Fintype Roots] [Fintype Data] [Fintype Extra] [DecidableEq Extra] [Fintype Extra'] in
theorem image_disjSum (p : Finset Roots) (q : Finset (Data ⊕ Extra)) :
    (p.disjSum q).image (Sum.map id (Sum.map id f)) = p.disjSum (q.image (Sum.map id f)) := by
  ext v
  cases v <;> simp

omit [Fintype Modules] [DecidableEq Modules] in
theorem graph_edge_map (E : Finset (Roots ⊕ (Data ⊕ Extra)))
    (hE : E ∈ (presentation P k).graph.edges)
    (hi : Set.InjOn (Sum.map (id : Roots → Roots) (Sum.map (id : Data → Data) f))
      (↑E : Set (Roots ⊕ (Data ⊕ Extra)))) :
    E.image (Sum.map id (Sum.map id f)) ∈ (presentation P k').graph.edges := by
  have he := (ActualRootedLinks.mem_toRGraph _ E).mp hE
  have hq : Set.InjOn (Sum.map (id : Data → Data) f)
      (↑E.toRight : Set (Data ⊕ Extra)) := by
    intro a ha b hb hab
    exact Sum.inr_injective (hi (Finset.mem_toRight.mp ha) (Finset.mem_toRight.mp hb)
      (congrArg Sum.inr hab))
  have hm := model_edge_map P k k' f hf E.toLeft E.toRight hq he
  have hgraph : E.toLeft.disjSum (E.toRight.image (Sum.map id f)) ∈
      (presentation P k').graph.edges := by
    apply (ActualRootedLinks.mem_toRGraph _ _).mpr
    simpa using hm
  rw [← image_disjSum f,Finset.toLeft_disjSum_toRight] at hgraph
  exact hgraph

end TuranUniversality.StructuralThree.SaturatedReservoirExtension
