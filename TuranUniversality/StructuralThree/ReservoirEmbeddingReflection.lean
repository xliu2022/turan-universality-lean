module

public import TuranUniversality.StructuralThree.ReservoirEdgeTransport
public import TuranUniversality.StructuralThree.CompletedRolePattern

/-! # Type-preserving reservoir embeddings reflect the complete edge palette -/

@[expose] public section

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
  (hf : ∀ a,k' (f a) = k a) (hinj : Function.Injective f)

include hf hinj in
omit [Fintype Modules] [DecidableEq Modules] in
theorem model_edge_map_iff (p : Finset Roots) (q : Finset (Data ⊕ Extra)) :
    (p,q.image (Sum.map id f)) ∈ (presentation P k').model.edges ↔
      (p,q) ∈ (presentation P k).model.edges := by
  have hi : Function.Injective (Sum.map (id : Data → Data) f) :=
    Function.injective_id.sumMap hinj
  constructor
  · intro h
    change (p,q.image (Sum.map id f)) ∈ (TypedModel.links S.codes (presentation P k').kind
      (presentation P k').dataLink (presentation P k').dataLink_uniform
      (presentation P k').inner).model.edges at h
    change (p,q) ∈ (TypedModel.links S.codes (presentation P k).kind
      (presentation P k).dataLink (presentation P k).dataLink_uniform
      (presentation P k).inner).model.edges
    rw [LinkData.mem_model_edges] at h ⊢
    simp only [TypedModel.links] at h ⊢
    rcases h with ⟨hq,hp⟩ | ⟨a',hq,hp⟩ | ⟨r,hp,hq⟩ | ⟨hp,hq⟩
    · exact Or.inl ⟨Finset.image_eq_empty.mp hq,hp⟩
    · have hc : q.card = 1 := by
        have hh := congrArg Finset.card hq
        simpa only [Finset.card_image_of_injective _ hi,Finset.card_singleton] using hh
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hc
      have he : Sum.map id f a = a' := by simpa only [Finset.image_singleton,Finset.singleton_inj] using hq
      refine Or.inr (Or.inl ⟨a,rfl,?_⟩)
      rw [← he,kind_map P k k' f hf] at hp
      exact hp
    · have hc : q.card = 2 := by
        have hh := (presentation P k').dataLink_uniform r _ hq
        simpa only [Finset.card_image_of_injective _ hi] using hh
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
      refine Or.inr (Or.inr (Or.inl ⟨r,hp,?_⟩))
      apply (dataLink_pair_map_iff P k k' f hf r a b hab (fun h => hab (hi h))).mp
      simpa only [Finset.image_insert,Finset.image_singleton] using hq
    · exact (Finset.notMem_empty _ hq).elim
  · exact model_edge_map P k k' f hf p q hi.injOn

include hf hinj in
omit [Fintype Modules] [DecidableEq Modules] in
theorem graph_edge_map_iff (E : Finset (Roots ⊕ (Data ⊕ Extra))) :
    E.image (Sum.map id (Sum.map id f)) ∈ (presentation P k').graph.edges ↔
      E ∈ (presentation P k).graph.edges := by
  have hi : Function.Injective (Sum.map (id : Roots → Roots) (Sum.map (id : Data → Data) f)) :=
    Function.injective_id.sumMap (Function.injective_id.sumMap hinj)
  constructor
  · intro h
    have h' : E.toLeft.disjSum (E.toRight.image (Sum.map id f)) ∈
        (presentation P k').graph.edges := by
      rw [← image_disjSum f,Finset.toLeft_disjSum_toRight]
      exact h
    have hm := (ActualRootedLinks.mem_toRGraph _ _).mp h'
    have hm' : (E.toLeft,E.toRight.image (Sum.map id f)) ∈ (presentation P k').model.edges := by
      simpa using hm
    exact (ActualRootedLinks.mem_toRGraph _ E).mpr
      ((model_edge_map_iff P k k' f hf hinj E.toLeft E.toRight).mp hm')
  · exact fun h => graph_edge_map P k k' f hf E h hi.injOn

include hf hinj in
omit [Fintype Modules] [DecidableEq Modules] in
theorem graph_inverseImage :
    (presentation P k').graph.inverseImage (Sum.map id (Sum.map id f)) = (presentation P k).graph := by
  ext E
  rw [RGraph.mem_inverseImage,graph_edge_map_iff P k k' f hf hinj]
  exact ⟨And.right,fun h => ⟨(presentation P k).graph.uniform E h,h⟩⟩

/-- Arbitrary finite exterior labels have the same actual finite role
pattern; the auxiliary vertex index is the original exterior vertex. -/
theorem graph_eq_rolePattern :
    (presentation P k).graph = (CompletedRolePattern.pattern P).graph
      (Sum.map id (Sum.map id k)) := by
  let ix : Roots ⊕ (Data ⊕ Extra) → Roots ⊕ (Data ⊕ Extra) := id
  have hh := CompletedRolePattern.graph_eq_pattern P
    (Sum.map id (Sum.map id k)) ix (fun a b h => congrArg Prod.snd h)
  -- The pattern does not depend on which injective reservoir indices are used.
  let g : Extra → Kinds × (Roots ⊕ (Data ⊕ Extra)) := fun a => (k a,Sum.inr (Sum.inr a))
  have hg : ∀ a,(g a).1 = k a := fun _ => rfl
  have hgi : Function.Injective g := by
    intro a b h
    exact Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd h))
  rw [← graph_inverseImage P k Prod.fst g hg hgi]
  have he : (Sum.map id (Sum.map id g)) =
      (fun v => CompletedRolePattern.realize (Sum.map id (Sum.map id k) v) (ix v)) := by
    funext v
    rcases v with r | (d | a) <;> rfl
  rw [he]
  exact hh

end TuranUniversality.StructuralThree.SaturatedReservoirExtension
