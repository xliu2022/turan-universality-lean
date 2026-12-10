module

public import TuranUniversality.StructuralThree.SaturatedReservoirEdit
public import TuranUniversality.StructuralThree.ReservoirRolePattern

@[expose] public section

/-! # The original-carrier reservoir is exactly the fixed role pattern -/

namespace TuranUniversality.StructuralThree.SaturatedReservoirEdit

open Weighted

set_option backward.isDefEq.respectTransparency false

variable {Roots Kinds Modules Data Data' : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Data] [DecidableEq Data] [Fintype Data'] [DecidableEq Data']
  (S : ScalarData Roots Kinds Modules)

theorem dataLink_pair_map (kind : Data → Kinds) (kind' : Data' → Kinds)
    (f : Data → Data') (hf : ∀ a, kind' (f a) = kind a)
    (r : Roots) (a b : Data) (hab : a ≠ b) (hab' : f a ≠ f b) :
    {f a,f b} ∈ (presentation S kind').dataLink r ↔
      {a,b} ∈ (presentation S kind).dataLink r := by
  unfold SaturatedPresentation.dataLink
  cases h : S.rootBlock r with
  | none =>
    rw [WeightedPairSemantics.cross_pair_iff _ hab',WeightedPairSemantics.cross_pair_iff _ hab]
    simp only [Finset.mem_univ,true_and,mem_typePartition,presentation,hf]
  | some m =>
    rw [ModuleRelation.link_pair_iff _ hab',ModuleRelation.link_pair_iff _ hab,
      ModuleData.outside_pair_kind_iff _ _ hab',ModuleData.outside_pair_kind_iff _ _ hab]
    simp [presentation,ModuleData.leftVertices,ModuleData.rightVertices,
      ModuleRelation.coLeaves,ModuleRelation.incidence,FiniteReservoirModel.emptyMatching,hf]

theorem dataLink_image_iff (kind : Data → Kinds) (kind' : Data' → Kinds)
    (f : Data → Data') (hf : ∀ a, kind' (f a) = kind a) (hi : Function.Injective f)
    (r : Roots) (q : Finset Data) :
    q.image f ∈ (presentation S kind').dataLink r ↔ q ∈ (presentation S kind).dataLink r := by
  by_cases hq : q.card = 2
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hq
    simp only [Finset.image_insert,Finset.image_singleton]
    exact dataLink_pair_map S kind kind' f hf r a b hab (hi.ne hab)
  · constructor
    · intro h
      have hc := (presentation S kind').dataLink_uniform r _ h
      rw [Finset.card_image_of_injective _ hi] at hc
      exact (hq hc).elim
    · intro h
      exact (hq ((presentation S kind).dataLink_uniform r _ h)).elim

theorem model_edge_map_iff (kind : Data → Kinds) (kind' : Data' → Kinds)
    (f : Data → Data') (hf : ∀ a, kind' (f a) = kind a) (hi : Function.Injective f)
    (p : Finset Roots) (q : Finset Data) :
    (p,q.image f) ∈ (presentation S kind').model.edges ↔
      (p,q) ∈ (presentation S kind).model.edges := by
  have hsingle :
      (∃ b, q.image f = {b} ∧ p ∈ codePairs S.codes (kind' b)) ↔
      (∃ a, q = {a} ∧ p ∈ codePairs S.codes (kind a)) := by
    constructor
    · rintro ⟨b,hq,hp⟩
      have hb : b ∈ q.image f := by rw [hq]; simp
      obtain ⟨a,ha,hab⟩ := Finset.mem_image.mp hb
      refine ⟨a,?_,?_⟩
      · apply (Finset.image_inj hi).mp
        simpa only [Finset.image_singleton,hab] using hq
      · simpa only [← hab,hf] using hp
    · rintro ⟨a,rfl,hp⟩
      exact ⟨f a,by simp,by simpa only [hf] using hp⟩
  change (p,q.image f) ∈ (TypedModel.links S.codes kind'
      (presentation S kind').dataLink (presentation S kind').dataLink_uniform
      (presentation S kind').inner).model.edges ↔
    (p,q) ∈ (TypedModel.links S.codes kind
      (presentation S kind).dataLink (presentation S kind).dataLink_uniform
      (presentation S kind).inner).model.edges
  simp only [LinkData.mem_model_edges,TypedModel.links]
  simp only [hsingle,Finset.image_eq_empty,dataLink_image_iff S kind kind' f hf hi]
  simp only [presentation,Finset.notMem_empty,and_false,or_false]

theorem graph_eq_inverseImage (kind : Data → Kinds) (kind' : Data' → Kinds)
    (f : Data → Data') (hf : ∀ a, kind' (f a) = kind a) (hi : Function.Injective f) :
    (presentation S kind').graph.inverseImage (Sum.map id f) = (presentation S kind).graph := by
  have himage (E : Finset (Roots ⊕ Data)) :
      ((E.image (Sum.map (id : Roots → Roots) f)).toLeft,
       (E.image (Sum.map (id : Roots → Roots) f)).toRight) = (E.toLeft,E.toRight.image f) := by
    ext a <;> simp
  ext E
  rw [RGraph.mem_inverseImage]
  change (E.card = 3 ∧ _ ∈ (presentation S kind').model.toRGraph.edges) ↔
    E ∈ (presentation S kind).model.toRGraph.edges
  rw [ActualRootedLinks.mem_toRGraph,ActualRootedLinks.mem_toRGraph,himage,
    model_edge_map_iff S kind kind' f hf hi]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    have hc := (presentation S kind).model.uniform (E.toLeft,E.toRight) h
    simpa only [← Finset.card_disjSum,Finset.toLeft_disjSum_toRight] using hc

def role (kind : Data → Kinds) : Roots ⊕ Data → Roots ⊕ Kinds := Sum.map id kind

variable [Fintype Modules] [DecidableEq Modules]

theorem graph_eq_pattern (kind : Data → Kinds) :
    (presentation S kind).graph = (ReservoirRolePattern.pattern S).graph (role kind) := by
  let f : Data → Kinds × (Roots ⊕ Data) := fun a => (kind a,Sum.inr a)
  have hi : Function.Injective f := by
    intro a b h
    exact Sum.inr.inj (congrArg (fun z : Kinds × (Roots ⊕ Data) => z.2) h)
  have he := graph_eq_inverseImage S kind Prod.fst f (fun _ => rfl) hi
  have hpat := ReservoirRolePattern.graph_eq_pattern S (role kind) id
    (fun a b h => congrArg Prod.snd h)
  have hmap : (Sum.map (id : Roots → Roots) f) =
      (fun v => ReservoirRolePattern.realize (role kind v) (id v)) := by
    funext v
    cases v <;> rfl
  rw [hmap] at he
  exact he.symm.trans hpat

end TuranUniversality.StructuralThree.SaturatedReservoirEdit
