module

public import TuranUniversality.StructuralThree.FiniteReservoirModel
public import TuranUniversality.StructuralThree.ReservoirPairTransport

@[expose] public section

/-! # Empty physical relations on any finite type fibers -/

namespace TuranUniversality.StructuralThree.ReservoirTypeTransport

open Weighted

set_option backward.isDefEq.respectTransparency false

variable {Roots Kinds Modules V W : Type*}
  [Fintype Roots] [DecidableEq Roots] [Fintype Kinds] [DecidableEq Kinds]
  [Fintype Modules] [DecidableEq Modules]
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def presentation (S : ScalarData Roots Kinds Modules) (V : Type*)
    [Fintype V] [DecidableEq V] : SaturatedPresentation S (Kinds × V) Unit where
  kind := Prod.fst
  relation e := .matching (FiniteReservoirModel.emptyMatching
    ((S.modules e).leftVertices (typePartition Prod.fst))
    ((S.modules e).rightVertices (typePartition Prod.fst)))
  inner := ⟨∅,by simp⟩

def graph (S : ScalarData Roots Kinds Modules) (V : Type*)
    [Fintype V] [DecidableEq V] : RGraph (Roots ⊕ (Kinds × V)) 3 :=
  (presentation S V).graph

theorem graph_fin (S : ScalarData Roots Kinds Modules) (n : ℕ) :
    graph S (Fin n) = FiniteReservoirModel.graph S n := rfl

theorem dataLink_pair_map (S : ScalarData Roots Kinds Modules)
    (f : Kinds × V → Kinds × W) (hf : ∀ a, (f a).1 = a.1)
    (r : Roots) (a b : Kinds × V) (hab : a ≠ b) (hab' : f a ≠ f b) :
    {f a,f b} ∈ (presentation S W).dataLink r ↔
      {a,b} ∈ (presentation S V).dataLink r := by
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

theorem graph_edge_map (S : ScalarData Roots Kinds Modules)
    (f : Kinds × V → Kinds × W) (hf : ∀ a, (f a).1 = a.1)
    (E : Finset (Roots ⊕ (Kinds × V))) (hE : E ∈ (graph S V).edges)
    (hi : Set.InjOn (Sum.map (id : Roots → Roots) f) (↑E : Set (Roots ⊕ (Kinds × V)))) :
    E.image (Sum.map id f) ∈ (graph S W).edges := by
  have he := (ActualRootedLinks.mem_toRGraph _ E).mp hE
  change (E.toLeft,E.toRight) ∈ (TypedModel.links S.codes Prod.fst
    (presentation S V).dataLink (presentation S V).dataLink_uniform
    (presentation S V).inner).model.edges at he
  rw [LinkData.mem_model_edges] at he
  have hout : (E.toLeft,E.toRight.image f) ∈ (presentation S W).model.edges := by
    change (E.toLeft,E.toRight.image f) ∈ (TypedModel.links S.codes Prod.fst
      (presentation S W).dataLink (presentation S W).dataLink_uniform
      (presentation S W).inner).model.edges
    rw [LinkData.mem_model_edges]
    simp only [TypedModel.links] at he ⊢
    rcases he with ⟨hq,hp⟩ | ⟨a,hq,hp⟩ | ⟨r,hp,hq⟩ | ⟨hp,hq⟩
    · exact Or.inl ⟨by simp [hq],hp⟩
    · exact Or.inr (Or.inl ⟨f a,by simp [hq],by simpa only [hf] using hp⟩)
    · obtain ⟨a,b,hab,hpair⟩ := Finset.card_eq_two.mp ((presentation S V).dataLink_uniform r _ hq)
      have hab' : f a ≠ f b := by
        intro hh
        apply hab
        exact Sum.inr.inj (hi (Finset.mem_toRight.mp (by rw [hpair]; simp))
          (Finset.mem_toRight.mp (by rw [hpair]; simp)) (congrArg Sum.inr hh))
      have hlink := (dataLink_pair_map S f hf r a b hab hab').mpr (hpair ▸ hq)
      refine Or.inr (Or.inr (Or.inl ⟨r,hp,?_⟩))
      simpa only [hpair,Finset.image_insert,Finset.image_singleton] using hlink
    · exact False.elim (Finset.notMem_empty _ hq)
  apply (ActualRootedLinks.mem_toRGraph _ _).mpr
  convert hout using 1 <;> ext a <;> simp

end TuranUniversality.StructuralThree.ReservoirTypeTransport
