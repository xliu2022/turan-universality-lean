module

public import TuranUniversality.StructuralThree.TypedModel
public import TuranUniversality.StructuralThree.RootShadow

@[expose] public section

/-! # Actual graph edges and their four rooted link families

These adapters identify the existing rooted-model representation with the
actual graph on `Roots ⊕ Data`. They are shared by code completion and root
block operations; no extra graph or labelled-relation assumptions are added.
-/

namespace TuranUniversality.StructuralThree.ActualRootedLinks

open Weighted

universe u v
variable {Roots : Type u} {Data : Type v} [DecidableEq Roots] [DecidableEq Data]

theorem model_ext (M N : RootedModel Roots Data) (h : M.edges = N.edges) : M = N := by
  cases M
  cases N
  cases h
  rfl

/-- Equality of the four actual link families determines the whole graph. -/
theorem model_ext_of_links (M N : RootedModel Roots Data)
    (h3 : M.rootTriples = N.rootTriples)
    (h2 : ∀ d, M.rootLink d = N.rootLink d)
    (h1 : ∀ i, M.dataLink i = N.dataLink i)
    (h0 : M.dataTriples = N.dataTriples) : M = N := by
  apply model_ext
  apply Finset.Subset.antisymm
  · exact M.edges_subset_of_links N (by rw [h3]) (fun d => by rw [h2 d])
      (fun i => by rw [h1 i]) (by rw [h0])
  · exact N.edges_subset_of_links M (by rw [h3]) (fun d => by rw [h2 d])
      (fun i => by rw [h1 i]) (by rw [h0])

@[simp] theorem mem_toRGraph (M : RootedModel Roots Data)
    (e : Finset (Roots ⊕ Data)) :
    e ∈ M.toRGraph.edges ↔ (e.toLeft, e.toRight) ∈ M.edges := by
  constructor
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    simpa using hp
  · intro he
    exact Finset.mem_image.mpr ⟨(e.toLeft, e.toRight), he, Finset.toLeft_disjSum_toRight⟩

@[simp] theorem mem_ofRGraph (G : RGraph (Roots ⊕ Data) 3)
    (p : Finset Roots) (d : Finset Data) :
    (p, d) ∈ (RootedModel.ofRGraph G).edges ↔ p.disjSum d ∈ G.edges := by
  constructor
  · intro hp
    obtain ⟨e, he, hsplit⟩ := Finset.mem_image.mp hp
    have hs : e.toLeft.disjSum e.toRight = p.disjSum d :=
      congrArg (fun q : Finset Roots × Finset Data => q.1.disjSum q.2) hsplit
    rw [Finset.toLeft_disjSum_toRight] at hs
    exact hs ▸ he
  · intro he
    exact Finset.mem_image.mpr ⟨p.disjSum d, he, by simp⟩

@[simp] theorem ofRGraph_toRGraph (M : RootedModel Roots Data) :
    RootedModel.ofRGraph M.toRGraph = M := by
  apply model_ext
  ext p
  rw [mem_ofRGraph, mem_toRGraph]
  simp

/-- The actual two-root incidence, with no distinctness premise needed. -/
@[simp] theorem rootPair_mem (G : RGraph (Roots ⊕ Data) 3)
    (i j : Roots) (a : Data) :
    {i, j} ∈ (RootedModel.ofRGraph G).rootLink a ↔
      ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  rw [RootedModel.mem_rootLink, mem_ofRGraph]
  have he : ({i, j} : Finset Roots).disjSum ({a} : Finset Data) =
      {Sum.inl i, Sum.inl j, Sum.inr a} := by
    ext v
    cases v <;> simp
  rw [he]

/-- Every one-root data-pair incidence is an actual ordinary graph edge. -/
@[simp] theorem dataPair_mem (G : RGraph (Roots ⊕ Data) 3)
    (i : Roots) (a b : Data) :
    {a, b} ∈ (RootedModel.ofRGraph G).dataLink i ↔
      ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  rw [RootedModel.mem_dataLink, mem_ofRGraph]
  have he : ({i} : Finset Roots).disjSum ({a, b} : Finset Data) =
      {Sum.inl i, Sum.inr a, Sum.inr b} := by
    ext v
    cases v <;> simp
  rw [he]

/-- Outer graphs are exactly those with no data-only triple. -/
theorem isOuter_iff_dataTriples_empty (G : RGraph (Roots ⊕ Data) 3) :
    RootShadow.IsOuter G ↔ (RootedModel.ofRGraph G).dataTriples = ∅ := by
  constructor
  · intro hG
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have he : (∅ : Finset Roots).disjSum d ∈ G.edges :=
      (mem_ofRGraph G ∅ d).mp ((RootedModel.ofRGraph G).mem_dataTriples d |>.mp hd)
    obtain ⟨i, hi⟩ := hG _ he
    simp at hi
  · intro h0 e he
    by_contra hn
    have hleft : e.toLeft = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hn ⟨i, Finset.mem_toLeft.mp hi⟩
    have hm : (e.toLeft, e.toRight) ∈ (RootedModel.ofRGraph G).edges :=
      Finset.mem_image.mpr ⟨e, he, rfl⟩
    rw [hleft] at hm
    have hd := (RootedModel.ofRGraph G).mem_dataTriples e.toRight |>.mpr hm
    rw [h0] at hd
    exact Finset.notMem_empty _ hd

end TuranUniversality.StructuralThree.ActualRootedLinks
