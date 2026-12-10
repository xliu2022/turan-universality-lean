module

public import TuranUniversality.StructuralThree.ActualRootedLinks
public import TuranUniversality.StructuralThree.GuardedRootCode

@[expose] public section

/-!
# Actual one-root link union inside each root block

At a root `i`, replace its data-pair link by the union of the old links at
roots in the same block. The other three edge shapes are unchanged. This
constructs an ordinary three-graph on the same vertex carrier.

The existential relation represented by each block, the Boolean root shadow,
all two-root codes, and all data-only edges are unchanged. The operation adds
edges, is idempotent, and does not decrease a nonnegative weighted polynomial.
These are readout preservation statements, with no assertion that adding
edges preserves an arbitrary uncoloured forbidden family.
-/

namespace TuranUniversality.StructuralThree.RootBlockUnion

open Weighted

universe u v w z
variable {Roots : Type u} {Data : Type v} {Blocks : Type w} {Kind : Type z}
  [DecidableEq Roots] [DecidableEq Data] [DecidableEq Blocks]
  [Fintype Roots]

/-- The exact union of old data-pair links in one root block. -/
def blockLink (block : Roots → Blocks) (M : RootedModel Roots Data) (i : Roots) :
    Finset (Finset Data) :=
  (Finset.univ.filter fun j => block j = block i).biUnion M.dataLink

@[simp] theorem mem_blockLink (block : Roots → Blocks) (M : RootedModel Roots Data)
    (i : Roots) (q : Finset Data) :
    q ∈ blockLink block M i ↔ ∃ j, block j = block i ∧ q ∈ M.dataLink j := by
  simp [blockLink]

theorem dataLink_subset_blockLink (block : Roots → Blocks)
    (M : RootedModel Roots Data) (i : Roots) :
    M.dataLink i ⊆ blockLink block M i := by
  intro q hq
  exact (mem_blockLink block M i q).mpr ⟨i, rfl, hq⟩

theorem blockLink_uniform (block : Roots → Blocks) (M : RootedModel Roots Data)
    (i : Roots) (q : Finset Data) (hq : q ∈ blockLink block M i) : q.card = 2 := by
  obtain ⟨j, _, hj⟩ := (mem_blockLink block M i q).mp hq
  exact M.dataLink_uniform j q hj

variable [Fintype Data]

/-- Actual rooted model after unioning only one-root data-pair links. -/
def model (block : Roots → Blocks) (M : RootedModel Roots Data) :
    RootedModel Roots Data :=
  LinkData.model
    { rootTriples := M.rootTriples
      rootLink := M.rootLink
      dataLink := blockLink block M
      dataTriples := M.dataTriples
      rootTriples_uniform := M.rootTriples_uniform
      rootLink_uniform := M.rootLink_uniform
      dataLink_uniform := blockLink_uniform block M
      dataTriples_uniform := M.dataTriples_uniform }

@[simp] theorem model_rootTriples (block : Roots → Blocks) (M : RootedModel Roots Data) :
    (model block M).rootTriples = M.rootTriples := by
  apply LinkData.model_rootTriples

@[simp] theorem model_rootLink (block : Roots → Blocks)
    (M : RootedModel Roots Data) (a : Data) :
    (model block M).rootLink a = M.rootLink a := by
  apply LinkData.model_rootLink

@[simp] theorem model_dataLink (block : Roots → Blocks)
    (M : RootedModel Roots Data) (i : Roots) :
    (model block M).dataLink i = blockLink block M i := by
  apply LinkData.model_dataLink

@[simp] theorem model_dataTriples (block : Roots → Blocks) (M : RootedModel Roots Data) :
    (model block M).dataTriples = M.dataTriples := by
  apply LinkData.model_dataTriples

theorem model_edges_subset (block : Roots → Blocks) (M : RootedModel Roots Data) :
    M.edges ⊆ (model block M).edges := by
  apply M.edges_subset_of_links
  · rw [model_rootTriples]
  · intro a
    rw [model_rootLink]
  · intro i
    rw [model_dataLink]
    exact dataLink_subset_blockLink block M i
  · rw [model_dataTriples]

theorem blockLink_model (block : Roots → Blocks) (M : RootedModel Roots Data) (i : Roots) :
    blockLink block (model block M) i = blockLink block M i := by
  ext q
  simp only [mem_blockLink, model_dataLink]
  constructor
  · rintro ⟨j, hji, k, hkj, hk⟩
    exact ⟨k, hkj.trans hji, hk⟩
  · rintro ⟨j, hji, hj⟩
    exact ⟨i, rfl, j, hji, hj⟩

theorem model_idempotent (block : Roots → Blocks) (M : RootedModel Roots Data) :
    model block (model block M) = model block M := by
  apply ActualRootedLinks.model_ext_of_links
  · simp only [model_rootTriples]
  · intro a
    simp only [model_rootLink]
  · intro i
    simp only [model_dataLink, blockLink_model]
  · simp only [model_dataTriples]

/-- The literal operation on ordinary finite three-graphs. -/
def graph (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3) :
    RGraph (Roots ⊕ Data) 3 :=
  (model block (RootedModel.ofRGraph G)).toRGraph

@[simp] theorem rootTriples_graph (block : Roots → Blocks)
    (G : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (graph block G)).rootTriples =
      (RootedModel.ofRGraph G).rootTriples := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_rootTriples]

@[simp] theorem rootLink_graph (block : Roots → Blocks)
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    (RootedModel.ofRGraph (graph block G)).rootLink a =
      (RootedModel.ofRGraph G).rootLink a := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_rootLink]

@[simp] theorem dataLink_graph (block : Roots → Blocks)
    (G : RGraph (Roots ⊕ Data) 3) (i : Roots) :
    (RootedModel.ofRGraph (graph block G)).dataLink i =
      blockLink block (RootedModel.ofRGraph G) i := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_dataLink]

@[simp] theorem dataTriples_graph (block : Roots → Blocks)
    (G : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (graph block G)).dataTriples =
      (RootedModel.ofRGraph G).dataTriples := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_dataTriples]

theorem edges_subset_graph (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3) :
    G.edges ⊆ (graph block G).edges := by
  have h := (RootedModel.ofRGraph G).toRGraph_edges_mono _
    (model_edges_subset block (RootedModel.ofRGraph G))
  simpa only [RootedModel.toRGraph_ofRGraph, graph] using h

theorem edgePolynomial_le (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (hx : ∀ v, 0 ≤ x v) :
    G.edgePolynomial x ≤ (graph block G).edgePolynomial x :=
  G.edgePolynomial_mono (graph block G) (edges_subset_graph block G) hx

theorem graph_idempotent (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3) :
    graph block (graph block G) = graph block G := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_idempotent]

/-- A new one-root edge exists exactly when there is an old witness in the same block. -/
theorem oneRoot_edge_iff (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (i : Roots) (a b : Data) :
    ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ (graph block G).edges ↔
      ∃ j, block j = block i ∧
        ({Sum.inl j, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  rw [← ActualRootedLinks.dataPair_mem, dataLink_graph, mem_blockLink]
  simp only [ActualRootedLinks.dataPair_mem]

/-- The relation read by choosing any witness root in one named block. -/
def BlockRelation (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (b : Blocks) (a c : Data) : Prop :=
  ∃ i : Roots, block i = b ∧
    ({Sum.inl i, Sum.inr a, Sum.inr c} : Finset (Roots ⊕ Data)) ∈ G.edges

theorem blockRelation_graph (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (b : Blocks) (a c : Data) :
    BlockRelation block (graph block G) b a c ↔ BlockRelation block G b a c := by
  unfold BlockRelation
  simp only [oneRoot_edge_iff]
  constructor
  · rintro ⟨i, hi, j, hji, hj⟩
    exact ⟨j, hji.trans hi, hj⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, i, rfl, he⟩

theorem blockRelation_graph_eq (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3) :
    BlockRelation block (graph block G) = BlockRelation block G := by
  funext b a c
  exact propext (blockRelation_graph block G b a c)

/-- Paths and components in each represented relation are unchanged. -/
theorem blockConnected_graph (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (b : Blocks) (a c : Data) :
    Relation.ReflTransGen (BlockRelation block (graph block G) b) a c ↔
      Relation.ReflTransGen (BlockRelation block G b) a c := by
  rw [blockRelation_graph_eq]

theorem shadow_graph (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (a b : Data) : RootShadow.Adjacent (graph block G) a b ↔ RootShadow.Adjacent G a b := by
  unfold RootShadow.Adjacent
  simp only [oneRoot_edge_iff]
  constructor
  · rintro ⟨i, j, _, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, i, rfl, hi⟩

theorem twoRoot_edge_iff (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (i j : Roots) (a : Data) :
    ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈ (graph block G).edges ↔
      ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  rw [← ActualRootedLinks.rootPair_mem, rootLink_graph, ActualRootedLinks.rootPair_mem]

theorem codeCompatible_graph (block : Roots → Blocks)
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3) (a : Data) (k : Kind) :
    GuardedRootCode.CodeCompatible E (graph block G) a k ↔
      GuardedRootCode.CodeCompatible E G a k := by
  unfold GuardedRootCode.CodeCompatible
  simp only [twoRoot_edge_iff]

theorem candidates_graph [Fintype Kind] [DecidableEq Kind] (block : Roots → Blocks)
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    GuardedRootCode.candidates E (graph block G) a = GuardedRootCode.candidates E G a := by
  classical
  ext k
  simp only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and,
    codeCompatible_graph]

/-- Every data-only edge is literally unchanged. -/
theorem inner_edge_iff (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3)
    (q : Finset Data) :
    (∅ : Finset Roots).disjSum q ∈ (graph block G).edges ↔
      (∅ : Finset Roots).disjSum q ∈ G.edges := by
  rw [← ActualRootedLinks.mem_ofRGraph, ← RootedModel.mem_dataTriples, dataTriples_graph,
    RootedModel.mem_dataTriples, ActualRootedLinks.mem_ofRGraph]

theorem isOuter_graph_iff (block : Roots → Blocks) (G : RGraph (Roots ⊕ Data) 3) :
    RootShadow.IsOuter (graph block G) ↔ RootShadow.IsOuter G := by
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty, dataTriples_graph,
    ActualRootedLinks.isOuter_iff_dataTriples_empty]

end TuranUniversality.StructuralThree.RootBlockUnion
