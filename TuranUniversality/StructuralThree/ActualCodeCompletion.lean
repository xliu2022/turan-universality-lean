module

public import TuranUniversality.StructuralThree.ActualRootedLinks
public import TuranUniversality.StructuralThree.CodeCandidates
public import TuranUniversality.StructuralThree.GuardedRootCode

@[expose] public section

/-! # Completing actual two-root codes without changing their candidates

The existing finite code-intersection operation is applied to the actual
two-root links of an `RGraph`. The other three edge families are retained.
The result adds edges, preserves every candidate set and one-root incidence,
and therefore preserves the Boolean root shadow. This is an incidence-level
operation; it does not assert preservation of arbitrary forbidden patterns.
-/

namespace TuranUniversality.StructuralThree.ActualCodeCompletion

open Weighted

universe u v w
variable {Roots : Type u} {Data : Type v} {Kind : Type w}
  [DecidableEq Roots] [DecidableEq Data]

/-- The literal two-root-edge decoder is the existing root-link subset test. -/
theorem compatible_iff_rootLink_subset
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3)
    (a : Data) (k : Kind) :
    GuardedRootCode.CodeCompatible E G a k ↔
      (RootedModel.ofRGraph G).rootLink a ⊆ E k := by
  constructor
  · intro h p hp
    obtain ⟨i, j, hij, rfl⟩ :=
      Finset.card_eq_two.mp ((RootedModel.ofRGraph G).rootLink_uniform a p hp)
    exact h i j hij ((ActualRootedLinks.rootPair_mem G i j a).mp hp)
  · intro h i j hij he
    exact h ((ActualRootedLinks.rootPair_mem G i j a).mpr he)

variable [Fintype Kind] [DecidableEq Kind]

/-- No new decoder is introduced: the two previously defined candidate sets
agree on the actual graph. -/
theorem candidates_bridge
    (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    CodeCandidates.candidates E ((RootedModel.ofRGraph G).rootLink a) =
      GuardedRootCode.candidates E G a := by
  classical
  ext k
  simp only [CodeCandidates.mem_candidates, GuardedRootCode.candidates,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact (compatible_iff_rootLink_subset E G a k).symm

variable [Fintype Roots] [Fintype Data]

/-- Complete the two-root links, retaining the other three edge shapes. -/
def model (E : Kind → Finset (Finset Roots)) (M : RootedModel Roots Data) :
    RootedModel Roots Data :=
  LinkData.model
    { rootTriples := M.rootTriples
      rootLink := fun a => CodeCandidates.completion (Finset.univ.powersetCard 2)
        E (M.rootLink a)
      dataLink := M.dataLink
      dataTriples := M.dataTriples
      rootTriples_uniform := M.rootTriples_uniform
      rootLink_uniform := fun _ _ hp =>
        (Finset.mem_powersetCard.mp (CodeCandidates.completion_subset _ _ _ hp)).2
      dataLink_uniform := M.dataLink_uniform
      dataTriples_uniform := M.dataTriples_uniform }

/-- For the original matching codes, this is exactly the already-defined
completed rooted model. -/
theorem model_matchingCode (C : CodeSystem Roots Kind) (M : RootedModel Roots Data) :
    model (CodeCandidates.matchingCode C) M = CodeCandidates.completedModel C M := rfl

@[simp] theorem model_rootLink (E : Kind → Finset (Finset Roots))
    (M : RootedModel Roots Data) (a : Data) :
    (model E M).rootLink a = CodeCandidates.completion (Finset.univ.powersetCard 2)
      E (M.rootLink a) := LinkData.model_rootLink _ _

@[simp] theorem model_rootTriples (E : Kind → Finset (Finset Roots))
    (M : RootedModel Roots Data) : (model E M).rootTriples = M.rootTriples :=
  LinkData.model_rootTriples _

@[simp] theorem model_dataLink (E : Kind → Finset (Finset Roots))
    (M : RootedModel Roots Data) (i : Roots) : (model E M).dataLink i = M.dataLink i :=
  LinkData.model_dataLink _ _

@[simp] theorem model_dataTriples (E : Kind → Finset (Finset Roots))
    (M : RootedModel Roots Data) : (model E M).dataTriples = M.dataTriples :=
  LinkData.model_dataTriples _

theorem model_edges_subset (E : Kind → Finset (Finset Roots))
    (M : RootedModel Roots Data) : M.edges ⊆ (model E M).edges := by
  apply M.edges_subset_of_links
  · rw [model_rootTriples]
  · intro a
    rw [model_rootLink]
    exact CodeCandidates.subset_completion _ _ (CodeCandidates.rootLink_subset_pairs M a)
  · intro i
    rw [model_dataLink]
  · rw [model_dataTriples]

theorem model_idempotent (E : Kind → Finset (Finset Roots))
    (M : RootedModel Roots Data) : model E (model E M) = model E M := by
  apply ActualRootedLinks.model_ext_of_links
  · simp only [model_rootTriples]
  · intro a
    simp only [model_rootLink]
    exact CodeCandidates.completion_idempotent _ _ (CodeCandidates.rootLink_subset_pairs M a)
  · intro i
    simp only [model_dataLink]
  · simp only [model_dataTriples]

/-- Actual three-graph obtained by completing every data vertex's code. -/
def graph (E : Kind → Finset (Finset Roots)) (G : RGraph (Roots ⊕ Data) 3) :
    RGraph (Roots ⊕ Data) 3 :=
  (model E (RootedModel.ofRGraph G)).toRGraph

@[simp] theorem graph_rootLink (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    (RootedModel.ofRGraph (graph E G)).rootLink a =
      CodeCandidates.completion (Finset.univ.powersetCard 2)
        E ((RootedModel.ofRGraph G).rootLink a) := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_rootLink]

@[simp] theorem graph_rootTriples (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (graph E G)).rootTriples = (RootedModel.ofRGraph G).rootTriples := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_rootTriples]

@[simp] theorem graph_dataLink (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (i : Roots) :
    (RootedModel.ofRGraph (graph E G)).dataLink i = (RootedModel.ofRGraph G).dataLink i := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_dataLink]

@[simp] theorem graph_dataTriples (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) :
    (RootedModel.ofRGraph (graph E G)).dataTriples = (RootedModel.ofRGraph G).dataTriples := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_dataTriples]

/-- Completion changes the actual graph only by adding two-root edges. -/
theorem edges_subset (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) : G.edges ⊆ (graph E G).edges := by
  have h := (RootedModel.ofRGraph G).toRGraph_edges_mono _
    (model_edges_subset E (RootedModel.ofRGraph G))
  simpa only [graph, RootedModel.toRGraph_ofRGraph] using h

/-- Every old candidate is retained and no excluded candidate is added. -/
@[simp] theorem candidates_graph (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) :
    GuardedRootCode.candidates E (graph E G) a = GuardedRootCode.candidates E G a := by
  rw [← candidates_bridge, graph_rootLink,
    CodeCandidates.candidates_completion _ _ (CodeCandidates.rootLink_subset_pairs _ a),
    candidates_bridge]

theorem compatible_graph_iff (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a : Data) (k : Kind) :
    GuardedRootCode.CodeCompatible E (graph E G) a k ↔
      GuardedRootCode.CodeCompatible E G a k := by
  classical
  have h := Finset.ext_iff.mp (candidates_graph E G a) k
  simpa only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and] using h

/-- Every literal one-root incidence is unchanged, before any decoding. -/
theorem oneRoot_edge_iff (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (i : Roots) (a b : Data) :
    ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ (graph E G).edges ↔
      ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ G.edges := by
  rw [← ActualRootedLinks.dataPair_mem, graph_dataLink, ActualRootedLinks.dataPair_mem]

/-- Hence every union of one-root incidences within any root block is unchanged. -/
theorem oneRoot_block_iff (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (B : Finset Roots) (a b : Data) :
    (∃ i ∈ B, ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈
      (graph E G).edges) ↔
    (∃ i ∈ B, ({Sum.inl i, Sum.inr a, Sum.inr b} : Finset (Roots ⊕ Data)) ∈ G.edges) := by
  simp only [oneRoot_edge_iff]

theorem shadow_iff (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (a b : Data) :
    RootShadow.Adjacent (graph E G) a b ↔ RootShadow.Adjacent G a b := by
  simp only [RootShadow.Adjacent, oneRoot_edge_iff]

/-- Every data-only edge is literally retained. -/
theorem dataOnly_edge_iff (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (d : Finset Data) :
    (∅ : Finset Roots).disjSum d ∈ (graph E G).edges ↔
      (∅ : Finset Roots).disjSum d ∈ G.edges := by
  rw [← ActualRootedLinks.mem_ofRGraph (graph E G) ∅ d,
    ← RootedModel.mem_dataTriples, graph_dataTriples,
    RootedModel.mem_dataTriples, ActualRootedLinks.mem_ofRGraph]

theorem isOuter (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (hG : RootShadow.IsOuter G) :
    RootShadow.IsOuter (graph E G) := by
  rw [ActualRootedLinks.isOuter_iff_dataTriples_empty, graph_dataTriples]
  exact (ActualRootedLinks.isOuter_iff_dataTriples_empty G).mp hG

theorem idempotent (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) : graph E (graph E G) = graph E G := by
  simp only [graph, ActualRootedLinks.ofRGraph_toRGraph, model_idempotent]

/-- Nonnegative vertex weights make edge addition score-nondecreasing. -/
theorem score_mono (E : Kind → Finset (Finset Roots))
    (G : RGraph (Roots ⊕ Data) 3) (x : Roots ⊕ Data → ℝ) (hx : ∀ v, 0 ≤ x v) :
    G.edgePolynomial x ≤ (graph E G).edgePolynomial x :=
  G.edgePolynomial_mono (graph E G) (edges_subset E G) hx

end TuranUniversality.StructuralThree.ActualCodeCompletion
