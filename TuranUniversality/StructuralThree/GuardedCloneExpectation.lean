module

public import TuranUniversality.StructuralThree.GuardedFiberWeights
public import TuranUniversality.StructuralThree.CleanedEndpointCodes
public import TuranUniversality.StructuralThree.RootShadowEndpointBridge
public import TuranUniversality.StructuralThree.ProtectedPayloadGraph

@[expose] public section

/-!
# Literal guarded clones: expected score and complete endpoint legality

The first step of the finite random reduction had previously been phrased
as a weight transfer on the old outer graph.  A genuinely guarded endpoint
operation also changes the outer edges by copying a row.  The equality in
`GuardedFiberWeights` identifies these two descriptions exactly.  This file
uses it to obtain the expected score for actual cloned graphs and the
legal cloned endpoint types, without silently assuming the final causal
STAR/phase grammar has already been compiled.
-/

open scoped BigOperators

namespace TuranUniversality.StructuralThree.GuardedCloneExpectation

universe u v
variable {Roots : Type u} {Data : Type v}
  [Fintype Roots] [Fintype Data] [DecidableEq Roots] [DecidableEq Data]

/-- Exact expectation of the edge polynomial of the *cloned graph*.
The original root-shadow endpoint independence gives the required linearity.
Every quantity is computed on the original vertex set. -/
theorem outer_score_expectation (G : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (hG : RandomClone.AtMostOne G (U.image Sum.inr))
    (hmass : RandomClone.mass x (U.image Sum.inr) ≠ 0) :
    (∑ u ∈ U,
      x (Sum.inr u) / RandomClone.mass x (U.image Sum.inr) *
        (GuardedRootClone.graph G U u).edgePolynomial x) =
      G.edgePolynomial x := by
  classical
  calc
    _ = ∑ t ∈ U.image Sum.inr,
        x t / RandomClone.mass x (U.image Sum.inr) *
          G.edgePolynomial (RandomClone.weights x (U.image Sum.inr) t) := by
      rw [Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)]
      apply Finset.sum_congr rfl
      intro u hu
      rw [GuardedFiberWeights.literal_clone_score G x U u hu]
    _ = G.edgePolynomial x :=
      RandomClone.expected_edgePolynomial G x (U.image Sum.inr) hG hmass

/-- The same identity, with *exactly* the paper's root-shadow condition. -/
theorem outer_score_expectation_of_shadow
    (G : RGraph (Roots ⊕ Data) 3)
    (houter : RootShadow.IsOuter G) (x : Roots ⊕ Data → ℝ)
    (U : Finset Data) (hind : RootShadowEndpointBridge.ShadowIndependent G U)
    (hmass : RandomClone.mass x (U.image Sum.inr) ≠ 0) :
    (∑ u ∈ U,
      x (Sum.inr u) / RandomClone.mass x (U.image Sum.inr) *
        (GuardedRootClone.graph G U u).edgePolynomial x) =
      G.edgePolynomial x := by
  exact outer_score_expectation G x U
    ((RootShadowEndpointBridge.shadowIndependent_iff_atMostOne G houter U).1 hind)
    hmass

omit [Fintype Roots] [Fintype Data] in
/-- Actual hom-free inner graphs remain hom-free when zero-weight inner
edges are removed: the inclusion map on the *same* vertex set is a hom. -/
theorem homFree_clean_inner
    {C : Type*} [DecidableEq C]
    (P : RGraph C 3) (J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ)
    (h : P.HomFree J) :
    P.HomFree (PositiveInnerCleaning.graph J x) := by
  have hi : (PositiveInnerCleaning.graph J x).IsHom J id := by
    intro e he
    simpa using PositiveInnerCleaning.graph_edges_subset J x he
  rintro ⟨f, hf⟩
  exact h ⟨f, hi.comp hf⟩

omit [Fintype Roots] [Fintype Data] in
/-- The cleaned inner endpoint set inherits the original root-shadow
independence.  This is the exact `AtMostOne` premise for the sampler. -/
theorem cleaned_endpoint_shadowIndependent
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hind : RootShadowEndpointBridge.ShadowIndependent G U) :
    RootShadowEndpointBridge.ShadowIndependent G
      (PositiveDataEndpointSet.endpoints J x) := by
  intro a ha b hb hab
  exact hind a (PositiveDataEndpointSet.subset_original J x U hJ ha)
    b (PositiveDataEndpointSet.subset_original J x U hJ hb) hab

/-- Simultaneous *concrete* endpoint preservation and exact clone-score
expectation.  This bridges the actual graph to the finite stochastic
sampler; it does not claim that the entire finite causal grammar is covered. -/
theorem cleaned_clone_legal_and_expected
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data)
    (houter : RootShadow.IsOuter G)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hind : RootShadowEndpointBridge.ShadowIndependent G U)
    (hlegal : PositiveMixedLegal F M G J x)
    (hmass : RandomClone.mass x
      ((PositiveDataEndpointSet.endpoints J x).image Sum.inr) ≠ 0) :
    (∀ u ∈ PositiveDataEndpointSet.endpoints J x,
      PositiveMixedLegal F M
        (GuardedRootClone.graph G (PositiveDataEndpointSet.endpoints J x) u)
        (PositiveInnerCleaning.graph J x) x) ∧
    (∑ u ∈ PositiveDataEndpointSet.endpoints J x,
      x (Sum.inr u) /
        RandomClone.mass x ((PositiveDataEndpointSet.endpoints J x).image Sum.inr) *
        (GuardedRootClone.graph G
          (PositiveDataEndpointSet.endpoints J x) u).edgePolynomial x) =
      G.edgePolynomial x := by
  refine ⟨?_, ?_⟩
  · intro u hu
    exact PositiveDataEndpointSet.positive_clone_legal F M G J x U hJ u hu hlegal
  · apply outer_score_expectation_of_shadow G houter x
      (PositiveDataEndpointSet.endpoints J x)
    · exact cleaned_endpoint_shadowIndependent G J x U hJ hind
    · exact hmass


/-- Full literal first-stage protected score identity.  The outer graph
is physically row-cloned; the inner graph is physically cleaned of all
zero-product edges.  The expectation of the actual sum of their edge
polynomials equals the score of the original outer-plus-inner pair.
No coefficient or Lagrangian substitute is introduced. -/
theorem full_cleaned_score_expectation
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (hx : ∀ v, 0 ≤ x v)
    (U : Finset Data) (houter : RootShadow.IsOuter G)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hind : RootShadowEndpointBridge.ShadowIndependent G U)
    (hmass : RandomClone.mass x
      ((PositiveDataEndpointSet.endpoints J x).image Sum.inr) ≠ 0) :
    (∑ u ∈ PositiveDataEndpointSet.endpoints J x,
      x (Sum.inr u) /
        RandomClone.mass x ((PositiveDataEndpointSet.endpoints J x).image Sum.inr) *
        ((GuardedRootClone.graph G
            (PositiveDataEndpointSet.endpoints J x) u).edgePolynomial x +
          (PositiveInnerCleaning.graph J x).edgePolynomial x)) =
      G.edgePolynomial x + J.edgePolynomial x := by
  classical
  let W := PositiveDataEndpointSet.endpoints J x
  have hshadow : RootShadowEndpointBridge.ShadowIndependent G W :=
    cleaned_endpoint_shadowIndependent G J x U hJ hind
  have hout := outer_score_expectation_of_shadow G houter x W hshadow hmass
  have hchoices :
      (∑ u ∈ W, x (Sum.inr u) / RandomClone.mass x (W.image Sum.inr)) = 1 := by
    have hh := RandomClone.choice_weights_sum x (W.image Sum.inr) hmass
    rw [Finset.sum_image (fun a _ b _ h => Sum.inr.inj h)] at hh
    exact hh
  calc
    _ = (∑ u ∈ W, x (Sum.inr u) / RandomClone.mass x (W.image Sum.inr) *
          (GuardedRootClone.graph G W u).edgePolynomial x) +
        (∑ u ∈ W, x (Sum.inr u) / RandomClone.mass x (W.image Sum.inr)) *
          (PositiveInnerCleaning.graph J x).edgePolynomial x := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by
      rw [hout, hchoices, one_mul, PositiveInnerCleaning.edgePolynomial_eq J x hx]


/-- The first-stage expectation identity for the actual *single union
hypergraph* at every leaf.  Outer edges have physically been row-cloned;
inner edges have physically been cleaned.  This is not merely a score of
two unrelated formal polynomials. -/
theorem actual_cloned_union_score_expectation
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (hx : ∀ v, 0 ≤ x v)
    (U : Finset Data) (houter : RootShadow.IsOuter G)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hind : RootShadowEndpointBridge.ShadowIndependent G U)
    (hmass : RandomClone.mass x
      ((PositiveDataEndpointSet.endpoints J x).image Sum.inr) ≠ 0) :
    (∑ u ∈ PositiveDataEndpointSet.endpoints J x,
      x (Sum.inr u) /
        RandomClone.mass x ((PositiveDataEndpointSet.endpoints J x).image Sum.inr) *
        (ProtectedPayloadGraph.union
          (GuardedRootClone.graph G (PositiveDataEndpointSet.endpoints J x) u)
          (PositiveInnerCleaning.graph J x)).edgePolynomial x) =
      (ProtectedPayloadGraph.union G J).edgePolynomial x := by
  classical
  let W := PositiveDataEndpointSet.endpoints J x
  have hnew (u : Data) :
      (ProtectedPayloadGraph.union (GuardedRootClone.graph G W u)
          (PositiveInnerCleaning.graph J x)).edgePolynomial x =
        (GuardedRootClone.graph G W u).edgePolynomial x +
        (PositiveInnerCleaning.graph J x).edgePolynomial x := by
    exact ProtectedPayloadGraph.actual_edgePolynomial
      (GuardedRootClone.graph G W u) (PositiveInnerCleaning.graph J x)
      (W.image Sum.inr) (GuardedRootClone.graph_atMostOne G W u)
      (fun e he => PositiveDataEndpointSet.cleaned_edge_subset J x U hJ e he) x
  have hOld : (ProtectedPayloadGraph.union G J).edgePolynomial x =
      G.edgePolynomial x + J.edgePolynomial x :=
    ProtectedPayloadGraph.actual_edgePolynomial G J (U.image Sum.inr)
      ((RootShadowEndpointBridge.shadowIndependent_iff_atMostOne G houter U).1 hind)
      hJ x
  rw [hOld]
  calc
    _ = (∑ u ∈ W,
        x (Sum.inr u) / RandomClone.mass x (W.image Sum.inr) *
          ((GuardedRootClone.graph G W u).edgePolynomial x +
            (PositiveInnerCleaning.graph J x).edgePolynomial x)) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hnew u]
    _ = G.edgePolynomial x + J.edgePolynomial x :=
      full_cleaned_score_expectation G J x hx U houter hJ hind hmass

end TuranUniversality.StructuralThree.GuardedCloneExpectation
