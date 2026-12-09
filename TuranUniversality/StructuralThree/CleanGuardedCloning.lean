module

public import TuranUniversality.StructuralThree.GuardedMixedGrammar

@[expose] public section

/-!
# Cleaning, then cloning, an actual protected inner graph

The inner graph with all zero-monomial edges removed has the same score,
and every one of its endpoints comes with a genuinely positive private-
partner certificate.  A row-copy choice made from those endpoints is
therefore legal for the positive mixed grammar (outer witnesses and
witnesses containing one private inner-edge certificate).

This theorem does not assert closure under all the STAR and causal-window
rules; they still need to be compiled into the two finite pattern families.
-/

namespace TuranUniversality.StructuralThree

universe u v
variable {V : Type u} [DecidableEq V]

/-- An actual positive inner-edge certificate can only disappear when
inner edges are deleted. -/
theorem HasPositiveInnerEdge.of_edge_subset
    (J K : RGraph V 3) (x : V → ℝ)
    (hsub : K.edges ⊆ J.edges) {a : V}
    (h : HasPositiveInnerEdge K x a) : HasPositiveInnerEdge J x a := by
  obtain ⟨e, he, ha, hp⟩ := h
  exact ⟨e, hsub he, ha, hp⟩

/-- Removing inner edges preserves every positive mixed forbidden grammar;
outer incidences and all original positive witnesses are untouched. -/
theorem PositiveMixedLegal.of_inner_subgraph
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J K : RGraph V 3) (x : V → ℝ)
    (hsub : K.edges ⊆ J.edges)
    (hlegal : PositiveMixedLegal F M G J x) :
    PositiveMixedLegal F M G K x := by
  refine ⟨hlegal.1, ?_⟩
  intro A hA
  rintro ⟨f, hf, hp, he⟩
  exact hlegal.2 A hA ⟨f, hf, hp,
    HasPositiveInnerEdge.of_edge_subset J K x hsub he⟩

/-- The zero-monomial cleaning step preserves the exact weighted score and
retains legality for the mixed positive grammar. -/
theorem PositiveMixedLegal.clean
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph V 3) (x : V → ℝ)
    (hlegal : PositiveMixedLegal F M G J x) :
    PositiveMixedLegal F M G (PositiveInnerCleaning.graph J x) x :=
  PositiveMixedLegal.of_inner_subgraph F M G J
    (PositiveInnerCleaning.graph J x) x
    (PositiveInnerCleaning.graph_edges_subset J x) hlegal

/-- Literal outer-row copying after cleaning is legal for the positive
mixed grammar.  The selected endpoint's positive inner certificate is
now *derived*, rather than being postulated as an independent witness. -/
theorem PositiveMixedLegal.cleaned_clone
    {Roots Data : Type*}
    [Fintype Roots] [Fintype Data]
    [DecidableEq Roots] [DecidableEq Data]
    (F : Finset (FiniteGraph 3)) (M : Finset MarkedOuterPattern)
    (G J : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hJ : ∀ e ∈ J.edges, e ⊆ U.image Sum.inr)
    (hp : Sum.inr picked ∈
      InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x))
    (hlegal : PositiveMixedLegal F M G J x) :
    PositiveMixedLegal F M
      (GuardedRootClone.graph G U picked)
      (PositiveInnerCleaning.graph J x) x := by
  have hclean : PositiveMixedLegal F M G (PositiveInnerCleaning.graph J x) x :=
    PositiveMixedLegal.clean F M G J x hlegal
  have hJclean : ∀ e ∈ (PositiveInnerCleaning.graph J x).edges,
      e ⊆ U.image Sum.inr := by
    intro e he
    exact hJ e (PositiveInnerCleaning.graph_edges_subset J x he)
  have hpositive : HasPositiveInnerEdge (PositiveInnerCleaning.graph J x)
      x (Sum.inr picked) := by
    obtain ⟨e, he, hpick⟩ :=
      (InnerEndpoints.mem_endpoints (PositiveInnerCleaning.graph J x)
        (Sum.inr picked)).mp hp
    exact ⟨e, he, hpick, ((PositiveInnerCleaning.mem_graph J x e).mp he).2⟩
  exact PositiveMixedLegal.clone F M G (PositiveInnerCleaning.graph J x)
    x U picked hJclean hpositive hclean

end TuranUniversality.StructuralThree
