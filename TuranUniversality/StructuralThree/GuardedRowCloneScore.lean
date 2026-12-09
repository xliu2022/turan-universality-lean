module

public import TuranUniversality.StructuralThree.PositiveDataEndpointSet
public import TuranUniversality.Density.WeightedHomPushforward

@[expose] public section

/-!
# Exact score of literal outer-row cloning, via weight pushforward

The actual cloned outer graph is the same inverse-image graph which is
used in the already-verified general weighted-homomorphism theory.  Its
weighted edge polynomial is therefore EXACTLY the polynomial of the old
outer graph under the summed fiber weights of the collapsing map.

No independence or positivity hypothesis is required for this identity.
The additional specialization identifying the fiber weights with the
`RandomClone.weights` function (when the selected endpoint belongs to U)
is kept separate from this general functorial statement.
-/

namespace TuranUniversality.StructuralThree.GuardedRowCloneScore

open TuranUniversality.Density

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data]
  [Fintype Roots] [Fintype Data]

/-- The source-level graph pullback is definitionally the graph used by
Mathlib-backed weighted hom density and finite-weight pushforward. -/
theorem graph_eq_inverseImage
    (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) (picked : Data) :
    GuardedRootClone.graph G U picked =
      G.inverseImage (GuardedRootClone.collapse U picked) := by
  apply RGraph.ext
  ext e
  simp only [GuardedRootClone.mem_graph, RGraph.mem_inverseImage]

/-- Exact physical outer score after literal row cloning.  The right side
uses the ACTUAL summed weights in each preimage of the collapsing map;
this theorem has no asymptotic or approximation error. -/
theorem cloned_outer_score_pushforward
    (G : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data) :
    (GuardedRootClone.graph G U picked).edgePolynomial x =
      G.edgePolynomial
        (pushforwardWeight (GuardedRootClone.collapse U picked) x) := by
  rw [graph_eq_inverseImage G U picked]
  exact G.edgePolynomial_inverseImage
    (GuardedRootClone.collapse U picked) x

/-- In applications the fiber-sum weights are the coarse weights obtained
by concentrating U at its chosen endpoint.  This interface isolates the
remaining elementary fiber computation from the already proven graph score
identity. -/
theorem cloned_outer_score_of_fiber_weights
    (G : RGraph (Roots ⊕ Data) 3)
    (x : Roots ⊕ Data → ℝ) (U : Finset Data) (picked : Data)
    (hweights : pushforwardWeight (GuardedRootClone.collapse U picked) x =
      RandomClone.weights x (U.image Sum.inr) (Sum.inr picked)) :
    (GuardedRootClone.graph G U picked).edgePolynomial x =
      G.edgePolynomial
        (RandomClone.weights x (U.image Sum.inr) (Sum.inr picked)) := by
  rw [cloned_outer_score_pushforward G x U picked, hweights]

end TuranUniversality.StructuralThree.GuardedRowCloneScore
