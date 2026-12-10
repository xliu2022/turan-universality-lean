module

public import TuranUniversality.StructuralThree.RootedRandomReduction

@[expose] public section

/-!
# Independent inner endpoints: from the manuscript to the actual reducer

The paper states that the inner endpoint set is independent in the
Boolean root shadow.  The finite random reducer uses instead the condition
that each actual outer edge meets the endpoint set in at most one point.
For outer 3-graphs these two conditions are equivalent.  This prevents
an additional unproved `AtMostOne` assumption when applying the reducer
to a graph satisfying the paper's actual guarded endpoint rule.
-/

namespace TuranUniversality.StructuralThree.RootShadowEndpointBridge

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data]

/-- The exact paper-level endpoint independence condition. -/
def ShadowIndependent (G : RGraph (Roots ⊕ Data) 3) (U : Finset Data) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ RootShadow.Adjacent G a b

/-- For an outer three-graph, shadow independence and the edge-level
`AtMostOne` predicate of the randomized reduction agree exactly. -/
theorem shadowIndependent_iff_atMostOne
    (G : RGraph (Roots ⊕ Data) 3) (houter : RootShadow.IsOuter G)
    (U : Finset Data) :
    ShadowIndependent G U ↔ RandomClone.AtMostOne G (U.image Sum.inr) :=
  (RootedRandomReduction.atMostOne_iff_shadow_independent G houter U).symm

end TuranUniversality.StructuralThree.RootShadowEndpointBridge
