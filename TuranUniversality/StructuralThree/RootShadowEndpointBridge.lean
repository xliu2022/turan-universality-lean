module

public import TuranUniversality.StructuralThree.GuardedOneEndpoint
public import TuranUniversality.StructuralThree.RootShadow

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
    ShadowIndependent G U ↔ RandomClone.AtMostOne G (U.image Sum.inr) := by
  constructor
  · intro hind e he v hv hvU w hw hwU
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvU
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hwU
    by_contra hne
    have hab : a ≠ b := by
      intro h
      exact hne (congrArg Sum.inr h)
    have hAdj : RootShadow.Adjacent G a b :=
      (RootShadow.adjacent_iff_pair_covered G houter hab).2
        ⟨e, he, hv, hw⟩
    exact (hind a ha b hb hab) hAdj
  · intro hAM a ha b hb hab
    rintro ⟨i, hi⟩
    have heq : Sum.inr a = Sum.inr b :=
      hAM _ hi (Sum.inr a) (by simp)
        (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        (Sum.inr b) (by simp)
        (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    exact hab (Sum.inr.inj heq)

end TuranUniversality.StructuralThree.RootShadowEndpointBridge
