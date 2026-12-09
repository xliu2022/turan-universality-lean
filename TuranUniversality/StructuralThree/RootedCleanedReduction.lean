module

public import TuranUniversality.StructuralThree.RootShadowEndpointBridge
public import TuranUniversality.StructuralThree.CleanedProtectedReduction

@[expose] public section

/-!
# Protected random reduction directly from the manuscript's root shadow

This bridge removes the extra edge-level independence premise of the
generic finite reducer.  For actual outer three-graphs, the manuscript's
root-shadow independence of the original inner endpoints implies that
premise.  Cleaning the inner graph then supplies positive private partner
certificates at every sampled endpoint.
-/

namespace TuranUniversality.StructuralThree.RootedCleanedReduction

universe u v
variable {Roots : Type u} {Data : Type v}
  [DecidableEq Roots] [DecidableEq Data]
  [Fintype Roots] [Fintype Data]

/-- A complete finite random reduction of the original actual `G ∪ J`
score, assuming the rooted guarded endpoint independence condition from
the manuscript, rather than a separately assumed edge-level condition.
Every sampled carrier has an old positive inner-edge certificate. -/
theorem exists_positive_endpoint_certificate_of_root_shadow
    (G J : RGraph (Roots ⊕ Data) 3)
    (D : Finset (Roots ⊕ Data)) (U : Finset Data)
    (houter : RootShadow.IsOuter G)
    (hShadow : RootShadowEndpointBridge.ShadowIndependent G U)
    (hJ : InnerEndpoints.endpoints J ⊆ U.image Sum.inr)
    (hUD : U.image Sum.inr ⊆ D)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (hP : 0 < J.edgePolynomial x) :
    ∃ C : ProtectedRandomReduction.Certificate G D
      (InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x))
      (innerCoefficient (PositiveInnerCleaning.graph J x)
        (InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x)) x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (ProtectedRandomReduction.terminalScore G
          (innerCoefficient (PositiveInnerCleaning.graph J x)
            (InnerEndpoints.endpoints (PositiveInnerCleaning.graph J x)) x)) ∧
      C.law.All (fun s => HasPositiveInnerEdge J x s.1) := by
  have hAtMostOne : RandomClone.AtMostOne G (U.image Sum.inr) :=
    (RootShadowEndpointBridge.shadowIndependent_iff_atMostOne G houter U).1 hShadow
  exact CleanedProtectedReduction.exists_positive_endpoint_certificate
    G J D (U.image Sum.inr) hJ hUD hAtMostOne x hx hP

end TuranUniversality.StructuralThree.RootedCleanedReduction
