module

public import TuranUniversality.StructuralThree.ProtectedReducedBridge
public import TuranUniversality.StructuralThree.ProtectedEdgeLaw

@[expose] public section

/-! # Normalization with the full subgraph-preserving finite law -/

namespace TuranUniversality.StructuralThree.ProtectedReducedBridge

open DecodedGuardedPatterns DecodedPatternOperations

universe u v w t
variable {Roots : Type u} {Data : Type v} {Kind : Type w} {Block : Type t}
  [Fintype Roots] [DecidableEq Roots] [Fintype Data] [DecidableEq Data]
  [Fintype Kind] [DecidableEq Kind] [DecidableEq Block]

theorem exists_normalized_strong_law {n : ℕ} (P : RGraph (Fin n) 3)
    (E : Kind → Finset (Finset Roots)) (payload : Kind) (block : Roots → Block)
    (L : Finset (Pattern Kind Block))
    (G J : RGraph (Roots ⊕ Data) 3) (U : Finset Data)
    (h : DecodedModelNormalization.IsModel P E payload block L G J U)
    (x : Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x)
    (ha : 0 < innerMass (U.image Sum.inr) x) :
    ∃ C : ProtectedRandomReduction.StrongCertificate (normalize E block G)
        RootedRandomReduction.dataVertices (U.image Sum.inr)
        (innerCoefficient J (U.image Sum.inr) x) x,
      (ProtectedPayloadGraph.union G J).edgePolynomial x ≤
        C.law.expect (ProtectedRandomReduction.terminalScore (normalize E block G)
          (innerCoefficient J (U.image Sum.inr) x)) := by
  have hn := h.normalize
  obtain ⟨C, hC⟩ := ProtectedRandomReduction.exists_strong_certificate_with_inner
    (normalize E block G) J RootedRandomReduction.dataVertices (U.image Sum.inr)
    (by intro v hv; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv; simp)
    hn.endpoint.atMostOne hn.endpoint.inner_edges x hx ha
  exact ⟨C, (union_score_normalize E block G J x hx.1).trans hC⟩

end TuranUniversality.StructuralThree.ProtectedReducedBridge
