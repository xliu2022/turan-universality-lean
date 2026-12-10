module

public import TuranUniversality.StructuralThree.ClockedUnmarkedLaw
public import TuranUniversality.StructuralThree.FiniteDecoratedEdgeLaw

@[expose] public section

/-! # Zero-inner-mass clocked laws with exact outer subgraph expectations -/

namespace TuranUniversality.StructuralThree.ClockedUnmarkedEdgeLaw

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)

abbrev Law (c : p.Roots ⊕ Data) :=
  FiniteDecoratedReduction.StrongCertificate (ClockedRawLaw.outerGraph p H)
    RootedRandomReduction.dataVertices c 0 x

theorem exists_law (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (hx : ProbabilityWeights x) (hzero : innerMass ((endpointData H).image Sum.inr) x = 0) :
    ∃ c : p.Roots ⊕ Data, ∃ C : Law p H x c,
      H.edgePolynomial x ≤ C.law.expect (ClockedRawLaw.outerGraph p H).edgePolynomial := by
  classical
  have hpos : ∃ c : p.Roots ⊕ Data, 0 < x c := by
    by_contra hn
    push Not at hn
    have hs : (∑ v, x v) ≤ 0 := Finset.sum_nonpos fun v _ => hn v
    rw [hx.2] at hs
    norm_num at hs
  obtain ⟨c, _⟩ := hpos
  obtain ⟨C⟩ := FiniteDecoratedReduction.exists_strong_certificate
    (ClockedRawLaw.outerGraph p H) RootedRandomReduction.dataVertices c
    (by norm_num : (0 : ℝ) ≤ 0) x hx
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  have hJ := EndpointUnmarkedReduction.inner_score_zero (inner H)
    ((endpointData H).image Sum.inr) hm.normalize.endpoint.inner_edges x
    (EndpointUnmarkedReduction.zero_on_of_mass_zero x _ (fun v _ => hx.1 v) hzero)
  refine ⟨c, C, ?_⟩
  rw [C.mean_outer]
  have hn := DecodedPatternOperations.union_score_normalize (codePairs p.scalar.codes)
    p.scalar.rootBlock (outer H) (inner H) x hx.1
  rw [union_parts, ProtectedPayloadGraph.actual_edgePolynomial _ _ _
    hm.normalize.endpoint.atMostOne hm.normalize.endpoint.inner_edges x, hJ, add_zero] at hn
  exact hn

end TuranUniversality.StructuralThree.ClockedUnmarkedEdgeLaw
