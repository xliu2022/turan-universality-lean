module

public import TuranUniversality.StructuralThree.ClockedRawLaw
public import TuranUniversality.StructuralThree.ProtectedReducedEdgeBridge

@[expose] public section

/-! # Actual clocked laws preserve every original outer subgraph

This strengthens the finite law itself, before choosing any terminal outcome.
The original inner coefficient, legal terminal models and score bound remain
those of `ClockedRawLaw`; every actual outer subgraph has its exact original
polynomial as the expected terminal polynomial.
-/

namespace TuranUniversality.StructuralThree.ClockedRawEdgeLaw

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction ClockedRawLaw

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) {Data : Type u} [Fintype Data] [DecidableEq Data]
  (H : RGraph (p.Roots ⊕ Data) 3) (x : p.Roots ⊕ Data → ℝ)

abbrev Law := ProtectedRandomReduction.StrongCertificate (outerGraph p H)
  RootedRandomReduction.dataVertices ((endpointData H).image Sum.inr)
  (actualCoefficient p H x) x

theorem exists_law (β : BinaryWord) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (hx : ProbabilityWeights x) (ha : 0 < innerMass ((endpointData H).image Sum.inr) x) :
    ∃ C : Law p H x, H.edgePolynomial x ≤
      C.law.expect (ProtectedRandomReduction.terminalScore (outerGraph p H) (actualCoefficient p H x)) := by
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  obtain ⟨C, hC⟩ := ProtectedReducedBridge.exists_normalized_strong_law
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes)
    (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock _
    (outer H) (inner H) (endpointData H) hm x hx ha
  exact ⟨C, by simpa only [union_parts, outerGraph, actualCoefficient] using hC⟩

end TuranUniversality.StructuralThree.ClockedRawEdgeLaw
