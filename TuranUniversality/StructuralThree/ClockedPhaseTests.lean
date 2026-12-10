module

public import TuranUniversality.StructuralThree.ClockedRootRepresentatives
public import TuranUniversality.StructuralThree.OrdinaryPhaseTests

@[expose] public section

/-! # Input-independent phase tests for the fixed clocked construction -/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted StructuralPhysicalTypes TuranUniversality.Computation
  OrdinaryPhaseTests DecodedGuardedPatterns

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

def testModule (b : Bool) : Module := if b then 5 else 4

noncomputable def Parameters.test (p : Parameters) (b : Bool) : RGraph (p.Roots ⊕ Fin 3) 3 :=
  OrdinaryPhaseTests.graph p.scalar.codes
    (PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding))
    (p.rootRepresentative none) (p.rootRepresentative (some (testModule b)))
    (p.rootRepresentative (some 6))

noncomputable def Parameters.finiteTest (p : Parameters) (b : Bool) : FiniteGraph 3 :=
  FiniteGraph.ofRGraph (p.test b)

theorem Parameters.test_coversPairs (p : Parameters) (b : Bool) : (p.test b).CoversPairs := by
  apply OrdinaryPhaseTests.coversPairs
  have hq := p.root_frame_large
  have hh := ConcreteInnerGap.cliqueOrder_ge_four universalInterpreter
  omega

universe u
variable {Data : Type u} [Fintype Data] [DecidableEq Data]

theorem Parameters.test_hom_pins (p : Parameters) (β : BinaryWord) (b : Bool)
    (H : RGraph (p.Roots ⊕ Data) 3)
    (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (f : p.Roots ⊕ Fin 3 → p.Roots ⊕ Data) (hf : (p.test b).IsHom H f) :
    (∀ r, f (Sum.inl r) = Sum.inl r) ∧
    ∃ d : Fin 3 → Data,
      (∀ i, f (Sum.inr i) = Sum.inr (d i)) ∧
      (∀ i, GuardedRootCode.candidates (codePairs p.scalar.codes) H (d i) =
        {PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i}) ∧
      Relation p.scalar.rootBlock H (some (testModule b)) (d 0) (d 1) ∧
      Relation p.scalar.rootBlock H (some 6) (d 0) (d 1) := by
  have hframe : p.frame.IsHom H f := OrdinaryPhaseTests.hom_frame p.scalar.codes _ _ _ _ H f hf
  obtain ⟨hr,hdata⟩ := p.frame_hom_pins β H hH f hframe
  choose d hd hkind using hdata
  refine ⟨hr,d,hd,hkind,?_,?_⟩
  · refine ⟨p.rootRepresentative (some (testModule b)), p.rootRepresentative_block _, ?_⟩
    have he := hf _ (OrdinaryPhaseTests.selected_edge p.scalar.codes _ _ _ _)
    simpa only [OrdinaryPhaseTests.pairTriple, Finset.image_insert,
      Finset.image_singleton, hr, hd] using he
  · refine ⟨p.rootRepresentative (some 6), p.rootRepresentative_block _, ?_⟩
    have he := hf _ (OrdinaryPhaseTests.shared_edge p.scalar.codes _ _ _ _)
    simpa only [OrdinaryPhaseTests.pairTriple, Finset.image_insert,
      Finset.image_singleton, hr, hd] using he

end TuranUniversality.StructuralThree.ClockedFixedParameters
