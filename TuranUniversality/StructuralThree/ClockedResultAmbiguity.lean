module

public import TuranUniversality.StructuralThree.ClockedCoveredAmbiguity
public import TuranUniversality.StructuralThree.ActualCandidateMass

/-!
# Ambiguity loss for every genuine reduction result

Restriction removes only zero coordinates.  Its actual candidate sets are
unchanged, so the covered-support penalty is exactly the ambiguity mass on
the original carrier of the terminal result.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultAmbiguity

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit ActualDeclaredNormalization

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]

abbrev ReductionResult :=
  OrdinaryDecoratedReduction.Result (Data := Data) (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (StructuralClockedMachine.rules p.padding β))

include hF hbound in
theorem deficit (R : ReductionResult p β (Data := Data)) :
    ClockedCoveredAmbiguity.penalty p F *
        ambiguousMass (codePairs p.scalar.codes) R.outerGraph
          (fun a => R.terminal.weights (.inr a)) ≤ F - R.score := by
  let E := codePairs p.scalar.codes
  obtain ⟨active, hscore, hsource⟩ := OrdinaryDeclaredReduction.exists_supported_active R
  have hactive : ∀ a, active = some a → GuardedRootCode.CodeCompatible E
      (OrdinaryDecoratedSupport.graph R) a (payload (StructuralClockedMachine.terminal p.padding)) := by
    intro a ha
    have hm : payload (StructuralClockedMachine.terminal p.padding) ∈
        GuardedRootCode.candidates E R.outerGraph a.val := by
      simpa only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and]
        using R.active_payload_compatible a.val (hsource a ha)
    rw [← OrdinaryDecoratedSupport.candidates R a, RootedDataRestriction.candidates_outer] at hm
    simpa only [GuardedRootCode.candidates, Finset.mem_filter, Finset.mem_univ, true_and] using hm
  have h := ClockedCoveredAmbiguity.deficit p β F hF hbound
    (OrdinaryDecoratedSupport.graph R) (OrdinaryDecoratedSupport.isOuter R)
    (OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive
      (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
      (StructuralClockedMachine.seed p.padding) (StructuralClockedMachine.rules p.padding β)))
    (OrdinaryDecoratedSupport.covered R)
    (OrdinaryDecoratedSupport.rootWeight R) (OrdinaryDecoratedSupport.dataWeight R)
    R.coefficient active (OrdinaryDecoratedSupport.probability R) R.coefficient_le_density hactive
  rwa [← hscore, ActualCandidateMass.support_ambiguous] at h

end TuranUniversality.StructuralThree.ClockedResultAmbiguity
