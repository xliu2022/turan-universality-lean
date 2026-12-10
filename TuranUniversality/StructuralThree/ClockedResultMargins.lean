module

public import TuranUniversality.StructuralThree.ClockedCoveredMargins
public import TuranUniversality.StructuralThree.ClockedResultAmbiguity

/-!
# Uniform original-coordinate margins at high-scoring terminal outcomes

The fixed threshold simultaneously keeps the score above the macro value
and the original ambiguous mass below one half.  Actual support restriction
and declaration normalization then imply the displayed root and singleton
candidate masses on the terminal result's original carrier.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultMargins

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes ActualDeclaredNormalization ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def threshold (p : Parameters) (F : ℝ) : ℝ :=
  min ((F - p.scalar.macroMaximum) / 2) (ClockedCoveredAmbiguity.penalty p F / 2)

theorem threshold_pos (p : Parameters) (F : ℝ) (hF : p.scalar.macroMaximum < F) :
    0 < threshold p F :=
  lt_min (by linarith) (by linarith [ClockedCoveredAmbiguity.penalty_pos p F hF])

theorem above_macro (p : Parameters) (F : ℝ) (hF : p.scalar.macroMaximum < F) :
    p.scalar.macroMaximum < F - threshold p F := by
  have h : threshold p F ≤ (F - p.scalar.macroMaximum) / 2 := min_le_left _ _
  linarith

universe u
variable (p : Parameters) (β : BinaryWord) (F : ℝ) (hF : p.scalar.macroMaximum < F)
  (hbound : DecoratedUpperBound.{u} p β F)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data))

include hF hbound in
theorem ambiguity_le_half (hnear : F - threshold p F ≤ R.score) :
    ambiguousMass (codePairs p.scalar.codes) R.outerGraph
      (fun a => R.terminal.weights (.inr a)) ≤ 1 / 2 := by
  have h := ClockedResultAmbiguity.deficit p β F hF hbound R
  have hpos := ClockedCoveredAmbiguity.penalty_pos p F hF
  have hsmall : threshold p F ≤ ClockedCoveredAmbiguity.penalty p F / 2 := min_le_right _ _
  nlinarith

include hF hbound in
theorem margins_of_near (hnear : F - threshold p F ≤ R.score) :
    (∀ r, 15 / (32 * (Fintype.card p.Roots : ℝ)) < R.terminal.weights (.inl r)) ∧
    (∀ A : p.PhysicalKinds, 7 / (32 * (Fintype.card p.Roots : ℝ)) <
      ActualCandidateMass.mass (codePairs p.scalar.codes) R.outerGraph (fun C => C = {A})
        (fun a => R.terminal.weights (.inr a))) := by
  obtain ⟨active, hscore, _⟩ := OrdinaryDeclaredReduction.exists_supported_active R
  have hgain : p.scalar.macroMaximum < R.score := (above_macro p F hF).trans_le hnear
  have hw := ambiguity_le_half p β F hF hbound R hnear
  have hm := ClockedCoveredMargins.retained_margins_of_gain p β
    (OrdinaryDecoratedSupport.graph R) (OrdinaryDecoratedSupport.isOuter R)
    (OrdinaryDecoratedSupport.free R (StructuralWindowCompiler.positive
      (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
      (StructuralClockedMachine.seed p.padding) (StructuralClockedMachine.rules p.padding β)))
    (OrdinaryDecoratedSupport.covered R)
    (OrdinaryDecoratedSupport.rootWeight R) (OrdinaryDecoratedSupport.dataWeight R)
    R.coefficient active (OrdinaryDecoratedSupport.probability R) R.coefficient_le_density
    (by rwa [← hscore]) (by rwa [ActualCandidateMass.support_ambiguous])
  refine ⟨hm.1, fun A => ?_⟩
  have h := hm.2 A
  rwa [ActualCandidateMass.support] at h

end TuranUniversality.StructuralThree.ClockedResultMargins
