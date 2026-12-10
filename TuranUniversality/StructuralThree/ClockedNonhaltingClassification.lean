module

public import TuranUniversality.StructuralThree.ClockedNonhaltingRawExtras
public import TuranUniversality.StructuralThree.ClockedBaselineOrdinaryTransfer
public import TuranUniversality.Effective.ClockedRankCompiler
public import TuranUniversality.StructuralSuspension.StabilityProfileUniqueness

@[expose] public section

/-! # The full nonhalting structural conclusion for the actual compiler

Every original ordinary near-extremal free graph is close in actual edge
edit distance to the one fixed pattern with its prescribed exact balanced
counts. The entire ordinary extremal space is therefore a singleton, and
both individual fixed tests vanish. All constructions are independent of
the nonhalting word.
-/

namespace TuranUniversality.StructuralThree.ClockedNonhaltingClassification

open Filter TuranUniversality.Computation Effective ClockedFixedParameters
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

theorem stableWithPattern (p : Parameters) (β : BinaryWord) (hβ : ¬WordHalts β) :
    Registry.Structural.StableWithPattern (ClockedOrdinaryCompiler.family p β)
      p.numberedBaselinePattern p.baselineCounts := by
  apply ClockedBaselineOrdinaryTransfer.stable_of_rooted_excess p β
  · rw [ClockedRankCompiler.base_nonhalting_density p β hβ,Parameters.theta]
    ring
  · intro Data _ _ H hH x hx hs
    exact ClockedNonhaltingRawExtras.extra_tendsto_zero p β hβ H hH x hx atTop hs

theorem extremalProfiles_singleton (p : Parameters) (β : BinaryWord) (hβ : ¬WordHalts β) :
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) = {p.baselineProfile} := by
  have h := StructuralSuspension.extremalProfiles_singleton_of_stableWithPattern
    (ClockedOrdinaryCompiler.family p β) (by decide) (ClockedRankCompiler.base_has_edges p β)
    p.numberedBaselinePattern p.numberedBaselineWeight p.baselineCounts
    p.numberedBaselineWeight_probability p.baselineCounts_balanced (stableWithPattern p β hβ)
  simpa only [p.numberedBaseline_profile] using h

/-- Every conclusion required of the three-uniform nonhalting branch,
for the literal effective family and its fixed witnesses. -/
theorem complete_nonhalting_branch (p : Parameters) (β : BinaryWord) (hβ : ¬WordHalts β) :
    familyTuranDensity (ClockedOrdinaryCompiler.family p β) = p.theta ∧
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) =
      {p.numberedBaselinePattern.profile p.numberedBaselineWeight} ∧
    p.numberedBaselinePattern.profile p.numberedBaselineWeight (p.finiteTest false) = 0 ∧
    p.numberedBaselinePattern.profile p.numberedBaselineWeight (p.finiteTest true) = 0 ∧
    Registry.Structural.StableWithPattern (ClockedOrdinaryCompiler.family p β)
      p.numberedBaselinePattern p.baselineCounts := by
  rw [p.numberedBaseline_profile]
  exact ⟨ClockedRankCompiler.base_nonhalting_density p β hβ,
    extremalProfiles_singleton p β hβ,p.baselineProfile_test false,p.baselineProfile_test true,
    stableWithPattern p β hβ⟩

end TuranUniversality.StructuralThree.ClockedNonhaltingClassification
