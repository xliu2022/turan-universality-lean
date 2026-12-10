module

public import TuranUniversality.StructuralThree.ClockedNonhaltingClassification
public import TuranUniversality.StructuralThree.ClockedSuspensionTransfer
public import TuranUniversality.StructuralSuspension.ExactPhaseTransfer

@[expose] public section

/-! # The actual nonhalting structural branch in every rank at least three

The fixed patterns, proportions, rounding and tests are chosen before the
input. The compiler is the previously proved joint primitive-recursive
compiler; the edit conclusion uses the public original-vertex predicate.
-/

namespace TuranUniversality.StructuralThree.ClockedNonhaltingRanks

open TuranUniversality.Computation Effective ClockedFixedParameters
  StructuralSuspension StructuralSuspension.SuspensionProfiles Registry.Structural

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

theorem complete_nonhalting_branch_add (p : Parameters) (s : ℕ)
    (β : BinaryWord) (hβ : ¬WordHalts β) :
    familyTuranDensity (ClockedRankCompiler.family p (s+3) β) = ClockedRankCompiler.theta p (s+3) ∧
    SetFamily.extremalProfiles (ClockedRankCompiler.family p (s+3) β) =
      {(numberedSuspension p.numberedBaselinePattern s).profile
        (numberedSuspensionWeight s p.numberedBaselineWeight)} ∧
    (numberedSuspension p.numberedBaselinePattern s).profile
      (numberedSuspensionWeight s p.numberedBaselineWeight) (p.suspendedTest s false) = 0 ∧
    (numberedSuspension p.numberedBaselinePattern s).profile
      (numberedSuspensionWeight s p.numberedBaselineWeight) (p.suspendedTest s true) = 0 ∧
    StableWithPattern (ClockedRankCompiler.family p (s+3) β)
      (numberedSuspension p.numberedBaselinePattern s)
      (numberedSuspensionCounts s p.numberedBaselineWeight p.numberedBaselineWeight_probability) := by
  have he := ClockedRankCompiler.base_has_edges p β
  have hd := ClockedRankCompiler.base_density_lower p β
  have hs := ClockedNonhaltingClassification.stableWithPattern p β hβ
  have hprofiles := (stableProfile_suspension_identification
    (ClockedOrdinaryCompiler.family p β) s he p.theta_gt_three_quarters hd
    p.numberedBaselinePattern p.numberedBaselineWeight p.baselineCounts
    p.numberedBaselineWeight_probability p.baselineCounts_balanced hs).2
  have hz := stableProfile_zero_coordinates_suspension
    (ClockedOrdinaryCompiler.family p β) s he p.theta_gt_three_quarters hd
    p.numberedBaselinePattern p.numberedBaselineWeight p.baselineCounts
    p.numberedBaselineWeight_probability p.baselineCounts_balanced hs
    (p.finiteTest false) (p.finiteTest true)
    (p.finiteTest_noExactTransversal false) (p.finiteTest_noIsolates false)
    (p.finiteTest_noExactTransversal true) (p.finiteTest_noIsolates true)
    (by rw [p.numberedBaseline_profile]; exact p.baselineProfile_test false)
    (by rw [p.numberedBaseline_profile]; exact p.baselineProfile_test true)
  refine ⟨(ClockedRankCompiler.nonhalting_density_iff_add p s β).mpr hβ,?_,hz.1,hz.2,?_⟩
  · simpa only [ClockedRankCompiler.family_add] using hprofiles
  · rw [ClockedRankCompiler.family_add]
    exact stableWithPattern_suspension (ClockedOrdinaryCompiler.family p β) s he
      p.theta_gt_three_quarters hd p.numberedBaselinePattern p.numberedBaselineWeight
      p.baselineCounts p.numberedBaselineWeight_probability p.baselineCounts_balanced hs

/-- Every fixed witness is selected outside the input quantifier. -/
theorem fixed_nonhalting_data (p : Parameters) (r : ℕ) (hr : 3 ≤ r) :
    ∃ (k : ℕ) (P : FiniteRolePattern (Fin k) r) (z : Fin k → ℝ)
      (d : ℕ → Fin k → ℕ) (T₁ T₂ : FiniteGraph r),
      0 < k ∧ ProbabilityWeights z ∧ BalancedCounts z d ∧
      ∀ β, ¬WordHalts β →
        familyTuranDensity (ClockedRankCompiler.family p r β) = ClockedRankCompiler.theta p r ∧
        SetFamily.extremalProfiles (ClockedRankCompiler.family p r β) = {P.profile z} ∧
        P.profile z T₁ = 0 ∧ P.profile z T₂ = 0 ∧
        StableWithPattern (ClockedRankCompiler.family p r β) P d := by
  obtain ⟨s,rfl⟩ : ∃ s,r=s+3 := ⟨r-3,by omega⟩
  refine ⟨s+p.baselineRoleCount,numberedSuspension p.numberedBaselinePattern s,
    numberedSuspensionWeight s p.numberedBaselineWeight,
    numberedSuspensionCounts s p.numberedBaselineWeight p.numberedBaselineWeight_probability,
    p.suspendedTest s false,p.suspendedTest s true,?_,
    numberedSuspensionWeight_probability s p.numberedBaselineWeight p.numberedBaselineWeight_probability,
    numberedSuspensionCounts_balanced s p.numberedBaselineWeight p.numberedBaselineWeight_probability,
    complete_nonhalting_branch_add p s⟩
  have := p.baselineRoleCount_pos
  omega

end TuranUniversality.StructuralThree.ClockedNonhaltingRanks
