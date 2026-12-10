module

public import TuranUniversality.StructuralThree.ReservoirProfileLimit
public import TuranUniversality.StructuralThree.ClockedBaselineTests
public import TuranUniversality.Effective.ClockedOrdinaryCompiler
public import TuranUniversality.Density.FiniteProfileRelabel
public import TuranUniversality.Density.FiniteProfileRounding
public import TuranUniversality.RegistryStructuralV5Statement
public import TuranUniversality.Structural.ProfileSupport

@[expose] public section

/-! # The actual fixed baseline pattern, proportions and balanced counts

Every finite reservoir is legal for the literal primitive-recursive
compiler. Its full limit profile is the fixed finite multiset pattern at
the actual macro optimizer. Both individual phase tests vanish there.
The separate stability argument must still show this is the only
nonhalting extremal profile.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density Filter TuranUniversality.Computation Effective
open scoped BigOperators Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

noncomputable def Parameters.baselinePattern (p : Parameters) :
    FiniteRolePattern (p.Roots ⊕ p.PhysicalKinds) 3 := ReservoirRolePattern.pattern p.scalar

noncomputable def Parameters.baselineWeight (p : Parameters) : p.Roots ⊕ p.PhysicalKinds → ℝ :=
  p.scalar.maximumWeights

theorem Parameters.baselineWeight_probability (p : Parameters) :
    ProbabilityWeights p.baselineWeight := p.scalar.maximumWeights_probability

noncomputable def Parameters.baselineProfile (p : Parameters) : SetFamily.Profile 3 :=
  p.baselinePattern.profile p.baselineWeight

theorem Parameters.baselineProfile_edge (p : Parameters) :
    p.baselineProfile (SetFamily.edgeTest 3) = p.theta :=
  ReservoirRolePattern.edge_coordinate p.scalar p.baselineWeight p.baselineWeight_probability

theorem Parameters.baselineProfile_free (p : Parameters) (β : BinaryWord) :
    p.baselineProfile ∈ SetFamily.freeLimitProfiles (ClockedOrdinaryCompiler.family p β : Set _) := by
  have ht := ReservoirRolePattern.profile_tendsto p.scalar p.baselineWeight p.baselineWeight_probability
  apply (SetFamily.isCompact_freeLimitProfiles (ClockedOrdinaryCompiler.family p β : Set _)).isClosed.mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have hprob := ReservoirRolePattern.finite_probability (n+1) (Nat.succ_pos n)
    p.baselineWeight p.baselineWeight_probability
  refine ⟨SetFamily.isLimitProfile_weighted _ _ hprob,?_⟩
  intro A hA
  exact A.2.weightedHomDensity_eq_zero_of_homFree _
    (ClockedOrdinaryCompiler.rooted_homFree p β _ (p.reservoir_rooted_free β (n+1)) A hA) _

theorem Parameters.baselineProfile_test (p : Parameters) (b : Bool) :
    p.baselineProfile (p.finiteTest b) = 0 := by
  have ht := (tendsto_pi_nhds.mp (ReservoirRolePattern.profile_tendsto p.scalar p.baselineWeight
    p.baselineWeight_probability)) (p.finiteTest b)
  have he (n : ℕ) : SetFamily.weightedProfile (FiniteReservoirModel.graph p.scalar (n+1))
      (ReservoirRolePattern.finiteWeights (n+1) p.baselineWeight) (p.finiteTest b) = 0 := by
    unfold SetFamily.weightedProfile Parameters.finiteTest
    rw [RGraph.weightedHomDensity_source_ofRGraph _ _ _
      (ReservoirRolePattern.finite_probability _ (Nat.succ_pos n) _ p.baselineWeight_probability).2]
    exact p.test_weightedDensity_reservoir b (n+1) _
  exact tendsto_nhds_unique ht
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
      (Eventually.of_forall (fun n => (he n).symm)))

noncomputable def Parameters.baselineRoleCount (p : Parameters) : ℕ :=
  Fintype.card (p.Roots ⊕ p.PhysicalKinds)

noncomputable def Parameters.baselineNumbering (p : Parameters) :
    p.Roots ⊕ p.PhysicalKinds ≃ Fin p.baselineRoleCount := Fintype.equivFin _

noncomputable def Parameters.numberedBaselinePattern (p : Parameters) :
    FiniteRolePattern (Fin p.baselineRoleCount) 3 := p.baselinePattern.relabel p.baselineNumbering

noncomputable def Parameters.numberedBaselineWeight (p : Parameters) : Fin p.baselineRoleCount → ℝ :=
  pushforwardWeight p.baselineNumbering p.baselineWeight

theorem Parameters.baselineRoleCount_pos (p : Parameters) : 0 < p.baselineRoleCount :=
  Fintype.card_pos_iff.mpr inferInstance

theorem Parameters.numberedBaselineWeight_probability (p : Parameters) :
    ProbabilityWeights p.numberedBaselineWeight :=
  pushforwardWeight_probability _ _ p.baselineWeight_probability

noncomputable def Parameters.baselineCounts (p : Parameters) (n : ℕ) : Fin p.baselineRoleCount → ℕ :=
  FiniteRolePattern.roundedCounts p.numberedBaselineWeight p.numberedBaselineWeight_probability n

theorem Parameters.baselineCounts_balanced (p : Parameters) :
    Registry.Structural.BalancedCounts p.numberedBaselineWeight p.baselineCounts := by
  intro n
  exact ⟨FiniteRolePattern.roundedCounts_sum _ _ n,
    FiniteRolePattern.roundedCounts_floor_ceil _ _ n⟩

theorem Parameters.numberedBaseline_profile (p : Parameters) :
    p.numberedBaselinePattern.profile p.numberedBaselineWeight = p.baselineProfile :=
  FiniteRolePattern.profile_relabel _ _ _

theorem baseline_extremal_nonhalting (β : BinaryWord) (hβ : ¬WordHalts β) :
    fixed.baselineProfile ∈ SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family fixed β) := by
  refine ⟨fixed.baselineProfile_free β,?_⟩
  change fixed.baselineProfile (SetFamily.edgeTest 3) = _
  rw [fixed.baselineProfile_edge]
  exact ((ClockedOrdinaryCompiler.nonhalting_density_iff β).mpr hβ).symm

end TuranUniversality.StructuralThree.ClockedFixedParameters
