module

public import TuranUniversality.StructuralThree.ClockedNonhaltingRanks
public import TuranUniversality.StructuralThree.ClockedOptimizers
public import TuranUniversality.RegistryStructuralV5Statement

@[expose] public section

/-! # The literal strengthened V5 statement from its sole remaining inclusion

All effectivity, rank suspension, fixed data, nonhalting edit stability,
phase realization and individual test coordinates are already actual
theorems.  This module assembles them with one explicit input: every
ordinary halting extremal profile belongs to one of the two actual
optimizing phase images.  It does not assert that input or an unconditional
proof of strengthened Theorem 1.3.
-/

namespace TuranUniversality.StructuralThree.ClockedV5Assembly

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralSuspension StructuralSuspension.SuspensionProfiles
  Registry.Structural Registry.StructuralV5

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The one unassembled direction concerns the actual ordinary compiler
and the already proved unique optimizers, at rank three only. -/
def ReverseInclusion (p : Parameters) : Prop :=
  ∀ (β : BinaryWord) (A : History p β),
    SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) ⊆
      p.phaseImage β A false (ClockedOptimizers.optimizer p β A false) ∪
        p.phaseImage β A true (ClockedOptimizers.optimizer p β A true)

theorem exactTwoPhases_of_reverse (p : Parameters) (hreverse : ReverseInclusion p)
    (β : BinaryWord) (A : History p β) :
    ExactTwoPhases (ClockedOrdinaryCompiler.family p β) (decodeGraphCode (forbiddenCompiler β))
      (p.finiteTest false) (p.finiteTest true) := by
  obtain ⟨w,c,hc,hw,hspaces,hdis,hfalse,htrue⟩ := p.exists_extremal_phase_images β A
  have he (b : Bool) : w b = ClockedOptimizers.optimizer p β A b :=
    ClockedOptimizers.unique p β A b (w b) (hw b).1 (hw b).2
  have hcoverage : SetFamily.extremalProfiles (ClockedOrdinaryCompiler.family p β) ⊆
      p.phaseImage β A false (w false) ∪ p.phaseImage β A true (w true) := by
    simpa only [he false,he true] using hreverse β A
  refine ⟨c,hc,fun b => p.phaseImage β A b (w b),
    Set.Subset.antisymm hcoverage (Set.union_subset (hspaces false).2.2.1 (hspaces true).2.2.1),hdis,?_⟩
  intro b
  refine ⟨(hspaces b).1,(hspaces b).2.1,(hspaces b).2.2.2,?_⟩
  intro W hW
  cases b
  · exact ⟨congrArg Prod.fst (hfalse W hW),congrArg Prod.snd (hfalse W hW)⟩
  · exact ⟨congrArg Prod.fst (htrue W hW),congrArg Prod.snd (htrue W hW)⟩

theorem suspended_exactTwoPhases (p : Parameters) (hreverse : ReverseInclusion p)
    (s : ℕ) (β : BinaryWord) (hβ : WordHalts β) :
    ExactTwoPhases (ClockedRankCompiler.family p (s+3) β) (decodeGraphCode (forbiddenCompiler β))
      (p.suspendedTest s false) (p.suspendedTest s true) := by
  rw [ClockedRankCompiler.family_add]
  exact exactTwoPhases_suspension (ClockedOrdinaryCompiler.family p β) s
    (ClockedRankCompiler.base_has_edges p β) p.theta_gt_three_quarters
    (ClockedRankCompiler.base_density_lower p β) (decodeGraphCode (forbiddenCompiler β))
    (p.finiteTest false) (p.finiteTest true)
    (p.finiteTest_noExactTransversal false) (p.finiteTest_noIsolates false)
    (p.finiteTest_noExactTransversal true) (p.finiteTest_noIsolates true)
    ((p.finiteTest_order false).trans (p.finiteTest_order true).symm)
    (exactTwoPhases_of_reverse p hreverse β (canonicalHistory p β hβ))

theorem familyRankSpecification_add (p : Parameters) (hreverse : ReverseInclusion p) (s : ℕ) :
    FamilyRankSpecification (s+3) forbiddenCompiler (ClockedRankCompiler.family p (s+3)) := by
  refine ⟨ClockedRankCompiler.theta p (s+3),s+p.baselineRoleCount,
    numberedSuspension p.numberedBaselinePattern s,
    numberedSuspensionWeight s p.numberedBaselineWeight,
    numberedSuspensionCounts s p.numberedBaselineWeight p.numberedBaselineWeight_probability,
    p.suspendedTest s false,p.suspendedTest s true,
    (ClockedRankCompiler.theta_bounds p (s+3)).1,(ClockedRankCompiler.theta_bounds p (s+3)).2,
    ClockedRankCompiler.theta_algebraic p (s+3),?_,
    numberedSuspensionWeight_probability s p.numberedBaselineWeight p.numberedBaselineWeight_probability,
    numberedSuspensionCounts_balanced s p.numberedBaselineWeight p.numberedBaselineWeight_probability,?_⟩
  · have := p.baselineRoleCount_pos
    omega
  · intro β
    exact ⟨ClockedNonhaltingRanks.complete_nonhalting_branch_add p s β,
      fun hβ => ⟨(ClockedRankCompiler.halting_density_iff_add p s β).mpr hβ,
        suspended_exactTwoPhases p hreverse s β hβ⟩⟩

theorem rankSpecification (p : Parameters) (hreverse : ReverseInclusion p)
    (r : ℕ) (hr : 3 ≤ r) :
    RankSpecification r forbiddenCompiler (ClockedRankCompiler.compiler p r) := by
  change FamilyRankSpecification r forbiddenCompiler (ClockedRankCompiler.family p r)
  obtain ⟨s,rfl⟩ : ∃ s,r=s+3 := ⟨r-3,by omega⟩
  exact familyRankSpecification_add p hreverse s

theorem statementFor (p : Parameters) (hreverse : ReverseInclusion p) : StatementFor forbiddenCompiler := by
  refine ⟨ClockedRankCompiler.compiler p,ClockedRankCompiler.compiler_computable p,?_,
    rankSpecification p hreverse⟩
  intro r _
  exact ClockedRankCompiler.compiler_fixed_primrec p r

theorem innerDichotomy : InnerDichotomy forbiddenCompiler :=
  ⟨tau3,tau3_bounds.1,tau3_bounds.2,fun β => ⟨forbiddenCompiler_has_edges β,
    forbiddenCompiler_density_eq_iff β,forbiddenCompiler_density_strict_iff β⟩⟩

/-- Conditional assembly of the literal public target.  The sole
remaining premise is stated explicitly by `ReverseInclusion`. -/
theorem structuralV5Statement_of_reverseInclusion (p : Parameters)
    (hreverse : ReverseInclusion p) : Registry.structuralV5Statement :=
  ⟨forbiddenCompiler,forbiddenCompiler_primrec,innerDichotomy,statementFor p hreverse⟩

end TuranUniversality.StructuralThree.ClockedV5Assembly
