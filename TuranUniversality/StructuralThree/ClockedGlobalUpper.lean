module

public import TuranUniversality.StructuralThree.ClockedCompletedUpper
public import TuranUniversality.StructuralThree.ClockedWordHalting

/-!
# The actual ordinary family is bounded by the common completed value

Protected reduction and quantitative ambiguity deletion discharge all
coverage and declaration assumptions.  The original ordinary graph may
be arbitrary.  Its exact inner decoration supplies the coefficient, which
is bounded by the genuine inner density used by the fixed optimizer.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedGlobalUpper

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  StructuralPhysicalTypes RootedGraphSplit OrdinaryDecoratedReduction

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

universe u v

theorem result_score_le (p : Parameters) (β : BinaryWord) (F : ℝ)
    (hmacro : p.scalar.macroMaximum ≤ F) (hbound : DecoratedUpperBound.{u} p β F)
    {Data : Type u} [Fintype Data] [DecidableEq Data]
    (R : Result (Data := Data) (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes)
      (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
      (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
        (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
        (StructuralClockedMachine.rules p.padding β))) : R.score ≤ F := by
  by_cases hgain : p.scalar.macroMaximum < R.score
  · obtain ⟨z, x, a, hp, _, _, hdecl, hs⟩ :=
      OrdinaryConcreteDeclaredReduction.exists_fully_declared
        (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
        (StructuralClockedMachine.seed p.padding) p.scalar (StructuralClockedMachine.rules p.padding β)
        β R p.modules (2 * p.moduleHalf) p.thresholds.ambiguity hgain
    exact hs.trans (hbound _
      (OrdinaryDeclaredReduction.graph _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_isOuter _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_free _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_covered _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.declaredKind _ _ _ _ _ _ R)
      (OrdinaryDeclaredReduction.graph_declared _ _ _ _ _ _ R)
      z x a hp hdecl R.coefficient R.coefficient_le_density)
  · exact (le_of_not_gt hgain).trans hmacro

/-- Every original rooted probability weighting obeys the bound.  The
comparison does not assert that its weights equal the reducer's weights. -/
theorem rooted_score_le (p : Parameters) (β : BinaryWord) (F : ℝ)
    (hmacro : p.scalar.macroMaximum ≤ F) (hbound : DecoratedUpperBound.{u} p β F)
    {Data : Type u} [Fintype Data] [DecidableEq Data]
    (H : RGraph (p.Roots ⊕ Data) 3) (hH : RootedGraphPatterns.Free (p.rootedFamily β) H)
    (x : p.Roots ⊕ Data → ℝ) (hx : ProbabilityWeights x) : H.edgePolynomial x ≤ F := by
  have hm := (StructuralWindowCompiler.model_iff (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (decodeGraph (forbiddenCompiler β)) (codePairs p.scalar.codes) p.scalar.rootBlock
    (StructuralClockedMachine.rules p.padding β) H).mp hH
  obtain ⟨R, _, _, _, _, hR⟩ := exists_result_of_model (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (StructuralClockedMachine.rules p.padding β)) (outer H) (inner H) (endpointData H) hm x hx
  rw [union_parts] at hR
  exact hR.trans (result_score_le p β F hmacro hbound R)

/-- The actual ordinary forbidden family bounds every finite weighted
free graph, with no canonical, rooted, covered, or declared hypothesis. -/
theorem ordinary_score_le (p : Parameters) (β : BinaryWord) (F : ℝ)
    (hmacro : p.scalar.macroMaximum ≤ F) (hbound : DecoratedUpperBound.{0} p β F)
    {V : Type v} [Fintype V] [DecidableEq V]
    (G : RGraph V 3) (hG : familyFree (ClockedWordHalting.family p.padding p.scalar β) G)
    (x : V → ℝ) (hx : ProbabilityWeights x) : G.edgePolynomial x ≤ F := by
  obtain ⟨D, μ, R, _, hR⟩ := exists_result_of_free (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (StructuralClockedMachine.rules p.padding β)) G
    (StructuralWindowCompiler.positive _ _ _ _) hG x hx
  exact hR.trans (result_score_le p β F hmacro hbound R)

theorem density_le (p : Parameters) (β : BinaryWord) (F : ℝ)
    (hmacro : p.scalar.macroMaximum ≤ F) (hbound : DecoratedUpperBound.{0} p β F) :
    familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β) ≤ 6 * F := by
  have hF : 0 ≤ F := by
    have h := p.theta_gt_three_quarters
    unfold Parameters.theta at h
    linarith
  by_contra hn
  obtain ⟨m, R, hR⟩ := exists_result_of_lt_density (decodeGraph (forbiddenCompiler β))
    (codePairs p.scalar.codes) (payload (StructuralClockedMachine.terminal p.padding)) p.scalar.rootBlock
    (StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
      (StructuralClockedMachine.rules p.padding β))
    (StructuralWindowCompiler.positive _ _ _ _) F hF (lt_of_not_ge hn)
  exact (not_lt_of_ge (result_score_le p β F hmacro hbound R)) hR

/-- Literal halting supplies a fixed finite completed pair whose common
value bounds the actual ordinary Turán density and every finite weighting. -/
theorem halting_ordinary_optimizers (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    ∃ v : Bool → ProfileCoord (canonicalHistory p β hβ) → ℝ, ∃ F : ℝ,
      (∀ b, ProbabilityWeights (v b) ∧ completedScore p (canonicalHistory p β hβ) b (v b) = F ∧
        (∀ q, ProbabilityWeights q → completedScore p (canonicalHistory p β hβ) b q ≤ F) ∧
        (∀ i, 0 < CompletedProfile.core (v b) i) ∧
        p.scalar.BlockConstant (CompletedProfile.root (v b))) ∧
      p.scalar.macroMaximum < F ∧
      familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β) ≤ 6 * F ∧
      (∀ (V : Type v) [Fintype V] [DecidableEq V], ∀ G : RGraph V 3,
        familyFree (ClockedWordHalting.family p.padding p.scalar β) G →
        ∀ x, ProbabilityWeights x → G.edgePolynomial x ≤ F) := by
  obtain ⟨a, F, ha, hgain, _, _, _, hbound⟩ :=
    halting_optimizers_and_global_bound.{0} p β hβ
  exact ⟨a, F, ha, hgain, density_le p β F hgain.le hbound,
    fun _ _ _ G hG x hx => ordinary_score_le p β F hgain.le hbound G hG x hx⟩

end TuranUniversality.StructuralThree.ClockedGlobalUpper
