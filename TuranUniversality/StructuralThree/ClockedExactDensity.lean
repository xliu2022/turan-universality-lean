module

public import TuranUniversality.StructuralThree.CompletedDensityCoefficient
public import TuranUniversality.StructuralThree.ClockedGlobalUpper
public import TuranUniversality.StructuralThree.ClockedHaltingLower
public import TuranUniversality.Effective.ClockedOrdinaryCompiler

/-! # Exact ordinary density of the actual completed halting cores

The genuine inner coefficient is the ordinary inner density divided by
six. All completed probability profiles are realized in ordinary density
by finite core/reservoir/inner approximants. The actual global upper bound
then identifies the ordinary density with six times the common optimized
value of the two literal phase cores. This also transfers to the explicit
primitive-recursive ordinary compiler.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedExactDensity

open TuranUniversality.Computation Effective ClockedFixedParameters
  ClockedCompletedUpper CompletedProfile CylinderPhysicalModel

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

theorem completed_score_le_density (p : Parameters) (β : BinaryWord) (A : History p β)
    (phase : Bool) (w : ProfileCoord A → ℝ) (hw : ProbabilityWeights w) :
    6 * completedScore p A phase w ≤
      familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β) := by
  obtain ⟨r, s, hrs⟩ := ClockedHaltingLower.roots_distinct p
  let C := presentation p A phase
  let L := StructuralWindowCompiler.family (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding)
    (StructuralClockedMachine.rules p.padding β)
  have hkind : C.kind payload =
      StructuralPhysicalTypes.payload (StructuralClockedMachine.terminal p.padding) := rfl
  have hfree : ∀ n : ℕ, ∀ K : RGraph
      (p.Roots ⊕ (Core A ⊕ FiniteCompletedScore.Reservoir p.PhysicalKinds n)) 3,
      DecodedGuardedPatterns.Free (codePairs p.scalar.codes) p.scalar.rootBlock L
        (FiniteCompletedScore.presentation C n).graph K := by
    intro n K
    exact ClockedPhysicalCore.reservoir_rules_free (StatePadding.universalMachine p.padding)
      A.rows A.initial A.terminal A.steps (tapeInput (encodeWord β))
      ((A.rows 0).prefix_of_valid _ A.input_valid) p.scalar p.modules phase Prod.fst
      p.thresholds.ambiguity.roots_pos K
  exact CompletedDensityCoefficient.score_le_density C payload
    (StructuralPhysicalTypes.payload (StructuralClockedMachine.terminal p.padding))
    hkind r s hrs L (StructuralWindowCompiler.positive _ _ _ _) hfree
    (decodeGraph (forbiddenCompiler β)) (forbiddenCompiler_has_edges β) w hw

theorem completed_score_le_compiled_density (p : Parameters) (β : BinaryWord) (A : History p β)
    (phase : Bool) (w : ProfileCoord A → ℝ) (hw : ProbabilityWeights w) :
    6 * completedScore p A phase w ≤
      familyTuranDensity (ClockedOrdinaryCompiler.family p β) := by
  rw [ClockedOrdinaryCompiler.density_eq]
  exact completed_score_le_density p β A phase w hw

universe u

/-- The common completed optimum is exactly the ordinary density. Every
weighting of every ordinary-free finite graph obeys that same sharp bound. -/
theorem exists_optimizers_exact_density (p : Parameters) (β : BinaryWord) (A : History p β) :
    ∃ v : Bool → ProfileCoord A → ℝ, ∃ F : ℝ,
      (∀ b, ProbabilityWeights (v b) ∧ completedScore p A b (v b) = F ∧
        (∀ q, ProbabilityWeights q → completedScore p A b q ≤ F) ∧
        (∀ i, 0 < core (v b) i) ∧ p.scalar.BlockConstant (root (v b))) ∧
      p.scalar.macroMaximum < F ∧
      familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β) = 6 * F ∧
      familyTuranDensity (ClockedOrdinaryCompiler.family p β) = 6 * F ∧
      (∀ b, v (!b) = v b ∘ CylinderPhysicalTyping.Labeling.coordinateSwap) ∧
      (∀ b, aggregate (presentation p A b).kind (v (!b)) =
        aggregate (presentation p A b).kind (v b)) ∧
      (∀ b, core (v (!b)) payload = core (v b) payload) ∧
      (∀ (V : Type u) [Fintype V] [DecidableEq V], ∀ G : RGraph V 3,
        familyFree (ClockedWordHalting.family p.padding p.scalar β) G →
        ∀ x, ProbabilityWeights x → G.edgePolynomial x ≤ F) := by
  obtain ⟨v, F, hv, hgain, hswap, hagg, hmass, hbound⟩ :=
    exists_optimizers_and_global_bound.{0} p β A
  have hlow := completed_score_le_density p β A false (v false) (hv false).1
  rw [(hv false).2.1] at hlow
  have hd := le_antisymm (ClockedGlobalUpper.density_le p β F hgain.le hbound) hlow
  refine ⟨v, F, hv, hgain, hd, ?_, hswap, hagg, hmass, ?_⟩
  · rw [ClockedOrdinaryCompiler.density_eq, hd]
  · intro V _ _ G hG x hx
    exact ClockedGlobalUpper.ordinary_score_le p β F hgain.le hbound G hG x hx

theorem halting_optimizers_exact_density (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    ∃ v : Bool → ProfileCoord (canonicalHistory p β hβ) → ℝ, ∃ F : ℝ,
      (∀ b, ProbabilityWeights (v b) ∧ completedScore p (canonicalHistory p β hβ) b (v b) = F ∧
        (∀ q, ProbabilityWeights q → completedScore p (canonicalHistory p β hβ) b q ≤ F) ∧
        (∀ i, 0 < core (v b) i) ∧ p.scalar.BlockConstant (root (v b))) ∧
      p.scalar.macroMaximum < F ∧
      familyTuranDensity (ClockedWordHalting.family p.padding p.scalar β) = 6 * F ∧
      familyTuranDensity (ClockedOrdinaryCompiler.family p β) = 6 * F ∧
      (∀ b, v (!b) = v b ∘ CylinderPhysicalTyping.Labeling.coordinateSwap) ∧
      (∀ b, aggregate (presentation p (canonicalHistory p β hβ) b).kind (v (!b)) =
        aggregate (presentation p (canonicalHistory p β hβ) b).kind (v b)) ∧
      (∀ b, core (v (!b)) payload = core (v b) payload) ∧
      (∀ (V : Type u) [Fintype V] [DecidableEq V], ∀ G : RGraph V 3,
        familyFree (ClockedWordHalting.family p.padding p.scalar β) G →
        ∀ x, ProbabilityWeights x → G.edgePolynomial x ≤ F) :=
  exists_optimizers_exact_density p β (canonicalHistory p β hβ)

end TuranUniversality.StructuralThree.ClockedExactDensity
