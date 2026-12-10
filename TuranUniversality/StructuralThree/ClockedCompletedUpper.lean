module

public import TuranUniversality.StructuralThree.StructuralClockedUpper
public import TuranUniversality.StructuralThree.CompletedPhaseOptimizers
public import TuranUniversality.StructuralThree.ClockedFramePinning
public import TuranUniversality.StructuralThree.PositiveInnerWitness
public import TuranUniversality.Effective.InputEncoding

/-!
# The fixed actual catalogue has a common completed upper bound

The coefficient is the genuine ordinary inner density divided by six.
Its positivity and uniform cap are proved properties of the existing
singleton compiler.  The actual rigid root/port symmetry identifies the
two completed maxima, and every legal decorated score is bounded by
this common value.  All parameter and optimization premises are discharged.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedCompletedUpper

open Turing TuranUniversality.Computation Effective ClockedFixedParameters
  StructuralPhysicalTypes RootedGraphSplit CompletedProfile

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

noncomputable def innerCoefficient (β : BinaryWord) : ℝ :=
  turanDensity (decodeGraph (forbiddenCompiler β)) / 6

theorem innerCoefficient_pos (β : BinaryWord) : 0 < innerCoefficient β :=
  div_pos (PositiveInnerWitness.density_pos β) (by norm_num)

theorem innerCoefficient_le (β : BinaryWord) : innerCoefficient β ≤ ConcreteInnerGap.uniformUpper :=
  ConcreteInnerGap.forbiddenCompiler_density_le β

abbrev History (p : Parameters) (β : BinaryWord) :=
  ClockedLocalSystem.AcceptingHistory (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))

noncomputable def canonicalHistory (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) : History p β :=
  ClockedLocalSystem.canonicalHistory (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))
    (tapeInput_nonempty _) ((p.machine_correct β).mpr hβ)

abbrev Core {p : Parameters} {β : BinaryWord} (A : History p β) :=
  CylinderPhysicalModel.Vertex A.height (A.interior + 2)

abbrev ProfileCoord {p : Parameters} {β : BinaryWord} (A : History p β) :=
  Coord p.Roots (Core A) p.PhysicalKinds

noncomputable def presentation (p : Parameters) {β : BinaryWord} (A : History p β) (phase : Bool) :=
  ClockedPhysicalCore.presentation (StatePadding.universalMachine p.padding)
    A.rows A.initial A.terminal A.steps p.scalar p.modules phase

noncomputable def completedScore (p : Parameters) {β : BinaryWord} (A : History p β)
    (phase : Bool) (q : ProfileCoord A → ℝ) : ℝ :=
  score (presentation p A phase) CylinderPhysicalModel.payload (innerCoefficient β) q

universe u

/-- This quantifies over actual finite covered, declared outer graphs;
the input coefficient may be any genuine inner score below its density. -/
def DecoratedUpperBound (p : Parameters) (β : BinaryWord) (F : ℝ) : Prop :=
  ∀ (Data : Type u) [Fintype Data] [DecidableEq Data],
    ∀ (H : RGraph (p.Roots ⊕ Data) 3), RootShadow.IsOuter H →
    RootedGraphPatterns.Free (p.rootedFamily β) H →
    DecodedMatchingExtraction.Covered (outer H) Finset.univ →
    ∀ (kind : Data → p.PhysicalKinds),
      (∀ a, GuardedRootCode.candidates (codePairs p.scalar.codes) (outer H) a = {kind a}) →
    ∀ (z : p.Roots → ℝ) (x : Data → ℝ) (a : Data),
      ProbabilityWeights (Sum.elim z x) →
      GuardedRootCode.candidates (codePairs p.scalar.codes) (outer H) a =
        {payload (StructuralClockedMachine.terminal p.padding)} →
    ∀ (κ : ℝ), κ ≤ innerCoefficient β → StructuralDecoratedCylinder.score H z x κ a ≤ F

theorem decorated_bound_of_completed (p : Parameters) (β : BinaryWord) (A : History p β) (F : ℝ)
    (hmacro : p.scalar.macroMaximum ≤ F)
    (hF : ∀ b q, ProbabilityWeights q → completedScore p A b q ≤ F) :
    DecoratedUpperBound.{u} p β F := by
  intro Data _ _ H houter hH hcover kind hdecl z x a hp hdecl_a κ hκ
  exact StructuralClockedUpper.score_le_completed_bound_at_thresholds
    (StatePadding.universalMachine p.padding) (tapeInput (encodeWord β))
    (decodeGraph (forbiddenCompiler β)) p.scalar p.modules H houter hH hcover kind hdecl A
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
    (2 * p.moduleHalf) (2 * p.moduleHalf) p.thresholds z x a hp hdecl_a
    κ (innerCoefficient β) F ConcreteInnerGap.uniformUpper_bounds.1.le hκ
    (innerCoefficient_le β) OrdinaryConcreteDeclaredReduction.uniformUpper_le hmacro hF

/-- One pair of actual, strictly positive optimizers has a common value
which bounds every legal decorated graph for this fixed catalogue and
input.  No additional numerical, phase-symmetry, or score premise remains. -/
theorem exists_optimizers_and_global_bound (p : Parameters) (β : BinaryWord) (A : History p β) :
    ∃ v : Bool → ProfileCoord A → ℝ, ∃ F : ℝ,
      (∀ b, ProbabilityWeights (v b) ∧ completedScore p A b (v b) = F ∧
        (∀ q, ProbabilityWeights q → completedScore p A b q ≤ F) ∧
        (∀ i, 0 < core (v b) i) ∧ p.scalar.BlockConstant (root (v b))) ∧
      p.scalar.macroMaximum < F ∧
      (∀ b, v (!b) = v b ∘ CylinderPhysicalTyping.Labeling.coordinateSwap) ∧
      (∀ b, aggregate (presentation p A b).kind (v (!b)) =
        aggregate (presentation p A b).kind (v b)) ∧
      (∀ b, core (v (!b)) CylinderPhysicalModel.payload = core (v b) CylinderPhysicalModel.payload) ∧
      DecoratedUpperBound.{u} p β F := by
  let L := ClockedPhysicalCore.labeling (StatePadding.universalMachine p.padding)
    A.rows A.initial A.terminal A.steps
  obtain ⟨v, hv, hswap, hagg, hmass, hcommon⟩ :=
    L.exists_symmetric_completed_optimizers p.code p.inside
      OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
      (2 * p.moduleHalf) p.admissible ConcreteInnerGap.uniformUpper_bounds.1
      OrdinaryConcreteDeclaredReduction.uniformUpper_le A.width_le_height
      ⟨∅, by simp⟩ (innerCoefficient β) (innerCoefficient_pos β) (innerCoefficient_le β)
  let F := completedScore p A false (v false)
  have hattain (b : Bool) : completedScore p A b (v b) = F := by
    cases b
    · rfl
    · exact hcommon.symm
  have hupper (b : Bool) (q : ProfileCoord A → ℝ) (hq : ProbabilityWeights q) :
      completedScore p A b q ≤ F := ((hv b).2.1 q hq).trans_eq (hattain b)
  have hgain : p.scalar.macroMaximum < F := (hv false).2.2.1
  refine ⟨v, F, (fun b => ⟨(hv b).1, hattain b, hupper b, (hv b).2.2.2.1, (hv b).2.2.2.2⟩),
    hgain, hswap, ?_, hmass, decorated_bound_of_completed p β A F hgain.le hupper⟩
  intro b
  exact hagg b

/-- The preceding global bound uses the actual unique accepting history,
constructed from literal WordHalts by the proved universal machine. -/
theorem halting_optimizers_and_global_bound (p : Parameters) (β : BinaryWord) (hβ : WordHalts β) :
    ∃ v : Bool → ProfileCoord (canonicalHistory p β hβ) → ℝ, ∃ F : ℝ,
      (∀ b, ProbabilityWeights (v b) ∧ completedScore p (canonicalHistory p β hβ) b (v b) = F ∧
        (∀ q, ProbabilityWeights q → completedScore p (canonicalHistory p β hβ) b q ≤ F) ∧
        (∀ i, 0 < core (v b) i) ∧ p.scalar.BlockConstant (root (v b))) ∧
      p.scalar.macroMaximum < F ∧
      (∀ b, v (!b) = v b ∘ CylinderPhysicalTyping.Labeling.coordinateSwap) ∧
      (∀ b, aggregate (presentation p (canonicalHistory p β hβ) b).kind (v (!b)) =
        aggregate (presentation p (canonicalHistory p β hβ) b).kind (v b)) ∧
      (∀ b, core (v (!b)) CylinderPhysicalModel.payload = core (v b) CylinderPhysicalModel.payload) ∧
      DecoratedUpperBound.{u} p β F :=
  exists_optimizers_and_global_bound p β (canonicalHistory p β hβ)

end TuranUniversality.StructuralThree.ClockedCompletedUpper
