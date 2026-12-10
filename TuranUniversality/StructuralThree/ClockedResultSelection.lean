module

public import TuranUniversality.StructuralThree.ClockedResultOriginalCoordinates

/-! # Packaging the proved canonical selection of an actual terminal leaf -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedResultClosedCore

open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile ClockedResultAmbiguity

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 32000

universe u
variable (p : Parameters) (β : BinaryWord)
  {Data : Type u} [Fintype Data] [DecidableEq Data]
  (R : ReductionResult p β (Data := Data)) (A : History p β)

abbrev Selection := Σ a : Carrier p β R, Σ phase : Bool, Comparison p β R A phase a

namespace Selection

variable {p β R A} (C : Selection p β R A)

abbrev active : Carrier p β R := C.1
abbrev phase : Bool := C.2.1
abbrev comparison : Comparison p β R A C.phase C.active := C.2.2

def HasBounds : Prop :=
  ambiguity p β R < 1 ∧ R.terminal.active = some (toOriginal p β R C.active) ∧
    ProbabilityWeights (Sum.elim (rootWeight p β R) (dataWeight p β R)) ∧
    C.comparison.ExactExterior (ClockedClosedCore.moduleDefect p β (graph p β R)
      (graph_free p β R) (graph_covered p β R)) ∧
    ClockedExteriorAtoms.AnchorsZero p β (graph p β R) (graph_free p β R)
      (graph_covered p β R) C.comparison.exteriorWeights ∧
    p.scalar.ambiguityGap * ambiguity p β R ≤ densityScore p β - R.score ∧
    ClockedDeclaredMargins.gamma p *
      ClockedNonhaltingDefect.defect p β (graph p β R) (graph_free p β R) (graph_covered p β R)
        C.comparison.exteriorWeights ≤ densityScore p β - R.score ∧
    (ClockedCompletedUpper.innerCoefficient β - R.coefficient) * (dataWeight p β R C.active)^3 ≤
      densityScore p β - R.score ∧
    R.score ≤ completedScore p A C.phase C.comparison.weights ∧
    completedScore p A C.phase C.comparison.weights ≤ densityScore p β

noncomputable def weights : ProfileCoord A → ℝ := C.comparison.weights

noncomputable def originalEmbedding : Core A ↪ Data :=
  ClockedResultClosedCore.originalEmbedding p β R A C.phase C.active C.comparison

noncomputable def originalExteriorWeight : Data → ℝ :=
  ClockedResultClosedCore.originalExteriorWeight p β R A C.phase C.active C.comparison

variable (hC : C.HasBounds)

include hC

theorem retained : ambiguity p β R < 1 := hC.1
theorem original_active : R.terminal.active = some (toOriginal p β R C.active) := hC.2.1
theorem normalized_probability : ProbabilityWeights (Sum.elim (rootWeight p β R) (dataWeight p β R)) := hC.2.2.1
theorem probability : ProbabilityWeights C.weights := C.comparison.probability (C.normalized_probability hC)
theorem closed : C.comparison.ExactExterior (ClockedClosedCore.moduleDefect p β (graph p β R)
    (graph_free p β R) (graph_covered p β R)) := hC.2.2.2.1
theorem anchor_zero : ClockedExteriorAtoms.AnchorsZero p β (graph p β R) (graph_free p β R)
    (graph_covered p β R) C.comparison.exteriorWeights := hC.2.2.2.2.1
theorem ambiguity_budget : p.scalar.ambiguityGap * ambiguity p β R ≤ densityScore p β - R.score := hC.2.2.2.2.2.1
theorem exterior_budget : ClockedDeclaredMargins.gamma p *
    ClockedNonhaltingDefect.defect p β (graph p β R) (graph_free p β R) (graph_covered p β R)
      C.comparison.exteriorWeights ≤ densityScore p β - R.score := hC.2.2.2.2.2.2.1
theorem coefficient_budget : (ClockedCompletedUpper.innerCoefficient β - R.coefficient) *
    (dataWeight p β R C.active)^3 ≤ densityScore p β - R.score := hC.2.2.2.2.2.2.2.1
theorem score_lower : R.score ≤ completedScore p A C.phase C.weights := hC.2.2.2.2.2.2.2.2.1
theorem score_upper : completedScore p A C.phase C.weights ≤ densityScore p β := hC.2.2.2.2.2.2.2.2.2

theorem root_original_eq (r : p.Roots) :
    R.terminal.weights (.inl r) = (1 - ambiguity p β R) * root C.weights r :=
  ClockedResultClosedCore.root_original_eq p β R A C.phase C.active C.comparison (C.retained hC) r

theorem core_original_eq (i : Core A) :
    R.terminal.weights (.inr (C.originalEmbedding i)) =
      (1 - ambiguity p β R) * core C.weights i :=
  ClockedResultClosedCore.core_original_eq p β R A C.phase C.active C.comparison (C.retained hC) i

theorem neutral_original_eq :
    ActualCandidateMass.mass (codePairs p.scalar.codes) R.outerGraph
      (fun c => c = {StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)})
      (fun b => R.terminal.weights (.inr b)) =
      (1 - ambiguity p β R) * reservoir C.weights
        (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) :=
  ClockedResultClosedCore.neutral_original_eq p β R A C.phase C.active C.comparison (C.retained hC)

end Selection

theorem exists_selection (hgain : p.scalar.macroMaximum < R.score) :
    ∃ C : Selection p β R A, C.HasBounds := by
  obtain ⟨a, phase, Q, hw, hactive, hprob, hclosed, hanchor, hamb, hext, hcoeff, hlow, hupp⟩ :=
    exists_comparison_of_gain p β R A hgain
  exact ⟨⟨a, phase, Q⟩, hw, hactive, hprob, hclosed, hanchor, hamb, hext, hcoeff, hlow, hupp⟩

noncomputable def select (hgain : p.scalar.macroMaximum < R.score) : Selection p β R A :=
  Classical.choose (exists_selection p β R A hgain)

theorem select_bounds (hgain : p.scalar.macroMaximum < R.score) : (select p β R A hgain).HasBounds :=
  Classical.choose_spec (exists_selection p β R A hgain)

end TuranUniversality.StructuralThree.ClockedResultClosedCore
