module

public import TuranUniversality.StructuralThree.StructuralPaddedMachine
public import TuranUniversality.StructuralThree.StructuralBlockParameters
public import TuranUniversality.StructuralThree.OrdinaryConcreteDeclaredReduction
public import TuranUniversality.StructuralThree.MacroAlgebraicity

@[expose] public section

/-! # Fixed actual parameters for the padded universal machine

The concrete inner compiler supplies a positive input-independent gap.
An actual finite state padding supplies enough physical types, after which
the cyclic block construction supplies every fixed numerical threshold.
The chosen catalogue is independent of the binary input. Its actual macro
optimizer is unique, strictly positive and algebraic, and its density
value is algebraic and strictly greater than three quarters.

This file asserts ordinary disjoint perfect-matching codes. A rigid frame
or an effective algorithm isolating the algebraic optimizer is not part
of this existence theorem.
-/

namespace TuranUniversality.StructuralThree.StructuralFixedParameters

open Weighted StructuralPhysicalTypes TuranUniversality.Computation

set_option synthInstance.maxSize 1024

abbrev Kinds (padding : ℕ) :=
  Kind (StructuralPaddedMachine.State padding) (StructuralPaddedMachine.terminal padding)

/-- All fields are fixed finite construction data or proved scalar bounds;
none refers to a particular input graph or to a halting certificate. -/
structure Parameters where
  padding : ℕ
  moduleHalf : ℕ
  baselineHalf : ℕ
  moduleHalf_pos : 0 < moduleHalf
  baselineHalf_pos : 0 < baselineHalf
  module_capacity : Fintype.card (Kinds padding) ≤ moduleHalf
  baseline_capacity : Fintype.card (Kinds padding) ≤ baselineHalf
  admissible : StructuralBlockParameters.Conditions (StructuralPaddedMachine.terminal padding)
    (StructuralBlockParameters.scalar (StructuralPaddedMachine.terminal padding)
      (StructuralPaddedMachine.initial padding) (StructuralPaddedMachine.seed padding)
      moduleHalf baselineHalf moduleHalf_pos baselineHalf_pos module_capacity baseline_capacity)
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper (2*moduleHalf)

abbrev Parameters.Roots (p : Parameters) :=
  StructuralBlockParameters.Roots p.moduleHalf p.baselineHalf

abbrev Parameters.PhysicalKinds (p : Parameters) := Kinds p.padding

noncomputable def Parameters.scalar (p : Parameters) :
    ScalarData p.Roots p.PhysicalKinds Module :=
  StructuralBlockParameters.scalar (StructuralPaddedMachine.terminal p.padding)
    (StructuralPaddedMachine.initial p.padding) (StructuralPaddedMachine.seed p.padding)
    p.moduleHalf p.baselineHalf p.moduleHalf_pos p.baselineHalf_pos
    p.module_capacity p.baseline_capacity

instance (p : Parameters) : Nonempty (p.Roots ⊕ p.PhysicalKinds) :=
  ⟨Sum.inr (payload (StructuralPaddedMachine.terminal p.padding))⟩

theorem parameters_nonempty : Nonempty Parameters := by
  obtain ⟨k, hk⟩ := StructuralPaddedMachine.exists_padding
    OrdinaryConcreteDeclaredReduction.epsilon OrdinaryConcreteDeclaredReduction.epsilon_bounds.1
  obtain ⟨n, N, hn0, hN0, hn, hN, h⟩ := StructuralBlockParameters.exists_parameters
    (StructuralPaddedMachine.terminal k) (StructuralPaddedMachine.initial k)
    (StructuralPaddedMachine.seed k) OrdinaryConcreteDeclaredReduction.epsilon
    ConcreteInnerGap.uniformUpper OrdinaryConcreteDeclaredReduction.epsilon_bounds.1
    OrdinaryConcreteDeclaredReduction.epsilon_bounds.2 hk
  exact ⟨⟨k, n, N, hn0, hN0, hn, hN, h⟩⟩

/-- One catalogue chosen once, before any binary input is supplied. -/
noncomputable def fixed : Parameters := Classical.choice parameters_nonempty

theorem Parameters.modules (p : Parameters) (e : Module) :
    p.scalar.modules e = StructuralPhysicalTypes.modules
      (StructuralPaddedMachine.terminal p.padding) (StructuralPaddedMachine.initial p.padding)
      (StructuralPaddedMachine.seed p.padding) e := rfl

theorem Parameters.thresholds (p : Parameters) :
    StructuralScoreLocalization.Thresholds (StructuralPaddedMachine.terminal p.padding)
      p.scalar OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
      (2*p.moduleHalf) (2*p.moduleHalf) := p.admissible.score

theorem Parameters.unique_positive_maximizer (p : Parameters) :
    ∃! w : p.Roots ⊕ p.PhysicalKinds → ℝ, ProbabilityWeights w ∧
      p.scalar.jointPhi w = p.scalar.macroMaximum ∧ (∀ a, 0 < w a) ∧
      p.scalar.BlockConstant (fun r => w (Sum.inl r)) :=
  StructuralBlockParameters.Conditions.unique_positive_maximizer
    (StructuralPaddedMachine.terminal p.padding) p.scalar
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
    (2*p.moduleHalf) p.admissible

theorem Parameters.optimizer_algebraic (p : Parameters) :
    (∀ a, IsAlgebraic ℚ (p.scalar.maximumWeights a)) ∧
      IsAlgebraic ℚ p.scalar.macroMaximum ∧ IsAlgebraic ℚ (6*p.scalar.macroMaximum) := by
  have h := p.admissible
  exact p.scalar.macro_optimizer_algebraic OrdinaryConcreteDeclaredReduction.epsilon
    (2*p.moduleHalf) h.score.ambiguity.kinds_pos h.score.ambiguity.epsilon_pos
    h.score.ambiguity.epsilon_le h.score.ambiguity.epsilon_mass
    h.score.ambiguity.module_bound h.score.ambiguity.reference_size
    h.score.ambiguity.localization_size h.score.ambiguity.quartic_size
    h.score.root_size h.score.type_size h.blocks h.curvature_base h.curvature_modules

noncomputable def Parameters.theta (p : Parameters) : ℝ := 6*p.scalar.macroMaximum

theorem Parameters.theta_algebraic (p : Parameters) : IsAlgebraic ℚ p.theta :=
  p.optimizer_algebraic.2.2

theorem Parameters.theta_gt_three_quarters (p : Parameters) : (3:ℝ)/4 < p.theta :=
  p.scalar.three_quarters_lt_six_macroMaximum (2*p.moduleHalf)
    p.thresholds.ambiguity.kinds_pos p.thresholds.ambiguity.module_bound
    p.thresholds.ambiguity.reference_size

theorem Parameters.machine_correct (p : Parameters) (β : BinaryWord) :
    (Turing.TM0.eval (StatePadding.universalMachine p.padding)
      (tapeInput (encodeWord β))).Dom ↔ WordHalts β :=
  StructuralPaddedMachine.machine_correct p.padding β

end TuranUniversality.StructuralThree.StructuralFixedParameters
