module

public import TuranUniversality.StructuralThree.StructuralClockedMachine
public import TuranUniversality.StructuralThree.RigidStructuralParameters
public import TuranUniversality.StructuralThree.OrdinaryConcreteDeclaredReduction
public import TuranUniversality.StructuralThree.MacroAlgebraicity

@[expose] public section

/-! # Fixed clocked-machine parameters with actual rigid root codes

The product machine, its finite alphabet, all seven module blocks, three
rigid code matchings, and numerical localization/curvature thresholds are
chosen independently of the binary input. The scalar optimizer and its
baseline density are algebraic. This file asserts no extremal classification.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted StructuralPhysicalTypes TuranUniversality.Computation

set_option synthInstance.maxSize 1024

abbrev Kinds (padding : ℕ) :=
  Kind (StructuralClockedMachine.State padding) (StructuralClockedMachine.terminal padding)

/-- All fields are fixed finite construction data or proved scalar bounds;
none refers to a particular input graph or to a halting certificate. -/
structure Parameters where
  padding : ℕ
  moduleHalf : ℕ
  baselineHalf : ℕ
  code : RigidScalarConstruction.IndexedCodes (StructuralClockedMachine.terminal padding)
    moduleHalf baselineHalf
  inside : RigidScalarConstruction.Inside (StructuralClockedMachine.terminal padding) code
  rigid : RigidBlockCodes.ThreeCodeRigid
    (kind_card_ge_three (StructuralClockedMachine.terminal padding)) code
  admissible : StructuralBlockParameters.Conditions (StructuralClockedMachine.terminal padding)
    (RigidScalarConstruction.scalar (StructuralClockedMachine.terminal padding)
      (StructuralClockedMachine.initial padding) (StructuralClockedMachine.seed padding) code inside)
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper (2*moduleHalf)

abbrev Parameters.Roots (p : Parameters) :=
  RigidScalarConstruction.Roots p.moduleHalf p.baselineHalf

abbrev Parameters.PhysicalKinds (p : Parameters) := Kinds p.padding

noncomputable def Parameters.scalar (p : Parameters) :
    ScalarData p.Roots p.PhysicalKinds Module :=
  RigidScalarConstruction.scalar (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) p.code p.inside

instance (p : Parameters) : Nonempty (p.Roots ⊕ p.PhysicalKinds) :=
  ⟨Sum.inr (payload (StructuralClockedMachine.terminal p.padding))⟩

theorem parameters_nonempty : Nonempty Parameters := by
  obtain ⟨k, hk⟩ := StructuralClockedMachine.exists_padding
    OrdinaryConcreteDeclaredReduction.epsilon OrdinaryConcreteDeclaredReduction.epsilon_bounds.1
  obtain ⟨n, N, C, hC, hr, h⟩ := RigidStructuralParameters.exists_rigid_parameters
    (StructuralClockedMachine.terminal k) (StructuralClockedMachine.initial k)
    (StructuralClockedMachine.seed k) OrdinaryConcreteDeclaredReduction.epsilon
    ConcreteInnerGap.uniformUpper OrdinaryConcreteDeclaredReduction.epsilon_bounds.1
    OrdinaryConcreteDeclaredReduction.epsilon_bounds.2 hk
  exact ⟨⟨k, n, N, C, hC, hr, h⟩⟩

/-- One catalogue chosen once, before any binary input is supplied. -/
noncomputable def fixed : Parameters := Classical.choice parameters_nonempty

theorem Parameters.modules (p : Parameters) (e : Module) :
    p.scalar.modules e = StructuralPhysicalTypes.modules
      (StructuralClockedMachine.terminal p.padding) (StructuralClockedMachine.initial p.padding)
      (StructuralClockedMachine.seed p.padding) e := rfl

theorem Parameters.thresholds (p : Parameters) :
    StructuralScoreLocalization.Thresholds (StructuralClockedMachine.terminal p.padding)
      p.scalar OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper
      (2*p.moduleHalf) (2*p.moduleHalf) := p.admissible.score

theorem Parameters.unique_positive_maximizer (p : Parameters) :
    ∃! w : p.Roots ⊕ p.PhysicalKinds → ℝ, ProbabilityWeights w ∧
      p.scalar.jointPhi w = p.scalar.macroMaximum ∧ (∀ a, 0 < w a) ∧
      p.scalar.BlockConstant (fun r => w (Sum.inl r)) :=
  StructuralBlockParameters.Conditions.unique_positive_maximizer
    (StructuralClockedMachine.terminal p.padding) p.scalar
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
  StructuralClockedMachine.machine_correct p.padding β

end TuranUniversality.StructuralThree.ClockedFixedParameters
