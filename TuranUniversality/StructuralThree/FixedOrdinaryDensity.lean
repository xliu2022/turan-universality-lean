module

public import TuranUniversality.StructuralThree.FixedOrdinaryUpper
public import TuranUniversality.StructuralThree.FiniteReservoirDensity

@[expose] public section

/-! # The exact ordinary baseline for every nonhalting input

The fixed actual ordinary family has density at least the same algebraic
baseline on every input. Finite legal reservoir graphs prove this lower
bound. Combined with actual machine soundness, nonhalting inputs have
density exactly that baseline. The halting strict inequality and the full
extremal-space conclusions are not asserted here.
-/

namespace TuranUniversality.StructuralThree.FixedOrdinaryDensity

open Weighted TuranUniversality.Computation Effective StructuralFixedParameters

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

/-- The lower bound is uniform in the input and does not assume halting. -/
theorem baseline_le_density (β : BinaryWord) :
    FixedOrdinaryUpper.theta ≤ familyTuranDensity (FixedOrdinaryUpper.family β) := by
  apply FiniteReservoirDensity.macro_le_density
    (StructuralPaddedMachine.terminal fixed.padding)
    (StructuralPaddedMachine.initial fixed.padding)
    (StructuralPaddedMachine.seed fixed.padding)
    fixed.scalar fixed.thresholds.ambiguity.roots_pos fixed.modules
    (decodeGraph (forbiddenCompiler β)) (forbiddenCompiler_has_edges β)
    (StructuralPaddedMachine.rules fixed.padding β)
  intro R hR
  exact Or.inl (FiniteReservoirDensity.machine_window_positive_horizontal
    (StatePadding.universalMachine fixed.padding) (tapeInput (encodeWord β)) R hR)

/-- Exact ordinary Turán density, with the fixed scalar, code, input and
machine parameters all constructed and verified. -/
theorem nonhalting_density (β : BinaryWord) (hβ : ¬ WordHalts β) :
    familyTuranDensity (FixedOrdinaryUpper.family β) = FixedOrdinaryUpper.theta :=
  le_antisymm (FixedOrdinaryUpper.nonhalting_upper β hβ) (baseline_le_density β)

/-- The actual compiler has a fixed algebraic ordinary baseline in (3/4,1)
and realizes it on every nonhalting word. This is one direction of the
eventual structural universality theorem, without the remaining claims. -/
theorem actual_nonhalting_baseline :
    ∃ (θ : ℝ) (F : BinaryWord → Finset (FiniteGraph 3)),
      IsAlgebraic ℚ θ ∧ (3:ℝ)/4 < θ ∧ θ < 1 ∧
      (∀ β, θ ≤ familyTuranDensity (F β)) ∧
      (∀ β, ¬ WordHalts β → familyTuranDensity (F β) = θ) :=
  ⟨FixedOrdinaryUpper.theta, FixedOrdinaryUpper.family, FixedOrdinaryUpper.theta_algebraic,
    FixedOrdinaryUpper.theta_bounds.1, FixedOrdinaryUpper.theta_bounds.2,
    baseline_le_density, nonhalting_density⟩

end TuranUniversality.StructuralThree.FixedOrdinaryDensity
