module

public import TuranUniversality.StructuralThree.ClockedOrdinaryUpper
public import TuranUniversality.StructuralThree.FiniteReservoirDensity

@[expose] public section

/-! # The exact ordinary baseline for every nonhalting input

The fixed actual ordinary family has density at least the same algebraic
baseline on every input. Finite legal reservoir graphs prove this lower
bound. Combined with actual machine soundness, nonhalting inputs have
density exactly that baseline. The halting strict inequality and the full
extremal-space conclusions are not asserted here.
-/

namespace TuranUniversality.StructuralThree.ClockedOrdinaryDensity

open Weighted TuranUniversality.Computation Effective ClockedFixedParameters

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000

/-- Every actual clocked-machine table window contains a horizontal arrow. -/
theorem clocked_window_positive_horizontal (M : Turing.TM0.Machine TapeAlphabet
      (StatePadding.MachineState fixed.padding)) (input : List TapeAlphabet)
    (R : StructuralWindowCompiler.Rule
      (StructuralPhysicalTypes.Kind (StructuralClockedMachine.State fixed.padding)
        (StructuralClockedMachine.terminal fixed.padding)))
    (hR : R ∈ StructuralClockedMachineSemantics.tableRules M input) : 0 < R.horizontal := by
  simp only [StructuralClockedMachineSemantics.tableRules, List.mem_cons,
    List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · norm_num [StructuralClockedMachineSemantics.horizontalRule, StructuralMachineWindows.stateRule]
  · norm_num [StructuralClockedMachineSemantics.machineTransitionRule,
      StructuralMachineWindows.transitionRule, StructuralMachineWindows.stateRule]
  · simp [StructuralClockedMachineSemantics.machinePrefixRule, StructuralMachineWindows.stateRule,
      CausalLocalSystem.inputSymbols]

/-- The lower bound is uniform in the input and does not assume halting. -/
theorem baseline_le_density (β : BinaryWord) :
    ClockedOrdinaryUpper.theta ≤ familyTuranDensity (ClockedOrdinaryUpper.family β) := by
  apply FiniteReservoirDensity.macro_le_density
    (StructuralClockedMachine.terminal fixed.padding)
    (StructuralClockedMachine.initial fixed.padding)
    (StructuralClockedMachine.seed fixed.padding)
    fixed.scalar fixed.thresholds.ambiguity.roots_pos fixed.modules
    (decodeGraph (forbiddenCompiler β)) (forbiddenCompiler_has_edges β)
    (StructuralClockedMachine.rules fixed.padding β)
  intro R hR
  exact Or.inl (clocked_window_positive_horizontal
    (StatePadding.universalMachine fixed.padding) (tapeInput (encodeWord β)) R hR)

/-- Exact ordinary Turán density, with the fixed scalar, code, input and
machine parameters all constructed and verified. -/
theorem nonhalting_density (β : BinaryWord) (hβ : ¬ WordHalts β) :
    familyTuranDensity (ClockedOrdinaryUpper.family β) = ClockedOrdinaryUpper.theta :=
  le_antisymm (ClockedOrdinaryUpper.nonhalting_upper β hβ) (baseline_le_density β)

/-- The actual compiler has a fixed algebraic ordinary baseline in (3/4,1)
and realizes it on every nonhalting word. This is one direction of the
eventual structural universality theorem, without the remaining claims. -/
theorem actual_nonhalting_baseline :
    ∃ (θ : ℝ) (F : BinaryWord → Finset (FiniteGraph 3)),
      IsAlgebraic ℚ θ ∧ (3:ℝ)/4 < θ ∧ θ < 1 ∧
      (∀ β, θ ≤ familyTuranDensity (F β)) ∧
      (∀ β, ¬ WordHalts β → familyTuranDensity (F β) = θ) :=
  ⟨ClockedOrdinaryUpper.theta, ClockedOrdinaryUpper.family, ClockedOrdinaryUpper.theta_algebraic,
    ClockedOrdinaryUpper.theta_bounds.1, ClockedOrdinaryUpper.theta_bounds.2,
    baseline_le_density, nonhalting_density⟩

end TuranUniversality.StructuralThree.ClockedOrdinaryDensity
