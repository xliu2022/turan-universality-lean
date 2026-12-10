module

public import TuranUniversality.StructuralThree.StructuralMachineSemantics

/-!
# Actual compiled seeded cylinders certify WordHalts

This specializes the actual-graph machine readback to one fixed finite
universal interpreter whose correctness has already been proved.  The only
input-dependent table is the exact finite tape prefix for encodeWord beta.
There is no externally supplied machine-correctness hypothesis.
-/

@[expose] public section

namespace TuranUniversality.StructuralThree.StructuralUniversalMachine

open TuranUniversality.Computation StructuralPhysicalTypes RootedGraphSplit
  StructuralCausalCylinder

abbrev State := CausalLocalSystem.State TapeAlphabet UniversalCausalInterpreter.MachineState

noncomputable def rules (β : BinaryWord) :
    List (StructuralWindowCompiler.Rule (Kind State CausalLocalSystem.terminal)) :=
  StructuralMachineSemantics.tableRules UniversalCausalInterpreter.machine (tapeInput (encodeWord β))

universe u v
variable (β : BinaryWord)
  {Roots : Type u} [Fintype Roots] [DecidableEq Roots]
  {Data : Type v} [DecidableEq Data]
  {q : ℕ} (P : RGraph (Fin q) 3)
  (E : Kind State CausalLocalSystem.terminal → Finset (Finset Roots)) (block : Roots → Block)
  (H : RGraph (Roots ⊕ Data) 3)
  (hH : RootedGraphPatterns.Free
    (StructuralWindowCompiler.rootedFamily CausalLocalSystem.terminal
      CausalLocalSystem.initial CausalLocalSystem.seed P E block (rules β)) H)
  (S : Finset Data) (hcover : DecodedMatchingExtraction.Covered (outer H) S)
  {x : Data → ℝ} {p c b b₀ b₁ : Data}

/-- A phase witness and its actual finite initial-to-terminal cylinder in
the concrete compiled forbidden family force the literal binary input to
halt.  All finite machine, wall, prefix, and terminal checks are discharged
by the family avoidance and the already extracted cylinder certificate. -/
theorem phase_cylinder_wordHalts
    (C : Certificate CausalLocalSystem.terminal CausalLocalSystem.initial CausalLocalSystem.seed
      P E block H
      (StructuralWindowCompiler.causal_avoidance CausalLocalSystem.terminal
        CausalLocalSystem.initial CausalLocalSystem.seed P E block (rules β) H hH)
      S hcover x p c b)
    (W : StructuralPhaseCompletion.Witness CausalLocalSystem.terminal
      CausalLocalSystem.initial CausalLocalSystem.seed E block H S p c b₀ b₁) :
    WordHalts β := by
  apply (UniversalCausalInterpreter.machine_correct β).mp
  exact StructuralMachineSemantics.phase_cylinder_halts UniversalCausalInterpreter.machine
    (tapeInput (encodeWord β)) P E block H hH S hcover C W

end TuranUniversality.StructuralThree.StructuralUniversalMachine
