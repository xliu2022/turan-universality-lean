module

public import TuranUniversality.StructuralThree.ClockedReservoirLegality
public import TuranUniversality.StructuralThree.ClockedFramePinning
public import TuranUniversality.StructuralThree.FiniteCompletedScore
public import TuranUniversality.Computation.ClockedAcceptingHistory

@[expose] public section

/-! # Actual legal phase models of the unique accepting history -/

noncomputable section

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open TuranUniversality.Computation Effective CylinderPhysicalModel CylinderPhysicalTyping

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000

abbrev Parameters.History (p : Parameters) (β : BinaryWord) :=
  ClockedLocalSystem.AcceptingHistory (StatePadding.universalMachine p.padding)
    (tapeInput (encodeWord β))

abbrev Parameters.historyLabeling (p : Parameters) (β : BinaryWord) (A : p.History β) :=
  ClockedPhysicalCore.labeling (StatePadding.universalMachine p.padding)
    A.rows A.initial A.terminal A.steps

abbrev Parameters.historyCore (p : Parameters) (β : BinaryWord) (A : p.History β) (phase : Bool) :=
  ClockedPhysicalCore.presentation (StatePadding.universalMachine p.padding)
    A.rows A.initial A.terminal A.steps p.scalar p.modules phase

abbrev Parameters.historyReservoir (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool) (n : ℕ) := FiniteCompletedScore.presentation (p.historyCore β A phase) n

theorem Parameters.historyReservoir_free (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool) (n : ℕ) :
    RootedGraphPatterns.Free (p.rootedFamily β) (p.historyReservoir β A phase n).graph := by
  apply ClockedPhysicalCore.reservoir_rooted_free (StatePadding.universalMachine p.padding)
    A.rows A.initial A.terminal A.steps (tapeInput (encodeWord β))
    ((A.rows 0).prefix_of_valid _ A.input_valid) p.scalar p.modules phase Prod.fst
    p.thresholds.ambiguity.roots_pos (decodeGraph (forbiddenCompiler β))
    (forbiddenCompiler_has_edges β)

end TuranUniversality.StructuralThree.ClockedFixedParameters
