module

public import TuranUniversality.StructuralThree.PhaseTestCounting
public import TuranUniversality.StructuralThree.CompletedPhaseAmplitude
public import TuranUniversality.StructuralThree.ClockedPhaseModel

@[expose] public section

/-! # Exact two coordinates on every actual finite clocked phase model

The finite reservoir size disappears from the selected test coordinate.
The other coordinate is zero. The legality premise is discharged for the
literal accepting-history construction.
-/

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted CompletedProfile CylinderPhysicalModel CylinderPhysicalTyping
  CylinderReservoirLegality TuranUniversality.Computation
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000

theorem Parameters.test_density_finite (p : Parameters) {H W : ℕ} [NeZero W]
    (L : Labeling (StructuralClockedMachine.terminal p.padding)
      (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) H W)
    (phase : Bool) (inner : RGraph (Vertex H W) 3) (β : BinaryWord) (n : ℕ) (hn : 0 < n)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β)
      (FiniteCompletedScore.presentation (L.presentation p.scalar p.modules phase inner) n).graph)
    (w : Coord p.Roots (Vertex H W) p.PhysicalKinds → ℝ) :
    (p.test phase).weightedHomDensity
      (FiniteCompletedScore.presentation (L.presentation p.scalar p.modules phase inner) n).graph
      (FiniteCompletedScore.weights n w) = L.phaseAmplitude phase w := by
  change (p.test phase).weightedHomDensity
    (reservoirPhasePresentation p L phase inner (Prod.fst :
      FiniteCompletedScore.Reservoir p.PhysicalKinds n → p.PhysicalKinds)).graph
    (Sum.elim (root w) (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w)))) = _
  rw [p.test_density_phase L phase inner Prod.fst β hG]
  change (∏ r, root w r) * core w payload * core w (phasePort (if phase then 1 else 0)) *
    (typePartition (Sum.elim L.kind Prod.fst)).mass
      (Sum.elim (core w) (FiniteReservoirModel.weights n (reservoir w)))
      (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) = _
  rw [SaturatedReservoirExtension.mass_sum, FiniteReservoirModel.mass n hn]
  rfl

theorem Parameters.history_test_density (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool) (n : ℕ) (hn : 0 < n)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    (p.test phase).weightedHomDensity (p.historyReservoir β A phase n).graph
      (FiniteCompletedScore.weights n w) = (p.historyLabeling β A).phaseAmplitude phase w :=
  p.test_density_finite (p.historyLabeling β A) phase ⟨∅,by simp⟩ β n hn
    (p.historyReservoir_free β A phase n) w

theorem Parameters.history_opposite_test_density (p : Parameters) (β : BinaryWord) (A : p.History β)
    (phase : Bool) (n : ℕ)
    (w : Coord p.Roots (Vertex A.height (A.interior+2)) p.PhysicalKinds → ℝ) :
    (p.test (!phase)).weightedHomDensity (p.historyReservoir β A phase n).graph
      (FiniteCompletedScore.weights n w) = 0 :=
  p.test_density_opposite (p.historyLabeling β A) phase ⟨∅,by simp⟩ Prod.fst β
    (p.historyReservoir_free β A phase n) (FiniteCompletedScore.weights n w)

end TuranUniversality.StructuralThree.ClockedFixedParameters
