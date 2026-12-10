module

public import TuranUniversality.StructuralThree.PhaseTestRealization
public import TuranUniversality.StructuralThree.ThreeSlotDensity

@[expose] public section

/-! # Exact ordinary phase-test densities on actual completed finite cores -/

namespace TuranUniversality.StructuralThree.CylinderReservoirLegality

open CylinderPhysicalModel CylinderPhysicalTyping

universe u v
variable {State : Type u} [Fintype State] [DecidableEq State]
  {terminal initial seedFlag : State → Bool} {H W : ℕ} [NeZero W]
  (L : Labeling terminal initial seedFlag H W)
  {Extra : Type v} (extraKind : Extra → StructuralPhysicalTypes.Kind State terminal)

omit [Fintype State] [DecidableEq State] in
@[simp] theorem kind_corePayload : kind L extraKind corePayload = StructuralPhysicalTypes.payload terminal := rfl

omit [Fintype State] [DecidableEq State] in
@[simp] theorem kind_corePhasePort (i : Fin 2) :
    kind L extraKind (corePhasePort i) = StructuralPhysicalTypes.phase terminal := by
  simp [kind,corePhasePort,phasePort,Labeling.kind]

end TuranUniversality.StructuralThree.CylinderReservoirLegality

namespace TuranUniversality.StructuralThree.ClockedFixedParameters

open Weighted Density TuranUniversality.Computation CylinderPhysicalModel CylinderPhysicalTyping
  CylinderReservoirLegality ThreeSlotDensity
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

universe u
variable {Extra : Type u} [Fintype Extra] [DecidableEq Extra]
variable (p : Parameters) {H W : ℕ} [NeZero W]
  (L : Labeling (StructuralClockedMachine.terminal p.padding)
    (StructuralClockedMachine.initial p.padding) (StructuralClockedMachine.seed p.padding) H W)
  (phase : Bool) (inner : RGraph (Vertex H W) 3) (extraKind : Extra → p.PhysicalKinds)

theorem Parameters.test_hom_of_slots
    (f : p.Roots ⊕ Fin 3 → p.Roots ⊕ (Vertex H W ⊕ Extra))
    (hslot : ∀ i, Slot (corePayload : Vertex H W ⊕ Extra) (corePhasePort (if phase then 1 else 0) : Vertex H W ⊕ Extra) (reservoirPhasePresentation p L phase inner extraKind).kind (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) i (f i)) : (p.test phase).IsHom (reservoirPhasePresentation p L phase inner extraKind).graph f := by
  obtain ⟨hr,h0,h1,c,hc,hcn⟩ := (slot_iff (corePayload : Vertex H W ⊕ Extra) (corePhasePort (if phase then 1 else 0) : Vertex H W ⊕ Extra) (reservoirPhasePresentation p L phase inner extraKind).kind (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) f).mp hslot
  let d : Fin 3 → Vertex H W ⊕ Extra := ![(corePayload : Vertex H W ⊕ Extra),(corePhasePort (if phase then 1 else 0) : Vertex H W ⊕ Extra),c]
  have hd (i : Fin 3) : f (Sum.inr i) = Sum.inr (d i) := by
    fin_cases i
    · exact h0
    · exact h1
    · exact hc
  have hk (i : Fin 3) : (reservoirPhasePresentation p L phase inner extraKind).kind (d i) =
      PhysicalFramePinning.frameKind (StructuralClockedMachine.terminal p.padding) i := by
    fin_cases i
    · exact kind_corePayload L extraKind
    · exact kind_corePhasePort L extraKind (if phase then 1 else 0)
    · exact hcn
  apply OrdinaryPhaseTests.saturated_hom (reservoirPhasePresentation p L phase inner extraKind) _ (fun i j hij =>
    Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hij))) _ _ _ (p.rootRepresentative_block none)
    d hk ?_ ?_ f hr hd
  · apply (reservoirPhasePresentation p L phase inner extraKind).relation_pair_edge _ (testModule phase) (p.rootRepresentative_block _)
    have hh := payload_phase_incidence L p.scalar p.modules phase inner extraKind (testModule phase)
      (by cases phase <;> simp [testModule])
    have heq : phasePermutation phase (testModule phase) 0 = (if phase then 1 else 0) := by
      cases phase <;> rfl
    rw [heq] at hh
    exact hh
  · apply (reservoirPhasePresentation p L phase inner extraKind).relation_pair_edge _ 6 (p.rootRepresentative_block _)
    have hh := payload_phase_incidence L p.scalar p.modules phase inner extraKind 6 (by simp)
    have heq : phasePermutation phase 6 0 = (if phase then 1 else 0) := by
      cases phase <;> rfl
    rw [heq] at hh
    exact hh

theorem Parameters.test_hom_iff_slots (β : BinaryWord)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) (reservoirPhasePresentation p L phase inner extraKind).graph)
    (f : p.Roots ⊕ Fin 3 → p.Roots ⊕ (Vertex H W ⊕ Extra)) :
    (p.test phase).IsHom (reservoirPhasePresentation p L phase inner extraKind).graph f ↔ ∀ i, Slot (corePayload : Vertex H W ⊕ Extra) (corePhasePort (if phase then 1 else 0) : Vertex H W ⊕ Extra) (reservoirPhasePresentation p L phase inner extraKind).kind (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) i (f i) := by
  refine ⟨?_,p.test_hom_of_slots L phase inner extraKind f⟩
  intro hf
  obtain ⟨hr,d,hd,hk,_,_⟩ := p.test_hom_pins β phase _ hG f hf
  obtain ⟨_,h0,h1⟩ := p.test_hom_phase_support L phase inner extraKind β phase hG f hf
  apply (slot_iff (corePayload : Vertex H W ⊕ Extra) (corePhasePort (if phase then 1 else 0) : Vertex H W ⊕ Extra) (reservoirPhasePresentation p L phase inner extraKind).kind (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) f).mpr
  refine ⟨hr,h0,h1,d 2,hd 2,?_⟩
  have hq := p.thresholds.ambiguity.roots_pos
  have hh := hk 2
  rw [(reservoirPhasePresentation p L phase inner extraKind).graph_declared hq] at hh
  exact Finset.singleton_inj.mp hh

/-- The selected phase has exactly one payload and one compatible port.
Only the neutral vertex is summed over its entire physical type. -/
theorem Parameters.test_density_phase (β : BinaryWord)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) (reservoirPhasePresentation p L phase inner extraKind).graph)
    (z : p.Roots → ℝ) (x : Vertex H W ⊕ Extra → ℝ) :
    (p.test phase).weightedHomDensity (reservoirPhasePresentation p L phase inner extraKind).graph (Sum.elim z x) =
      (∏ r, z r)*x (corePayload : Vertex H W ⊕ Extra)*x (corePhasePort (if phase then 1 else 0) : Vertex H W ⊕ Extra)*(typePartition (reservoirPhasePresentation p L phase inner extraKind).kind).mass x (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) := by
  rw [← ThreeSlotDensity.mean (corePayload : Vertex H W ⊕ Extra) (corePhasePort (if phase then 1 else 0) : Vertex H W ⊕ Extra) (reservoirPhasePresentation p L phase inner extraKind).kind (StructuralPhysicalTypes.neutral (StructuralClockedMachine.terminal p.padding)) z x]
  apply weightedMean_congr
  intro f
  unfold RGraph.homIndicator
  congr 1
  exact propext (p.test_hom_iff_slots L phase inner extraKind β hG f)

theorem Parameters.test_density_opposite (β : BinaryWord)
    (hG : RootedGraphPatterns.Free (p.rootedFamily β) (reservoirPhasePresentation p L phase inner extraKind).graph)
    (x : p.Roots ⊕ (Vertex H W ⊕ Extra) → ℝ) :
    (p.test (!phase)).weightedHomDensity (reservoirPhasePresentation p L phase inner extraKind).graph x = 0 :=
  RGraph.weightedHomDensity_eq_zero_of_homFree _ _
    (p.wrong_test_homFree L phase inner extraKind β hG) x

end TuranUniversality.StructuralThree.ClockedFixedParameters
