module

public import TuranUniversality.StructuralThree.ClockedClosedCore
public import TuranUniversality.StructuralThree.CompletedConvergence

/-! # The two actual unique optimizers and their positive coordinates -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedOptimizers

open scoped BigOperators
open TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile CylinderPhysicalModel StructuralPhysicalTypes Weighted

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

variable (p : Parameters) (β : BinaryWord) (A : History p β)

theorem exists_unique (phase : Bool) :
    ∃! w : ProfileCoord A → ℝ, ProbabilityWeights w ∧
      ∀ v, ProbabilityWeights v → completedScore p A phase v ≤ completedScore p A phase w := by
  let L := ClockedPhysicalCore.labeling (StatePadding.universalMachine p.padding)
    A.rows A.initial A.terminal A.steps
  exact exists_unique_structural_maximizer (StructuralClockedMachine.terminal p.padding) p.scalar
    OrdinaryConcreteDeclaredReduction.epsilon ConcreteInnerGap.uniformUpper (2 * p.moduleHalf)
    p.admissible ConcreteInnerGap.uniformUpper_bounds.1 OrdinaryConcreteDeclaredReduction.uniformUpper_le
    (presentation p A phase) payload profile
    (fun i => (by norm_num : (1 / 6 : ℝ) ≤ 1).trans (profile_ge_one i)) profile_payload
    (L.presentation_profile_zero p.scalar p.modules phase ⟨∅, by simp⟩)
    (L.presentation_oscillation p.scalar p.modules phase ⟨∅, by simp⟩ A.width_le_height)
    (ClockedCompletedUpper.innerCoefficient β) (innerCoefficient_pos β) (innerCoefficient_le β)

noncomputable def optimizer (phase : Bool) : ProfileCoord A → ℝ :=
  Classical.choose (exists_unique p β A phase)

theorem probability (phase : Bool) : ProbabilityWeights (optimizer p β A phase) :=
  (Classical.choose_spec (exists_unique p β A phase)).1.1

theorem maximal (phase : Bool) (w : ProfileCoord A → ℝ) (hw : ProbabilityWeights w) :
    completedScore p A phase w ≤ completedScore p A phase (optimizer p β A phase) :=
  (Classical.choose_spec (exists_unique p β A phase)).1.2 w hw

theorem unique (phase : Bool) (w : ProfileCoord A → ℝ) (hw : ProbabilityWeights w)
    (hmax : ∀ v, ProbabilityWeights v → completedScore p A phase v ≤ completedScore p A phase w) :
    w = optimizer p β A phase :=
  (Classical.choose_spec (exists_unique p β A phase)).2 w ⟨hw, hmax⟩

theorem score_and_positive (phase : Bool) :
    completedScore p A phase (optimizer p β A phase) = densityScore p β ∧
      (∀ i, 0 < core (optimizer p β A phase) i) ∧
      p.scalar.BlockConstant (root (optimizer p β A phase)) := by
  obtain ⟨v, F, hv, _, _, hd, _⟩ := ClockedExactDensity.exists_optimizers_exact_density.{0} p β A
  have heq : v phase = optimizer p β A phase := unique p β A phase (v phase) (hv phase).1 (by
    intro q hq
    rw [(hv phase).2.1]
    exact (hv phase).2.2.1 q hq)
  have hvalue : F = densityScore p β := by unfold densityScore; rw [hd]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← heq, (hv phase).2.1, hvalue]
  · simpa only [heq] using (hv phase).2.2.2.1
  · simpa only [heq] using (hv phase).2.2.2.2

theorem score_eq (phase : Bool) :
    completedScore p A phase (optimizer p β A phase) = densityScore p β :=
  (score_and_positive p β A phase).1

theorem core_pos (phase : Bool) (i : Core A) : 0 < core (optimizer p β A phase) i :=
  (score_and_positive p β A phase).2.1 i

theorem strict_margins (phase : Bool) :
    (∀ r, 15 / (16 * (Fintype.card p.Roots : ℝ)) < root (optimizer p β A phase) r ∧
      root (optimizer p β A phase) r < 17 / (16 * (Fintype.card p.Roots : ℝ))) ∧
    (∀ k, 7 / (16 * (Fintype.card p.Roots : ℝ)) <
      aggregate (presentation p A phase).kind (optimizer p β A phase) k ∧
      aggregate (presentation p A phase).kind (optimizer p β A phase) k <
        9 / (16 * (Fintype.card p.Roots : ℝ))) := by
  have hgain : p.scalar.macroMaximum < completedScore p A phase (optimizer p β A phase) := by
    rw [score_eq]
    exact macro_lt_densityScore p β A
  exact strict_margins_of_gain (presentation p A phase) payload (optimizer p β A phase)
    (probability p β A phase) (ClockedCompletedUpper.innerCoefficient β) ConcreteInnerGap.uniformUpper
    OrdinaryConcreteDeclaredReduction.epsilon (2 * p.moduleHalf) p.thresholds.ambiguity
    ConcreteInnerGap.uniformUpper_bounds.1.le (innerCoefficient_le β)
    OrdinaryConcreteDeclaredReduction.uniformUpper_le p.thresholds.root_size p.thresholds.type_size hgain

theorem root_pos (phase : Bool) (r : p.Roots) : 0 < root (optimizer p β A phase) r := by
  have hq : (0 : ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  exact (div_pos (by norm_num : (0 : ℝ) < 15) (mul_pos (by norm_num) hq)).trans
    ((strict_margins p β A phase).1 r).1

theorem kind_ne_neutral (phase : Bool) (i : Core A) :
    (presentation p A phase).kind i ≠ neutral (StructuralClockedMachine.terminal p.padding) := by
  change (ClockedPhysicalCore.labeling (StatePadding.universalMachine p.padding)
    A.rows A.initial A.terminal A.steps).kind i ≠ _
  rcases i with c | c | c | i
  · simp [CylinderPhysicalTyping.Labeling.kind, StructuralPhysicalTypes.master, neutral]
  · simp [CylinderPhysicalTyping.Labeling.kind, StructuralPhysicalTypes.horizontal, neutral]
  · simp [CylinderPhysicalTyping.Labeling.kind, StructuralPhysicalTypes.output, neutral]
  · simp only [CylinderPhysicalTyping.Labeling.kind]
    split_ifs <;> simp [StructuralPhysicalTypes.payload, StructuralPhysicalTypes.phase, neutral]

theorem neutral_core_mass_zero (phase : Bool) (w : ProfileCoord A → ℝ) :
    (typePartition (presentation p A phase).kind).mass (core w)
      (neutral (StructuralClockedMachine.terminal p.padding)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  exact False.elim (kind_ne_neutral p β A phase i
    ((mem_typePartition (presentation p A phase).kind _ i).mp hi))

theorem neutral_reservoir_pos (phase : Bool) :
    0 < reservoir (optimizer p β A phase) (neutral (StructuralClockedMachine.terminal p.padding)) := by
  have hq : (0 : ℝ) < Fintype.card p.Roots := by exact_mod_cast p.thresholds.ambiguity.roots_pos
  have hm := ((strict_margins p β A phase).2 (neutral (StructuralClockedMachine.terminal p.padding))).1
  unfold aggregate at hm
  rw [neutral_core_mass_zero, zero_add] at hm
  exact (div_pos (by norm_num : (0 : ℝ) < 7) (mul_pos (by norm_num) hq)).trans hm

/-- Both actual phase optimizers have a single positive lower bound on
every root, every named core coordinate, and the neutral reservoir. -/
theorem exists_positive_floor : ∃ η : ℝ, 0 < η ∧ ∀ phase : Bool,
    (∀ r, η ≤ root (optimizer p β A phase) r) ∧
    (∀ i, η ≤ core (optimizer p β A phase) i) ∧
    η ≤ reservoir (optimizer p β A phase) (neutral (StructuralClockedMachine.terminal p.padding)) := by
  let f : Bool × (p.Roots ⊕ Core A ⊕ Unit) → ℝ := fun t =>
    Sum.elim (root (optimizer p β A t.1))
      (Sum.elim (core (optimizer p β A t.1))
        (fun _ => reservoir (optimizer p β A t.1) (neutral (StructuralClockedMachine.terminal p.padding)))) t.2
  have hf : ∀ t, 0 < f t := by
    rintro ⟨phase, r | i | _⟩
    · exact root_pos p β A phase r
    · exact core_pos p β A phase i
    · exact neutral_reservoir_pos p β A phase
  obtain ⟨η, hη, hb⟩ := exists_positive_lower f hf
  exact ⟨η, hη, fun phase => ⟨fun r => hb (phase, .inl r),
    fun i => hb (phase, .inr (.inl i)), hb (phase, .inr (.inr ()))⟩⟩

end TuranUniversality.StructuralThree.ClockedOptimizers
