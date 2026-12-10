module

public import TuranUniversality.StructuralThree.ClockedOptimizers
public import TuranUniversality.StructuralThree.CompletedUniformConvergence

/-! # Uniform convergence and positive margins at the two genuine phases -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedOptimizerConvergence

open scoped BigOperators Topology
open Filter TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile StructuralPhysicalTypes ClockedOptimizers

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

variable (p : Parameters) (β : BinaryWord) (A : History p β)

theorem exists_uniform_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ phase : Bool, ∀ w : ProfileCoord A → ℝ,
      ProbabilityWeights w → densityScore p β - δ ≤ completedScore p A phase w →
        dist w (optimizer p β A phase) < ε := by
  have hex (phase : Bool) : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ProfileCoord A → ℝ,
      ProbabilityWeights w → densityScore p β - δ ≤ completedScore p A phase w →
        dist w (optimizer p β A phase) < ε := by
    have h := exists_score_gap_for_dist (presentation p A phase) CylinderPhysicalModel.payload
      (ClockedCompletedUpper.innerCoefficient β) (optimizer p β A phase)
      (maximal p β A phase) (unique p β A phase) ε hε
    change ∃ δ : ℝ, 0 < δ ∧ ∀ w : ProfileCoord A → ℝ,
      ProbabilityWeights w → completedScore p A phase (optimizer p β A phase) - δ ≤
        completedScore p A phase w → dist w (optimizer p β A phase) < ε at h
    rwa [score_eq] at h
  choose δ hδ hgap using hex
  obtain ⟨η, hη, hηδ⟩ := exists_positive_lower δ hδ
  refine ⟨η, hη, ?_⟩
  intro phase w hw hs
  exact hgap phase w hw (by linarith [hηδ phase])

/-- The margin is uniform in phase and is proved for the actual unique
optimizer.  Neutral means its literal reservoir coordinate. -/
theorem exists_positive_margins : ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
    ∀ phase : Bool, ∀ w : ProfileCoord A → ℝ, ProbabilityWeights w →
      densityScore p β - δ ≤ completedScore p A phase w →
      (∀ r, η < root w r) ∧ (∀ i, η < core w i) ∧
        η < reservoir w (neutral (StructuralClockedMachine.terminal p.padding)) := by
  obtain ⟨η, hη, hfloor⟩ := exists_positive_floor p β A
  obtain ⟨δ, hδ, hgap⟩ := exists_uniform_gap p β A (η / 2) (half_pos hη)
  refine ⟨η / 2, δ, half_pos hη, hδ, ?_⟩
  intro phase w hw hs
  have hdist := (dist_pi_lt_iff (half_pos hη)).mp (hgap phase w hw hs)
  have hpoint (i : ProfileCoord A) (hi : η ≤ optimizer p β A phase i) : η / 2 < w i := by
    have hd := hdist i
    rw [Real.dist_eq] at hd
    have hh := (abs_lt.mp hd).1
    linarith
  exact ⟨fun r => hpoint (.inl r) ((hfloor phase).1 r),
    fun i => hpoint (.inr (.inl i)) ((hfloor phase).2.1 i),
    hpoint (.inr (.inr (neutral (StructuralClockedMachine.terminal p.padding)))) (hfloor phase).2.2⟩

universe u

theorem dist_tendsto_zero {Index : Type u} (l : Filter Index)
    (phase : Index → Bool) (w : Index → ProfileCoord A → ℝ)
    (hw : ∀ i, ProbabilityWeights (w i))
    (hs : Tendsto (fun i => completedScore p A (phase i) (w i)) l (𝓝 (densityScore p β))) :
    Tendsto (fun i => dist (w i) (optimizer p β A (phase i))) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le dist_nonneg
  · intro ε hε
    obtain ⟨δ, hδ, hgap⟩ := exists_uniform_gap p β A ε hε
    have ht := (tendsto_order.mp hs).1 (densityScore p β - δ) (by linarith)
    exact ht.mono fun i hi => hgap (phase i) (w i) (hw i) hi.le

end TuranUniversality.StructuralThree.ClockedOptimizerConvergence
