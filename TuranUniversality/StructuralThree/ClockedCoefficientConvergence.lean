module

public import TuranUniversality.StructuralThree.ClockedOptimizerConvergence

/-! # The actual inner coefficient converges together with the phase vector -/

@[expose] public section

namespace TuranUniversality.StructuralThree.ClockedCoefficientConvergence

open scoped BigOperators Topology
open Filter TuranUniversality.Computation Effective ClockedFixedParameters ClockedCompletedUpper
  ClockedClosedCore CompletedProfile ClockedOptimizers ClockedOptimizerConvergence

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16000

universe u

theorem dist_and_coefficient_tendsto (p : Parameters) (β : BinaryWord) (A : History p β)
    {Index : Type u} (l : Filter Index)
    (phase : Index → Bool) (w : Index → ProfileCoord A → ℝ) (κ : Index → ℝ)
    (hw : ∀ i, ProbabilityWeights (w i))
    (hκ : ∀ i, κ i ≤ ClockedCompletedUpper.innerCoefficient β)
    (hs : Tendsto (fun i => score (presentation p A (phase i)) CylinderPhysicalModel.payload (κ i) (w i))
      l (𝓝 (densityScore p β))) :
    Tendsto (fun i => dist (w i) (optimizer p β A (phase i))) l (𝓝 0) ∧
      Tendsto κ l (𝓝 (ClockedCompletedUpper.innerCoefficient β)) := by
  have hcap : ∀ i, score (presentation p A (phase i)) CylinderPhysicalModel.payload (κ i) (w i) ≤
      completedScore p A (phase i) (w i) := fun i =>
    score_mono_coefficient _ _ _ _ (hκ i) (w i) (hw i)
  have hmax : ∀ i, completedScore p A (phase i) (w i) ≤ densityScore p β := fun i =>
    completed_le_densityScore p β A (phase i) (w i) (hw i)
  have hfull : Tendsto (fun i => completedScore p A (phase i) (w i)) l (𝓝 (densityScore p β)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds hcap hmax
  refine ⟨dist_tendsto_zero p β A l phase w hw hfull, ?_⟩
  obtain ⟨η, δ, hη, hδ, hmargins⟩ := exists_positive_margins p β A
  have hpay : ∀ᶠ i in l, η < core (w i) CylinderPhysicalModel.payload := by
    have ht := (tendsto_order.mp hfull).1 (densityScore p β - δ) (by linarith)
    exact ht.mono fun i hi => (hmargins (phase i) (w i) (hw i) hi.le).2.1 _
  have hdeficit : Tendsto (fun i => densityScore p β -
      score (presentation p A (phase i)) CylinderPhysicalModel.payload (κ i) (w i)) l (𝓝 0) := by
    have hc : Tendsto (fun _ : Index => densityScore p β) l (𝓝 (densityScore p β)) := tendsto_const_nhds
    simpa only [sub_self] using hc.sub hs
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hthreshold : 0 < (ClockedCompletedUpper.innerCoefficient β - a) * η^3 :=
      mul_pos (sub_pos.mpr ha) (pow_pos hη 3)
    have ht := (tendsto_order.mp hdeficit).2
      ((ClockedCompletedUpper.innerCoefficient β - a) * η^3) hthreshold
    filter_upwards [hpay, ht] with i hpi hsmall
    have hgap : (ClockedCompletedUpper.innerCoefficient β - κ i) *
        (core (w i) CylinderPhysicalModel.payload)^3 ≤ densityScore p β -
          score (presentation p A (phase i)) CylinderPhysicalModel.payload (κ i) (w i) := by
      have hid : completedScore p A (phase i) (w i) -
          score (presentation p A (phase i)) CylinderPhysicalModel.payload (κ i) (w i) =
          (ClockedCompletedUpper.innerCoefficient β - κ i) *
            (core (w i) CylinderPhysicalModel.payload)^3 := by
        unfold completedScore score
        ring
      linarith [hmax i]
    have hlow := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hη.le hpi.le 3) (sub_nonneg.mpr (hκ i))
    have hlt : (ClockedCompletedUpper.innerCoefficient β - κ i) * η^3 <
        (ClockedCompletedUpper.innerCoefficient β - a) * η^3 :=
      hlow.trans_lt (hgap.trans_lt hsmall)
    have hc := (mul_lt_mul_iff_left₀ (pow_pos hη 3)).mp hlt
    linarith
  · intro b hb
    exact Eventually.of_forall fun i => (hκ i).trans_lt hb

end TuranUniversality.StructuralThree.ClockedCoefficientConvergence
