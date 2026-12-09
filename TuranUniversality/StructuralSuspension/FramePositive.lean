module

public import TuranUniversality.StructuralSuspension.FrameDensity
public import TuranUniversality.StructuralSuspension.CommonFrame

@[expose] public section

/-! # A positive frame bound robust under vanishing profile error

The constant depends on the supplied lower bound strictly above `3/4`.
No exact inner extremal density or rate of convergence is used to define it.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension

noncomputable def replacementFrameLower (s : ℕ) (μ₀ : ℝ) : ℝ :=
  balancedFrameLower s ((μ₀ + 3 / 4) / 2) / 2

theorem replacementFrameLower_pos (s : ℕ) (μ₀ : ℝ) (hμ₀ : (3 : ℝ) / 4 < μ₀) :
    0 < replacementFrameLower s μ₀ :=
  half_pos (balancedFrameLower_pos s _ (by linarith))

/-- Actual finite profile comparison, together with the actual inner
edge-density limit, supplies the positive frame density for the sampler. -/
theorem eventually_frame_lower_of_profile_approximation
    {I : Type*} {l : Filter I} {V W : I → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (s : ℕ) (G : ∀ n, RGraph (V n) (s + 3)) (x : ∀ n, V n → ℝ)
    (J : ∀ n, RGraph (W n) 3) (a : ∀ n, W n → ℝ)
    (ha : ∀ᶠ n in l, ProbabilityWeights (a n))
    {μ₀ μ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ μ)
    (hinner : Tendsto (fun n => 6 * (J n).edgePolynomial (a n)) l (𝓝 μ))
    (hcompare : Tendsto (fun n => (frame s).weightedHomDensity (G n) (x n) -
      (frame s).weightedHomDensity ((J n).suspension s)
        (RGraph.suspensionWeights s (a n))) l (𝓝 0)) :
    ∀ᶠ n in l, replacementFrameLower s μ₀ ≤ (frame s).weightedHomDensity (G n) (x n) := by
  let τ : ℝ := (μ₀ + 3 / 4) / 2
  let b : ℝ := balancedFrameLower s τ
  have hτ : (3 : ℝ) / 4 < τ := by dsimp [τ]; linarith
  have hτμ : τ < μ := by dsimp [τ]; linarith
  have hb : 0 < b := balancedFrameLower_pos s τ hτ
  have hi := (tendsto_order.1 hinner).1 τ hτμ
  have hc := (tendsto_order.1 hcompare).1 (-b / 2) (by linarith)
  filter_upwards [ha, hi, hc] with n han hin hcn
  have hbal := weightedHomDensity_balanced_frame_lower s (J n) (a n) han τ hin.le
  change b ≤ (frame s).weightedHomDensity ((J n).suspension s)
    (RGraph.suspensionWeights s (a n)) at hbal
  change b / 2 ≤ (frame s).weightedHomDensity (G n) (x n)
  linarith

end TuranUniversality.StructuralSuspension
