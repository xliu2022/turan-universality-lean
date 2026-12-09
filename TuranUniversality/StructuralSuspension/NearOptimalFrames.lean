module

public import TuranUniversality.StructuralSuspension.PartitionConvergence
public import TuranUniversality.StructuralSuspension.FramePositive
public import TuranUniversality.StructuralSuspension.MinimumLinks

@[expose] public section

/-! # The common replacement lemma for near-optimal presentations

The final hypotheses are actual canonical presentations, a supplied inner
density lower bound above `3/4`, near-optimal minimum links, boundedly many
prescribed replacement vertices, and a set of vanishing sampling mass.
The frame density, balanced masses, completion deficit, global completion
cap, and missing-link bounds are all derived within this dependency chain.

The uniform specialization states the minimum-degree condition directly
and obtains vanishing avoidance mass from bounded cardinality and growing
orders. Each replacement is an ordinary embedding in the original graph.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension.Partition

variable {V : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)] {s : ℕ}

/-- The specified presentations supply the global cap needed to average
the minimum-link condition into near-optimal edge density. -/
theorem presentation_edgePolynomial_tendsto_of_minimum_links
    (F : Finset (FiniteGraph 3)) (G : ∀ n, RGraph (V n) (s + 3))
    (θ : ∀ n, V n → Role s) (x : ∀ n, V n → ℝ)
    (hG : ∀ n, Presents F (G n) (θ n)) (hx : ∀ n, ProbabilityWeights (x n))
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      (s + 3 : ℝ) * (MassConvergence.cap s * (familyTuranDensity F / 6)) - ε ≤
        (G n).linkPolynomial (x n) v) :
    Tendsto (fun n => (G n).edgePolynomial (x n)) atTop
      (𝓝 (MassConvergence.cap s * (familyTuranDensity F / 6))) := by
  apply edgePolynomial_tendsto_of_minimum_links (by omega : 0 < s + 3)
    G x (Eventually.of_forall hx)
  · exact Eventually.of_forall (fun n => (hG n).polynomial_cap (x n) (hx n))
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using hlower

/-- Positive frame density is a consequence of actual near-optimality;
it is not an extra structural hypothesis. -/
theorem eventually_frame_lower_of_near_optimal
    (F : Finset (FiniteGraph 3)) (G : ∀ n, RGraph (V n) (s + 3))
    (θ : ∀ n, V n → Role s) (x : ∀ n, V n → ℝ)
    (hG : ∀ n, Presents F (G n) (θ n)) (hx : ∀ n, ProbabilityWeights (x n))
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (hlim : Tendsto (fun n => (G n).edgePolynomial (x n)) atTop
      (𝓝 (MassConvergence.cap s * (familyTuranDensity F / 6)))) :
    ∀ᶠ n in atTop, replacementFrameLower s μ₀ ≤ (frame s).weightedHomDensity (G n) (x n) := by
  have hμpos : 0 < familyTuranDensity F := by linarith
  have hi := (presentation_limits F G θ x hG hx hμpos atTop hlim).2.2.1
  apply eventually_frame_lower_of_profile_approximation s G x
    (fun n => projected (G n) (θ n)) (fun n => normalizedDataWeight (θ n) (x n))
    (presentation_eventually_normalizedDataWeight_probability F G θ x hG hx hμpos atTop hlim)
    hμ₀ hμ
  · have hscale : (6 : ℝ) * (familyTuranDensity F / 6) = familyTuranDensity F := by ring
    simpa only [hscale] using hi.const_mul 6
  · exact presentation_coordinate_sub_tendsto_zero F (frame s) G θ x hG hx hμpos atTop hlim

/-- The weighted common replacement lemma, with all intermediate density
and completion estimates discharged from the minimum-link hypothesis. -/
theorem eventually_commonFrame_of_minimum_links
    (F : Finset (FiniteGraph 3)) (G : ∀ n, RGraph (V n) (s + 3))
    (θ : ∀ n, V n → Role s) (x : ∀ n, V n → ℝ)
    (hG : ∀ n, Presents F (G n) (θ n)) (hx : ∀ n, ProbabilityWeights (x n))
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      (s + 3 : ℝ) * (MassConvergence.cap s * (familyTuranDensity F / 6)) - ε ≤
        (G n).linkPolynomial (x n) v)
    (S Y : ∀ n, Finset (V n)) (B : ℕ) (hS : ∀ n, (S n).card ≤ B)
    (hmass : Tendsto (fun n => ∑ v ∈ Y n, x n v) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ f : FrameVertex s → V n, IsCommonFrame (G n) (θ n) (S n) (Y n) f := by
  have hlim := presentation_edgePolynomial_tendsto_of_minimum_links F G θ x hG hx hlower
  exact eventually_commonFrame_of_completion_bound G θ (fun n => (hG n).hom) S Y x hx B hS
    (replacementFrameLower_pos s μ₀ hμ₀)
    (fun n z hz => (hG n).completion_polynomial_cap z hz)
    hlim hlower (eventually_frame_lower_of_near_optimal F G θ x hG hx hμ₀ hμ hlim) hmass

/-- Uniform sampling: near-optimal minimum degree and bounded prescribed
and avoided sets give a common frame on every sufficiently large graph. -/
theorem eventually_commonFrame_of_minimum_degree
    [∀ n, Nonempty (V n)]
    (F : Finset (FiniteGraph 3)) (G : ∀ n, RGraph (V n) (s + 3))
    (θ : ∀ n, V n → Role s) (hG : ∀ n, Presents F (G n) (θ n))
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    (hsize : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    (hdegree : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      ((s + 3 : ℝ) * (MassConvergence.cap s * (familyTuranDensity F / 6)) - ε) *
        (Fintype.card (V n) : ℝ) ^ (s + 3 - 1) ≤ ((G n).degree v : ℝ))
    (S Y : ∀ n, Finset (V n)) (B K : ℕ)
    (hS : ∀ n, (S n).card ≤ B) (hY : ∀ n, (Y n).card ≤ K) :
    ∀ᶠ n in atTop, ∃ f : FrameVertex s → V n, IsCommonFrame (G n) (θ n) (S n) (Y n) f := by
  apply eventually_commonFrame_of_minimum_links F G θ
    (fun n _ => (Fintype.card (V n) : ℝ)⁻¹) hG
    (fun _ => probabilityWeights_uniform) hμ₀ hμ
  · intro ε hε
    filter_upwards [hdegree ε hε] with n hn v
    rw [(G n).linkPolynomial_uniform, inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ ?_).mpr (hn v)
    exact pow_pos (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (V n)) _
  · exact hS
  · exact uniform_mass_tendsto_zero_of_card_bounded Y K hY hsize

end TuranUniversality.StructuralSuspension.Partition
