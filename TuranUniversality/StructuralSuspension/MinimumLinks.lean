module

public import TuranUniversality.Density.LowDegree
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # Near-optimal density from near-optimal minimum links

Euler's identity averages the minimum-link estimate against the actual
probability weighting. The varying carriers need only have probability
weights eventually, allowing empty initial graphs in uniform sequences.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension

theorem weighted_edge_lower_of_minimum_links
    {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (G : RGraph V r) (x : V → ℝ) (hx : ProbabilityWeights x)
    {b : ℝ} (hlink : ∀ v, b ≤ G.linkPolynomial x v) :
    b ≤ (r : ℝ) * G.edgePolynomial x := by
  have h := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) =>
    mul_le_mul_of_nonneg_left (hlink v) (hx.1 v))
  rwa [← Finset.sum_mul, hx.2, one_mul, G.sum_weight_mul_link] at h

/-- A global upper bound and minimum links approaching its Euler threshold
force the actual edge polynomial to approach that bound. -/
theorem edgePolynomial_tendsto_of_minimum_links
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {r : ℕ} (hr : 0 < r) (G : ∀ n, RGraph (V n) r) (x : ∀ n, V n → ℝ)
    (hx : ∀ᶠ n in atTop, ProbabilityWeights (x n)) {Λ : ℝ}
    (hbound : ∀ᶠ n in atTop, (G n).edgePolynomial (x n) ≤ Λ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      (r : ℝ) * Λ - ε ≤ (G n).linkPolynomial (x n) v) :
    Tendsto (fun n => (G n).edgePolynomial (x n)) atTop (𝓝 Λ) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε : ℝ := (r : ℝ) * (Λ - a) / 2
    have hε : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [hx, hlower ε hε] with n hxn hln
    have h := weighted_edge_lower_of_minimum_links (G n) (x n) hxn hln
    dsimp [ε] at h
    nlinarith
  · intro b hb
    filter_upwards [hbound] with n hn
    exact hn.trans_lt hb

end TuranUniversality.StructuralSuspension
