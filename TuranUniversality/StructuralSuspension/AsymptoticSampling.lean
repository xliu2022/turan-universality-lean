module

public import TuranUniversality.Density.PinnedSamplingAvoidance
public import TuranUniversality.Density.LinkDefects
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! # Asymptotic common sampling with pinned replacements and avoidance

A fixed finite test of uniformly positive homomorphism density can be sampled
outside a set of vanishing weight while simultaneously avoiding all pinned
defects at a bounded number of prescribed vertices. The defect graph need
not be related to the host. The difference specialization applies to actual
completions, and the final corollary obtains its missing-link hypothesis
from the proved global polynomial bound and minimum-link estimates.

Every conclusion supplies one actual map satisfying all the requirements.
The prescribed replacement set and the avoided set are independent.
No role rigidity or existence of a frame is assumed. Probability weights
are only required eventually, so the uniform specialization permits empty
carriers at finitely many initial indices.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension

variable {U : Type*} [DecidableEq U] [Fintype U] {r : ℕ}
  {V : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]

/-- Positive test density and vanishing sampling costs produce one common
homomorphism with all the prescribed avoidance properties. -/
theorem eventually_hom_avoiding_pinned_edges_and_vertices
    (J : RGraph U r) (G D : ∀ n, RGraph (V n) r)
    (S Y : ∀ n, Finset (V n)) (x : ∀ n, V n → ℝ)
    (hx : ∀ᶠ n in atTop, ProbabilityWeights (x n))
    (B : ℕ) (hS : ∀ n, (S n).card ≤ B)
    {c : ℝ} (hc : 0 < c)
    (hframe : ∀ᶠ n in atTop, c ≤ J.weightedHomDensity (G n) (x n))
    (hmass : Tendsto (fun n => ∑ v ∈ Y n, x n v) atTop (𝓝 0))
    (hlink : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ S n,
      (D n).linkPolynomial (x n) y ≤ ε) :
    ∀ᶠ n in atTop, ∃ f : U → V n,
      J.IsHom (G n) f ∧ (∀ a, f a ∉ Y n) ∧
      ∀ y ∈ S n, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ (D n).edges := by
  let C : ℝ := (B : ℝ) * Fintype.card U * J.edges.card * (r - 1).factorial
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε : ℝ := c / (2 * (C + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεeq : ε * (2 * (C + 1)) = c := by
    exact div_mul_cancel₀ c (by positivity : 2 * (C + 1) ≠ 0)
  have hεbudget : C * ε ≤ c / 2 := by nlinarith
  have hcost : Tendsto (fun n => (Fintype.card U : ℝ) *
      (∑ v ∈ Y n, x n v)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmass.const_mul (Fintype.card U : ℝ)
  have hsmall := (tendsto_order.1 hcost).2 (c / 2) (half_pos hc)
  filter_upwards [hx, hframe, hsmall, hlink ε hε] with n hxn hfn hmn hln
  apply J.exists_hom_avoiding_pinned_edges_and_vertices
    (G n) (D n) (S n) (Y n) (x n) hxn ε hln
  have hcoeff : ((S n).card : ℝ) * Fintype.card U * J.edges.card *
      (r - 1).factorial ≤ C := by
    dsimp [C]
    gcongr
    exact_mod_cast hS n
  have hpin := mul_le_mul_of_nonneg_right hcoeff hε.le
  linarith

/-- The arbitrary-defect theorem specialized to the actual missing edges
of a completion. No inclusion of `G` into `H` is needed for this implication. -/
theorem eventually_hom_avoiding_pinned_difference_and_vertices
    (J : RGraph U r) (G H : ∀ n, RGraph (V n) r)
    (S Y : ∀ n, Finset (V n)) (x : ∀ n, V n → ℝ)
    (hx : ∀ᶠ n in atTop, ProbabilityWeights (x n))
    (B : ℕ) (hS : ∀ n, (S n).card ≤ B)
    {c : ℝ} (hc : 0 < c)
    (hframe : ∀ᶠ n in atTop, c ≤ J.weightedHomDensity (G n) (x n))
    (hmass : Tendsto (fun n => ∑ v ∈ Y n, x n v) atTop (𝓝 0))
    (hlink : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ S n,
      ((H n).edgeDifference (G n)).linkPolynomial (x n) y ≤ ε) :
    ∀ᶠ n in atTop, ∃ f : U → V n,
      J.IsHom (G n) f ∧ (∀ a, f a ∉ Y n) ∧
      ∀ y ∈ S n, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ ((H n).edgeDifference (G n)).edges :=
  eventually_hom_avoiding_pinned_edges_and_vertices J G
    (fun n => (H n).edgeDifference (G n)) S Y x hx B hS hc hframe hmass hlink

/-- Pair coverage makes the common sampled map an ordinary embedding. -/
theorem eventually_embedding_avoiding_pinned_difference_and_vertices
    (J : RGraph U r) (hJ : J.CoversPairs) (G H : ∀ n, RGraph (V n) r)
    (S Y : ∀ n, Finset (V n)) (x : ∀ n, V n → ℝ)
    (hx : ∀ᶠ n in atTop, ProbabilityWeights (x n))
    (B : ℕ) (hS : ∀ n, (S n).card ≤ B)
    {c : ℝ} (hc : 0 < c)
    (hframe : ∀ᶠ n in atTop, c ≤ J.weightedHomDensity (G n) (x n))
    (hmass : Tendsto (fun n => ∑ v ∈ Y n, x n v) atTop (𝓝 0))
    (hlink : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ S n,
      ((H n).edgeDifference (G n)).linkPolynomial (x n) y ≤ ε) :
    ∀ᶠ n in atTop, ∃ f : U → V n,
      J.IsEmbedding (G n) f ∧ (∀ a, f a ∉ Y n) ∧
      ∀ y ∈ S n, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ ((H n).edgeDifference (G n)).edges := by
  have h := eventually_hom_avoiding_pinned_difference_and_vertices
    J G H S Y x hx B hS hc hframe hmass hlink
  filter_upwards [h] with n hn
  obtain ⟨f, hf, hav, hp⟩ := hn
  exact ⟨f, ⟨hJ.hom_injective hf, hf⟩, hav, hp⟩

omit [∀ n, DecidableEq (V n)] in
/-- A uniformly bounded set has vanishing uniform sampling mass whenever
the ambient orders tend to infinity. Initial empty carriers are allowed. -/
theorem uniform_mass_tendsto_zero_of_card_bounded
    (Y : ∀ n, Finset (V n)) (B : ℕ) (hY : ∀ n, (Y n).card ≤ B)
    (hsize : Tendsto (fun n => Fintype.card (V n)) atTop atTop) :
    Tendsto (fun n => ∑ _v ∈ Y n, (Fintype.card (V n) : ℝ)⁻¹)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (Fintype.card (V n) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsize)
  have hupper : Tendsto (fun n => (B : ℝ) * (Fintype.card (V n) : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul (B : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    positivity
  · intro n
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hY n)
      (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Uniform sampling needs only growing orders and bounded avoided sets;
no separate vanishing-mass hypothesis or global nonemptiness is required. -/
theorem eventually_hom_avoiding_pinned_difference_and_vertices_uniform
    (J : RGraph U r) (G H : ∀ n, RGraph (V n) r)
    (S Y : ∀ n, Finset (V n))
    (B K : ℕ) (hS : ∀ n, (S n).card ≤ B) (hY : ∀ n, (Y n).card ≤ K)
    (hsize : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    {c : ℝ} (hc : 0 < c)
    (hframe : ∀ᶠ n in atTop, c ≤ J.homDensity (G n))
    (hlink : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ S n,
      ((H n).edgeDifference (G n)).linkPolynomial
        (fun _ : V n => (Fintype.card (V n) : ℝ)⁻¹) y ≤ ε) :
    ∀ᶠ n in atTop, ∃ f : U → V n,
      J.IsHom (G n) f ∧ (∀ a, f a ∉ Y n) ∧
      ∀ y ∈ S n, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ ((H n).edgeDifference (G n)).edges := by
  have hx : ∀ᶠ n in atTop, ProbabilityWeights
      (fun _ : V n => (Fintype.card (V n) : ℝ)⁻¹) := by
    have horder := hsize.eventually (eventually_ge_atTop 1)
    filter_upwards [horder] with n hn
    have hn0 : (Fintype.card (V n) : ℝ) ≠ 0 := by
      exact_mod_cast (show Fintype.card (V n) ≠ 0 by omega)
    exact ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), by simp [hn0]⟩
  apply eventually_hom_avoiding_pinned_difference_and_vertices J G H S Y
    (fun n _ => (Fintype.card (V n) : ℝ)⁻¹) hx B hS hc
  · simpa only [RGraph.weightedHomDensity_uniform] using hframe
  · exact uniform_mass_tendsto_zero_of_card_bounded Y K hY hsize
  · exact hlink

/-- A global polynomial cap on actual completions, asymptotic optimality,
and uniform minimum-link bounds discharge the pinned-defect hypothesis. -/
theorem eventually_hom_avoiding_pinned_difference_of_completion
    (J : RGraph U r) (G H : ∀ n, RGraph (V n) r)
    (hsub : ∀ n, (G n).edges ⊆ (H n).edges)
    (S Y : ∀ n, Finset (V n)) (x : ∀ n, V n → ℝ)
    (hx : ∀ n, ProbabilityWeights (x n))
    (B : ℕ) (hS : ∀ n, (S n).card ≤ B)
    {Λ c : ℝ} (hc : 0 < c)
    (hbound : ∀ n z, ProbabilityWeights z → (H n).edgePolynomial z ≤ Λ)
    (hlim : Tendsto (fun n => (G n).edgePolynomial (x n)) atTop (𝓝 Λ))
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v,
      (r : ℝ) * Λ - ε ≤ (G n).linkPolynomial (x n) v)
    (hframe : ∀ᶠ n in atTop, c ≤ J.weightedHomDensity (G n) (x n))
    (hmass : Tendsto (fun n => ∑ v ∈ Y n, x n v) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ f : U → V n,
      J.IsHom (G n) f ∧ (∀ a, f a ∉ Y n) ∧
      ∀ y ∈ S n, ∀ a : U, ∀ e ∈ J.edges, a ∈ e →
        e.image (Function.update f a y) ∉ ((H n).edgeDifference (G n)).edges := by
  apply eventually_hom_avoiding_pinned_difference_and_vertices
    J G H S Y x (Eventually.of_forall hx) B hS hc hframe hmass
  intro ε hε
  have h := Density.eventually_uniform_missing_link_bound
    G H hsub x hx hbound hlim hlower hε
  filter_upwards [h] with n hn y _hy
  exact hn y

end TuranUniversality.StructuralSuspension
