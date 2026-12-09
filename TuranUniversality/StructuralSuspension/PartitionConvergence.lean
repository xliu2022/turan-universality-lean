module

public import TuranUniversality.StructuralSuspension.PartitionWeights
public import TuranUniversality.StructuralSuspension.MassConvergence

@[expose] public section

/-! # Near-optimality of actual suspension presentations

All masses and inner weights are computed from the specified presentation
of the original graph. The scalar convergence theorem gives the root/data
proportions, optimality of the actual projected data weighting, and the
actual completion deficit. There is no hypothesis that the data mass is
positive: zero mass is covered by the polynomial identities, and positivity
eventually follows from the limiting data proportion.

The finite weighted coupling then gives convergence of every test coordinate
to the balanced suspension of the actual projected graph. Tests may have
isolated vertices, and both the carrier and inner graph may vary along an
arbitrary filter.
-/

open scoped BigOperators
open Filter Topology

namespace TuranUniversality.StructuralSuspension.Partition

variable {I : Type*} {V : I → Type*}
  [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)] {s : ℕ}

/-- The actual root masses, data mass, normalized projected polynomial,
and completion deficit all have their required limits. -/
theorem presentation_limits
    (F : Finset (FiniteGraph 3)) (G : ∀ i, RGraph (V i) (s + 3))
    (θ : ∀ i, V i → Role s) (x : ∀ i, V i → ℝ)
    (hG : ∀ i, Presents F (G i) (θ i)) (hx : ∀ i, ProbabilityWeights (x i))
    (hμ : 0 < familyTuranDensity F) (l : Filter I)
    (hlim : Tendsto (fun i => (G i).edgePolynomial (x i)) l
      (𝓝 (MassConvergence.cap s * (familyTuranDensity F / 6)))) :
    (∀ j, Tendsto (fun i => rootMass (θ i) (x i) j) l (𝓝 (1 / (s + 3 : ℝ)))) ∧
      Tendsto (fun i => dataMass (θ i) (x i)) l (𝓝 (3 / (s + 3 : ℝ))) ∧
      Tendsto (fun i => (projected (G i) (θ i)).edgePolynomial
        (normalizedDataWeight (θ i) (x i))) l (𝓝 (familyTuranDensity F / 6)) ∧
      Tendsto (fun i => (completion (G i) (θ i)).edgePolynomial (x i) -
        (G i).edgePolynomial (x i)) l (𝓝 0) := by
  have h := MassConvergence.near_optimal_limits
    (fun i => rootMass (θ i) (x i)) (fun i => dataMass (θ i) (x i))
    (fun i => (projected (G i) (θ i)).edgePolynomial
      (normalizedDataWeight (θ i) (x i)))
    (fun i => (G i).edgePolynomial (x i))
    (div_pos hμ (by norm_num : (0 : ℝ) < 6))
    (fun i => rootMass_nonneg (θ i) (x i) (hx i).1)
    (fun i => dataMass_nonneg (θ i) (x i) (hx i).1)
    (fun i => dataMass_add_rootMass (θ i) (x i) (hx i))
    (fun i => by
      have hi := normalizedDataWeight_inner_cap_all (G i) (θ i) (hG i).free
        (x i) (hx i)
      linarith)
    (fun i => by
      rw [MassConvergence.factor,
        ← completion_polynomial_normalized_of_nonneg (G i) (θ i) (x i) (hx i).1]
      exact (hG i).poly_le_completion (x i) (hx i).1) hlim
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  refine h.2.2.2.congr' (Eventually.of_forall ?_)
  intro i
  exact congrArg (fun z => z - (G i).edgePolynomial (x i))
    (completion_polynomial_normalized_of_nonneg (G i) (θ i) (x i) (hx i).1).symm

/-- The positive limiting data proportion makes normalization valid
eventually; no positivity of earlier data masses is assumed. -/
theorem presentation_eventually_dataMass_pos
    (F : Finset (FiniteGraph 3)) (G : ∀ i, RGraph (V i) (s + 3))
    (θ : ∀ i, V i → Role s) (x : ∀ i, V i → ℝ)
    (hG : ∀ i, Presents F (G i) (θ i)) (hx : ∀ i, ProbabilityWeights (x i))
    (hμ : 0 < familyTuranDensity F) (l : Filter I)
    (hlim : Tendsto (fun i => (G i).edgePolynomial (x i)) l
      (𝓝 (MassConvergence.cap s * (familyTuranDensity F / 6)))) :
    ∀ᶠ i in l, 0 < dataMass (θ i) (x i) :=
  (presentation_limits F G θ x hG hx hμ l hlim).2.1.eventually
    (lt_mem_nhds (by positivity : (0 : ℝ) < 3 / (s + 3 : ℝ)))

/-- The actual normalized data weights are probabilities on an eventual
set, even when some initial presentations have zero data mass. -/
theorem presentation_eventually_normalizedDataWeight_probability
    (F : Finset (FiniteGraph 3)) (G : ∀ i, RGraph (V i) (s + 3))
    (θ : ∀ i, V i → Role s) (x : ∀ i, V i → ℝ)
    (hG : ∀ i, Presents F (G i) (θ i)) (hx : ∀ i, ProbabilityWeights (x i))
    (hμ : 0 < familyTuranDensity F) (l : Filter I)
    (hlim : Tendsto (fun i => (G i).edgePolynomial (x i)) l
      (𝓝 (MassConvergence.cap s * (familyTuranDensity F / 6)))) :
    ∀ᶠ i in l, ProbabilityWeights (normalizedDataWeight (θ i) (x i)) := by
  filter_upwards [presentation_eventually_dataMass_pos F G θ x hG hx hμ l hlim]
    with i hi
  exact normalizedDataWeight_probability (θ i) (x i) (hx i) hi

/-- The exact root/data mass deviation occurring in the finite coordinate
coupling tends to zero for the given actual presentations. -/
theorem presentation_mass_deviation_tendsto_zero
    (F : Finset (FiniteGraph 3)) (G : ∀ i, RGraph (V i) (s + 3))
    (θ : ∀ i, V i → Role s) (x : ∀ i, V i → ℝ)
    (hG : ∀ i, Presents F (G i) (θ i)) (hx : ∀ i, ProbabilityWeights (x i))
    (hμ : 0 < familyTuranDensity F) (l : Filter I)
    (hlim : Tendsto (fun i => (G i).edgePolynomial (x i)) l
      (𝓝 (MassConvergence.cap s * (familyTuranDensity F / 6)))) :
    Tendsto (fun i =>
      (∑ j, |rootMass (θ i) (x i) j - (s + 3 : ℝ)⁻¹|) +
        |dataMass (θ i) (x i) - 3 / (s + 3 : ℝ)|) l (𝓝 0) := by
  have h := presentation_limits F G θ x hG hx hμ l hlim
  have hroots : Tendsto (fun i => ∑ j,
      |rootMass (θ i) (x i) j - (s + 3 : ℝ)⁻¹|) l (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin s))
      (fun j _ => ((h.1 j).sub_const (s + 3 : ℝ)⁻¹).abs)
    simpa only [one_div, sub_self, abs_zero, Finset.sum_const_zero] using hs
  have hdata : Tendsto (fun i => |dataMass (θ i) (x i) - 3 / (s + 3 : ℝ)|)
      l (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (h.2.1.sub_const (3 / (s + 3 : ℝ))).abs
  simpa only [zero_add] using hroots.add hdata

/-- Every fixed finite test agrees asymptotically with the balanced
suspension of the actual projected graph and its actual normalized weights.
The finite coupling is needed only after the data mass becomes positive. -/
theorem presentation_coordinate_sub_tendsto_zero
    {U : Type*} [DecidableEq U] [Fintype U]
    (F : Finset (FiniteGraph 3)) (A : RGraph U (s + 3))
    (G : ∀ i, RGraph (V i) (s + 3)) (θ : ∀ i, V i → Role s)
    (x : ∀ i, V i → ℝ)
    (hG : ∀ i, Presents F (G i) (θ i)) (hx : ∀ i, ProbabilityWeights (x i))
    (hμ : 0 < familyTuranDensity F) (l : Filter I)
    (hlim : Tendsto (fun i => (G i).edgePolynomial (x i)) l
      (𝓝 (MassConvergence.cap s * (familyTuranDensity F / 6)))) :
    Tendsto (fun i => A.weightedHomDensity (G i) (x i) -
      A.weightedHomDensity ((projected (G i) (θ i)).suspension s)
        (RGraph.suspensionWeights s (normalizedDataWeight (θ i) (x i))))
      l (𝓝 0) := by
  have hbalance := presentation_mass_deviation_tendsto_zero F G θ x hG hx hμ l hlim
  have hedit := (presentation_limits F G θ x hG hx hμ l hlim).2.2.2
  have hbudget : Tendsto (fun i => (Fintype.card U : ℝ) *
      ((∑ j, |rootMass (θ i) (x i) j - (s + 3 : ℝ)⁻¹|) +
        |dataMass (θ i) (x i) - 3 / (s + 3 : ℝ)|) +
      ((s + 3).factorial : ℝ) * A.edges.card *
        ((completion (G i) (θ i)).edgePolynomial (x i) -
          (G i).edgePolynomial (x i))) l (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (hbalance.const_mul (Fintype.card U : ℝ)).add
        (hedit.const_mul (((s + 3).factorial : ℝ) * A.edges.card))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hbudget
  filter_upwards [presentation_eventually_dataMass_pos F G θ x hG hx hμ l hlim]
    with i hi
  exact weightedHomDensity_completion_abs_sub_le s A (projected (G i) (θ i))
    (G i) (completion (G i) (θ i)) (collapse (θ i)) (x i)
    (rootMass (θ i) (x i)) (dataMass (θ i) (x i))
    (normalizedDataWeight (θ i) (x i)) (hx i)
    (normalizedDataWeight_probability (θ i) (x i) (hx i) hi)
    (rootMass_nonneg (θ i) (x i) (hx i).1)
    (dataMass_nonneg (θ i) (x i) (hx i).1)
    (dataMass_add_rootMass (θ i) (x i) (hx i))
    (subset_completion (G i) (θ i) (hG i).hom) rfl
    (pushforward_eq_massWeights (θ i) (x i) hi.ne')

end TuranUniversality.StructuralSuspension.Partition
