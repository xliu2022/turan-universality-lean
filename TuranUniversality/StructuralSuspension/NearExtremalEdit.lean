module

public import TuranUniversality.StructuralSuspension.DegreeStability
public import TuranUniversality.StructuralSuspension.PartitionConvergence
public import TuranUniversality.Hypergraph.VertexDeletion
public import TuranUniversality.Density.EditDistance

@[expose] public section

/-! # Complete suspended products approximate every ordinary near-extremizer

The low-degree deletion step uses the actual output-free graph and keeps
the original vertex carrier. Its canonical presentation is then completed
on that same carrier. The original graph and the complete product differ
in `o(n^(s+3))` edges; the actual root and data proportions and the actual
normalized projected polynomial have the asserted limiting values.
-/

open Filter Topology

namespace TuranUniversality.StructuralSuspension

open Stability Partition

universe u v

/-- A canonical subgraph on exactly the original carrier, with vanishing
edit distance and the same limiting edge polynomial. Canonicality at
irrelevant initial indices is supplied by the empty graph. -/
theorem near_extremal_canonical_presentation
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) (s + 3))
    (hG : ∀ i, familyFree (outputFamily F s) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ) /
      (Fintype.card (V i) : ℝ) ^ (s + 3)) l (𝓝 (optimum F s))) :
    ∃ (H : ∀ i, RGraph (V i) (s + 3)) (θ : ∀ i, V i → Role s),
      (∀ i, (H i).edges ⊆ (G i).edges) ∧
      (∀ i, Presents F (H i) (θ i)) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (H i)) l (𝓝 0) ∧
      Tendsto (fun i => (H i).edgePolynomial
        (fun _ => (Fintype.card (V i) : ℝ)⁻¹)) l (𝓝 (optimum F s)) := by
  classical
  obtain ⟨δ, _, hsmall, hcan⟩ := eventually_canonical_induced
    F s hedges hμ₀ hμ G hG hn l hsize hlim
  let S i := goodVertices (G i) (optimum F s) δ
  let H i := (G i).keepVertices (S i)
  have hsmall' : Tendsto (fun i => ((Finset.univ \ S i).card : ℝ) /
      Fintype.card (V i)) l (𝓝 0) := by
    have heq i : Finset.univ \ S i = (G i).lowDegreeSet (optimum F s) δ :=
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
    simpa only [heq] using hsmall
  have hcanH : ∀ᶠ i in l, Canonical F (H i) := by
    filter_upwards [hcan] with i hi
    obtain ⟨f, hf⟩ := (G i).keepVertices_hom_induced (S i) (Finset.card_pos.mp hi.1)
    exact hi.2.of_hom hf
  have hedit : Tendsto (fun i => (G i).normalizedEditDistance (H i)) l (𝓝 0) :=
    RGraph.keepVertices_edit_ratio_tendsto_zero G (by omega) hn S l hsmall'
  have hpoly : Tendsto (fun i => (H i).edgePolynomial
      (fun _ => (Fintype.card (V i) : ℝ)⁻¹)) l (𝓝 (optimum F s)) := by
    simpa only [RGraph.edgePolynomial_uniform, inv_pow, ← div_eq_mul_inv] using
      RGraph.keepVertices_edge_ratio_tendsto G (by omega) hn S l hsmall' hlim
  let H' i := if Canonical F (H i) then H i else RGraph.empty (V i) (s + 3)
  have hcan' i : Canonical F (H' i) := by
    by_cases hi : Canonical F (H i)
    · simpa only [H', ite_eq_left hi] using hi
    · simpa only [H', ite_eq_right hi] using
        Canonical.edgeless F hedges (RGraph.empty (V i) (s + 3)) rfl
  choose θ hθ using hcan'
  refine ⟨H', θ, ?_, hθ, ?_, ?_⟩
  · intro i
    by_cases hi : Canonical F (H i)
    · simpa only [H', ite_eq_left hi] using (G i).keepVertices_subset (S i)
    · simp only [H', ite_eq_right hi, RGraph.empty]
      exact Finset.empty_subset _
  · apply hedit.congr'
    filter_upwards [hcanH] with i hi
    simp only [H', ite_eq_left hi]
  · apply hpoly.congr'
    filter_upwards [hcanH] with i hi
    simp only [H', ite_eq_left hi]

/-- All ordinary near-extremizers are close to their actual completed
products, with the limiting class masses and optimal inner polynomial. -/
theorem near_extremal_suspended_product
    (F : Finset (FiniteGraph 3)) (s : ℕ)
    (hedges : ∀ A ∈ F, A.2.edges.Nonempty)
    {μ₀ : ℝ} (hμ₀ : (3 : ℝ) / 4 < μ₀) (hμ : μ₀ ≤ familyTuranDensity F)
    {I : Type v} {V : I → Type u}
    [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    (G : ∀ i, RGraph (V i) (s + 3))
    (hG : ∀ i, familyFree (outputFamily F s) (G i))
    (hn : ∀ i, 0 < Fintype.card (V i)) (l : Filter I)
    (hsize : Tendsto (fun i => Fintype.card (V i)) l atTop)
    (hlim : Tendsto (fun i => ((G i).edges.card : ℝ) /
      (Fintype.card (V i) : ℝ) ^ (s + 3)) l (𝓝 (optimum F s))) :
    ∃ (H : ∀ i, RGraph (V i) (s + 3)) (θ : ∀ i, V i → Role s),
      let x i (_ : V i) := (Fintype.card (V i) : ℝ)⁻¹
      (∀ i, (H i).edges ⊆ (G i).edges) ∧
      (∀ i, Presents F (H i) (θ i)) ∧
      (∀ i, familyHomFree F (projected (H i) (θ i))) ∧
      Tendsto (fun i => (G i).normalizedEditDistance (completion (H i) (θ i))) l (𝓝 0) ∧
      (∀ j, Tendsto (fun i => rootMass (θ i) (x i) j) l (𝓝 (1 / (s + 3 : ℝ)))) ∧
      Tendsto (fun i => dataMass (θ i) (x i)) l (𝓝 (3 / (s + 3 : ℝ))) ∧
      Tendsto (fun i => (projected (H i) (θ i)).edgePolynomial
        (normalizedDataWeight (θ i) (x i))) l (𝓝 (familyTuranDensity F / 6)) ∧
      (∀ᶠ i in l, ProbabilityWeights (normalizedDataWeight (θ i) (x i))) ∧
      ∀ A : FiniteGraph (s + 3),
        Tendsto (fun i => A.2.homDensity (G i) -
          A.2.weightedHomDensity ((projected (H i) (θ i)).suspension s)
            (RGraph.suspensionWeights s (normalizedDataWeight (θ i) (x i)))) l (𝓝 0) := by
  classical
  obtain ⟨H, θ, hsub, hθ, hedit, hpoly⟩ := near_extremal_canonical_presentation
    F s hedges hμ₀ hμ G hG hn l hsize hlim
  let x i (_ : V i) : ℝ := (Fintype.card (V i) : ℝ)⁻¹
  have hx i : ProbabilityWeights (x i) := by
    have hpos : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast hn i
    exact ⟨fun _ => inv_nonneg.mpr hpos.le, by simp [x, hpos.ne']⟩
  have hμpos : 0 < familyTuranDensity F := by linarith
  have hlimits := presentation_limits F H θ x hθ hx hμpos l hpoly
  have hcompletion : Tendsto (fun i => (H i).normalizedEditDistance
      (completion (H i) (θ i))) l (𝓝 0) := by
    simpa only [RGraph.normalizedEditDistance_eq_sub
      (subset_completion (H _) (θ _) (hθ _).hom)] using hlimits.2.2.2
  refine ⟨H, θ, hsub, hθ, fun i => (hθ i).free,
    RGraph.normalizedEditDistance_tendsto_zero_trans G H _ l hedit hcompletion,
    hlimits.1, hlimits.2.1, hlimits.2.2.1,
    presentation_eventually_normalizedDataWeight_probability F H θ x hθ hx hμpos l hpoly, ?_⟩
  intro A
  have hGH := A.2.weightedHomDensity_sub_tendsto_zero_of_mismatch G H x hx l
    (by simpa only [RGraph.normalizedEditDistance_eq_polynomial] using hedit)
  have hHB := presentation_coordinate_sub_tendsto_zero F A.2 H θ x hθ hx hμpos l hpoly
  simpa only [sub_add_sub_cancel, zero_add, x, RGraph.weightedHomDensity_uniform] using hGH.add hHB

end TuranUniversality.StructuralSuspension
